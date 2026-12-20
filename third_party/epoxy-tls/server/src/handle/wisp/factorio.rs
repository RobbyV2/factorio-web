// Wisp v2 services for Factorio. CONNECT 0xf2 asks for an SRV answer, 0xf3 leases
// a UDP port. Each DATA message on a lease carries one peer address and datagram.
use std::{
	collections::HashMap,
	net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr},
	time::{Duration, Instant},
};

use bytes::{BufMut, Bytes, BytesMut};
use futures_util::{SinkExt, StreamExt};
use hickory_resolver::proto::{
	op::{Message, MessageType},
	rr::RecordType,
};
use socket2::{Domain, Socket, Type};
use tokio::{net::UdpSocket, select, time::timeout};
use wisp_mux::{
	extensions::{AnyProtocolExtension, ProtocolExtension, ProtocolExtensionBuilder},
	packet::{CloseReason, ConnectPacket, StreamType},
	stream::MuxStream,
	Role, WispError,
};

use crate::{
	route::WispStreamWrite,
	stream::{ClientStream, ResolvedPacket},
	Resolver, CONFIG, RESOLVER,
};

pub const SRV: StreamType = StreamType::Other(0xf2);
pub const LEASE: StreamType = StreamType::Other(0xf3);
const ID: u8 = 0xf2;
const LOOKUP_TIMEOUT: Duration = Duration::from_secs(3);

#[derive(Clone, Copy, Debug)]
pub struct Services {
	srv: bool,
	port: Option<u16>,
}

impl Services {
	pub fn new(port: Option<u16>) -> Self {
		Self { srv: true, port }
	}

	pub fn allows(self, request: &ConnectPacket) -> bool {
		match request.stream_type {
			SRV => self.srv && request.port == 0,
			LEASE => self.port == Some(request.port),
			_ => false,
		}
	}
}

fn host_ip() -> Option<IpAddr> {
	CONFIG.wisp.host_bind.or_else(|| {
		CONFIG
			.server
			.bind
			.1
			.parse::<SocketAddr>()
			.ok()
			.map(|s| s.ip())
	})
}

impl ProtocolExtension for Services {
	fn get_id(&self) -> u8 {
		ID
	}

	fn encode(&self) -> Bytes {
		let mut data =
			BytesMut::from(&[1, u8::from(self.srv) | (u8::from(self.port.is_some()) << 1)][..]);
		if let Some(port) = self.port {
			// When the operator bound a specific IP, advertise only its address family.
			if let Some(bound) = host_ip() {
				if !bound.is_unspecified() {
					data[1] |= if bound.is_ipv4() { 4 } else { 8 };
				}
			}
			data.put_u16_le(port);
			data.put_u16_le(port);
		}
		data.freeze()
	}

	fn box_clone(&self) -> Box<dyn ProtocolExtension + Sync + Send> {
		Box::new(*self)
	}
}

impl ProtocolExtensionBuilder for Services {
	fn get_id(&self) -> u8 {
		ID
	}

	fn build_from_bytes(
		&mut self,
		data: Bytes,
		_: Role,
	) -> Result<AnyProtocolExtension, WispError> {
		let [1, caps, ..] = data[..] else {
			return Err(WispError::ExtensionImplNotSupported);
		};
		Ok(Self {
			srv: self.srv && caps & 1 != 0,
			port: self.port.filter(|_| caps & 2 != 0),
		}
		.into())
	}

	fn build_to_extension(&mut self, _: Role) -> Result<AnyProtocolExtension, WispError> {
		Ok((*self).into())
	}
}

fn hostname(host: &str) -> Option<&str> {
	let host = host.strip_suffix('.').unwrap_or(host);
	(host.len() <= 253
		&& host.split('.').all(|label| {
			(1..=63).contains(&label.len())
				&& !label.starts_with('-')
				&& !label.ends_with('-')
				&& label
					.bytes()
					.all(|c| c.is_ascii_alphanumeric() || c == b'-')
		}))
	.then_some(host)
}

// Only the game's service and record type. The normal CONNECT policy checks every chosen destination.
async fn srv(host: &str) -> Option<Bytes> {
	let Resolver::Hickory(resolver) = &*RESOLVER else {
		return None;
	};
	let name = format!("_factorio._udp.{}.", hostname(host)?);
	let answer = timeout(LOOKUP_TIMEOUT, resolver.srv_lookup(name))
		.await
		.ok()?
		.ok()?;
	let mut msg = Message::new();
	msg.set_message_type(MessageType::Response)
		.add_query(answer.query().clone())
		.add_answers(
			answer
				.as_lookup()
				.records()
				.iter()
				.filter(|r| r.record_type() == RecordType::SRV)
				.cloned(),
		);
	if msg.answers().is_empty() {
		return None;
	}
	let data = msg.to_vec().ok()?;
	(data.len() <= 4096).then(|| data.into())
}

fn bind(packet: &ConnectPacket) -> Result<UdpSocket, CloseReason> {
	let ip = host_ip().ok_or(CloseReason::ServerStreamInvalidInfo)?;
	let v6 = match packet.host.as_str() {
		"4" | "" => false,
		"6" => true,
		"46" => ip.is_unspecified() || ip.is_ipv6(),
		_ => return Err(CloseReason::ServerStreamInvalidInfo),
	};
	let ip = match (ip.is_unspecified(), v6) {
		(true, true) => IpAddr::V6(Ipv6Addr::UNSPECIFIED),
		(true, false) => IpAddr::V4(Ipv4Addr::UNSPECIFIED),
		(false, _) if ip.is_ipv6() == v6 => ip,
		_ => return Err(CloseReason::ServerStreamBlockedAddress),
	};
	let addr = SocketAddr::new(ip, packet.port);
	let open = || -> std::io::Result<UdpSocket> {
		let socket = Socket::new(Domain::for_address(addr), Type::DGRAM, None)?;
		if v6 {
			socket.set_only_v6(packet.host == "6")?;
		}
		socket.set_nonblocking(true)?;
		socket.bind(&addr.into())?;
		UdpSocket::from_std(socket.into())
	};
	open().map_err(|_| CloseReason::ServerStreamConnectionRefused)
}

// Reply only to recent senders. NAT probes go out on the same port, and their
// responses carry the original name so the game's synthetic DNS addresses match.
#[derive(Default)]
struct Peers {
	incoming: HashMap<SocketAddr, Instant>,
	probes: HashMap<SocketAddr, String>,
}

async fn resolve(host: String, port: u16) -> Option<SocketAddr> {
	let packet = ConnectPacket {
		stream_type: StreamType::Udp,
		host,
		port,
	};
	let ResolvedPacket::Valid(dest) = timeout(LOOKUP_TIMEOUT, ClientStream::resolve(packet))
		.await
		.ok()?
		.ok()?
	else {
		return None;
	};
	Some(SocketAddr::new(dest.host.parse().ok()?, dest.port))
}

const ACTIVE: Duration = Duration::from_secs(120);

impl Peers {
	async fn received(&mut self, addr: SocketAddr, data: &[u8]) -> Option<Bytes> {
		let addr = SocketAddr::new(addr.ip().to_canonical(), addr.port());
		let mut packet = BytesMut::with_capacity(19 + data.len());
		if let Some(name) = self.probes.get(&addr) {
			packet.put_u8(0);
			packet.put_u8(u8::try_from(name.len()).ok()?);
			packet.extend_from_slice(name.as_bytes());
		} else {
			if !self.incoming.contains_key(&addr) {
				if self.incoming.len() >= 1024 {
					self.incoming.retain(|_, seen| seen.elapsed() < ACTIVE);
					if self.incoming.len() >= 1024 {
						return None;
					}
				}
				if resolve(addr.ip().to_string(), addr.port()).await? != addr {
					return None;
				}
			}
			self.incoming.insert(addr, Instant::now());
			match addr.ip() {
				IpAddr::V4(ip) => {
					packet.put_u8(4);
					packet.extend_from_slice(&ip.octets());
				}
				IpAddr::V6(ip) => {
					packet.put_u8(6);
					packet.extend_from_slice(&ip.octets());
				}
			}
		}
		packet.put_u16_le(addr.port());
		packet.extend_from_slice(data);
		Some(packet.freeze())
	}

	async fn destination<'a>(&mut self, data: &'a [u8]) -> Option<(SocketAddr, &'a [u8])> {
		let (family, data) = data.split_first()?;
		let (ip, data) = match family {
			4 => {
				let (ip, data) = data.split_first_chunk::<4>()?;
				(IpAddr::V4((*ip).into()), data)
			}
			6 => {
				let (ip, data) = data.split_first_chunk::<16>()?;
				(IpAddr::V6((*ip).into()), data)
			}
			0 => {
				let (len, data) = data.split_first()?;
				let (host, data) = data.split_at_checked(usize::from(*len))?;
				let name = hostname(std::str::from_utf8(host).ok()?)?;
				let (port, data) = data.split_first_chunk::<2>()?;
				let port = u16::from_le_bytes(*port);
				if !name.ends_with(".factorio.com") {
					return None;
				}
				if let Some((addr, _)) = self
					.probes
					.iter()
					.find(|(a, n)| a.port() == port && *n == name)
				{
					return Some((*addr, data));
				}
				if self.probes.len() >= 32 {
					return None;
				}
				let addr = resolve(name.to_string(), port).await?;
				self.probes.insert(addr, name.to_string());
				return Some((addr, data));
			}
			_ => return None,
		};
		let (port, data) = data.split_first_chunk::<2>()?;
		let addr = SocketAddr::new(ip.to_canonical(), u16::from_le_bytes(*port));
		(self.incoming.get(&addr)?.elapsed() < ACTIVE).then_some((addr, data))
	}
}

pub async fn serve(
	packet: ConnectPacket,
	mut stream: MuxStream<WispStreamWrite>,
	#[cfg(feature = "speed-limit")] read_limit: super::Limiter,
	#[cfg(feature = "speed-limit")] write_limit: super::Limiter,
) -> Result<(), CloseReason> {
	#[cfg(feature = "speed-limit")]
	if super::over(&write_limit, packet.host.len() + 8) {
		return Err(CloseReason::ServerStreamThrottled);
	}
	if packet.stream_type == SRV {
		let answer = srv(&packet.host)
			.await
			.ok_or(CloseReason::ServerStreamUnreachable)?;
		#[cfg(feature = "speed-limit")]
		if super::over(&read_limit, answer.len()) {
			return Err(CloseReason::ServerStreamThrottled);
		}
		return stream
			.send(answer)
			.await
			.map_err(|_| CloseReason::Unexpected);
	}

	let socket = bind(&packet)?;
	let dual = packet.host == "46" && socket.local_addr().is_ok_and(|a| a.is_ipv6());
	let [lo, hi] = packet.port.to_le_bytes();
	stream
		.send(Bytes::from(vec![0, lo, hi]))
		.await
		.map_err(|_| CloseReason::Unexpected)?;
	let mut peers = Peers::default();
	let mut buffer = vec![0; 65535];
	loop {
		select! {
			result = socket.recv_from(&mut buffer) => {
				let (len, addr) = result.map_err(|_| CloseReason::Unexpected)?;
				#[cfg(feature = "speed-limit")]
				if super::over(&read_limit, len) {
					continue;
				}
				if let Some(frame) = peers.received(addr, &buffer[..len]).await {
					stream.send(frame).await.map_err(|_| CloseReason::Unexpected)?;
				}
			}
			frame = stream.next() => {
				let Some(frame) = frame.transpose().map_err(|_| CloseReason::Unexpected)? else {
					return Ok(());
				};
				#[cfg(feature = "speed-limit")]
				if super::over(&write_limit, frame.len()) {
					continue;
				}
				if let Some((mut addr, data)) = peers.destination(&frame).await {
					if dual {
						if let IpAddr::V4(ip) = addr.ip() {
							addr = SocketAddr::new(ip.to_ipv6_mapped().into(), addr.port());
						}
					}
					if let Err(e) = socket.send_to(data, addr).await {
						log::debug!("UDP reply to {addr} failed: {e}");
					}
				}
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::config::{ProtocolExtension as Extension, WispConfig};

	#[tokio::test]
	async fn hosting_needs_authentication() {
		let mut config = WispConfig {
			extensions: vec![Extension::Udp, Extension::Factorio],
			host_port: Some(34197),
			..WispConfig::default()
		};
		assert!(config.to_opts().await.is_err());
		config.host_port = None;
		assert!(config.to_opts().await.is_ok());
	}

	#[test]
	fn client_cannot_enable_or_redirect_a_lease() {
		let lease = ConnectPacket {
			stream_type: LEASE,
			host: "4".into(),
			port: 34197,
		};
		for (offered, requested, result) in [
			(None, 3, false),
			(Some(34197), 1, false),
			(Some(34197), 3, true),
			(Some(34198), 3, false),
		] {
			let mut services = Services::new(offered);
			let client = services
				.build_from_bytes(Bytes::from(vec![1, requested, 149, 133]), Role::Server)
				.unwrap();
			assert_eq!(
				client.downcast_ref::<Services>().unwrap().allows(&lease),
				result
			);
		}
	}

	#[tokio::test]
	async fn replies_keep_peer_and_port_and_expire() {
		let mut peers = Peers::default();
		for addr in ["127.0.0.1:34197", "127.0.0.1:34198", "[::1]:34197"] {
			let addr = addr.parse().unwrap();
			peers.incoming.insert(addr, Instant::now());
			let packet = peers.received(addr, b"payload").await.unwrap();
			assert_eq!(
				peers.destination(&packet).await,
				Some((addr, &b"payload"[..]))
			);
			peers.incoming.insert(addr, Instant::now() - ACTIVE);
			assert!(peers.destination(&packet).await.is_none());
		}
		for bad in [&[][..], &[4, 1], &[6, 1], &[0, 5, 1], &[0, 1, b'x', 53, 0]] {
			assert!(peers.destination(bad).await.is_none());
		}
	}

	#[test]
	fn restrict_dns_names() {
		assert_eq!(hostname("test.example."), Some("test.example"));
		for bad in [
			"",
			".example",
			"a..b",
			"one:123",
			"a b",
			"-example",
			"test\\.example",
		] {
			assert_eq!(hostname(bad), None);
		}
	}
}
