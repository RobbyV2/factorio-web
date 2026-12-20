// The wisp relay browser clients reach the network through: epoxy-server with a configuration for one of two scopes,
// which it reports to clients as its message of the day. Both carry the game's HTTPS requests to factorio.com (login,
// the server list, user verification); UDP goes to public addresses, or with a server given, only to that server.

use std::{
    fs::{self, File},
    io::{self, Seek, Write},
    os::{fd::FromRawFd, unix::process::CommandExt},
    path::{Path, PathBuf},
    process::Command,
};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Map, Value, json};

const MIB: f64 = (1 << 20) as f64;
// Per connection in the internet scope, sized for Factorio with room to spare: play sends about 60 small UDP packets a
// second each way, a map download arrives at a few MB/s, and the client sends little more than input actions.
const DOWNLOAD: f64 = 8.0 * MIB;
const UPLOAD: f64 = MIB;
// One wisp packet in a WebSocket message: the client's 32 KiB TCP chunks and any UDP datagram (65,507 bytes).
const MESSAGE: u32 = 64 << 10;

#[derive(clap::Args)]
pub struct Options {
    /// The epoxy-server executable
    exe: PathBuf,
    /// The one server (host:port) UDP goes to
    server: Option<String>,
    /// Address and port to listen on
    #[arg(long, default_value = "0.0.0.0:4000")]
    bind: String,
    /// Serve wss:// with this certificate chain and private key (PEM files)
    #[arg(long, num_args = 2, value_names = ["CERT", "KEY"])]
    tls: Vec<PathBuf>,
    /// Admit only clients with a name and password from this file of name:password lines
    #[arg(long)]
    users: Option<PathBuf>,
    /// Let authenticated browser hosts lease this UDP port for incoming players
    #[arg(long, requires = "users", conflicts_with = "server", value_parser = clap::value_parser!(u16).range(1024..))]
    host_port: Option<u16>,
    /// Local IP for incoming game traffic, independent of the WebSocket listener
    #[arg(long, requires = "host_port")]
    host_bind: Option<std::net::IpAddr>,
    /// Allowed HTTP(S) page origin. Repeat for multiple sites. Omit to accept any origin.
    #[arg(long = "origin", env = "RELAY_ORIGINS", value_delimiter = ',', value_parser = origin)]
    origins: Vec<String>,
    /// Maximum simultaneous streams per connection
    #[arg(long, env = "RELAY_MAX_STREAMS", default_value_t = 32, value_parser = clap::value_parser!(u32).range(1..))]
    max_streams: u32,
    /// Maximum unacknowledged TCP packets per stream
    #[arg(long, env = "RELAY_BUFFER_PACKETS", default_value_t = 16, value_parser = clap::value_parser!(u32).range(1..))]
    buffer_packets: u32,
}

impl Options {
    pub fn run(self) -> Result<()> {
        let config = self.config()?;
        let e = Command::new(&self.exe)
            .args(["--format", "json", "/dev/stdin"])
            .stdin(relay_input(&config)?)
            .exec();
        Err(e).with_context(|| format!("running {}", self.exe.display()))
    }
}

fn origin(value: &str) -> Result<String> {
    let uri: http::Uri = value.parse()?;
    let scheme = uri
        .scheme_str()
        .context("expected an HTTP or HTTPS page origin")?;
    let authority = uri.authority().context("missing origin host")?;
    let host = authority.host().to_ascii_lowercase();
    ensure!(
        matches!(scheme, "http" | "https")
            && !host.is_empty()
            && !authority.as_str().contains(['@', '*', '%'])
            && !value.contains('#')
            && uri.path() == "/"
            && uri.query().is_none(),
        "expected a page origin such as https://play.example"
    );
    let mut origin = format!("{scheme}://{host}");
    if authority.as_str().len() != host.len() {
        let port = authority.port_u16().context("invalid origin port")?;
        if !matches!((scheme, port), ("http", 80) | ("https", 443)) {
            origin.push_str(&format!(":{port}"));
        }
    }
    Ok(origin)
}

// A pipe can fill before exec starts its reader. Keep the account list off disk and out of argv.
fn relay_input(config: &Value) -> io::Result<File> {
    let fd = unsafe { libc::memfd_create(c"relay".as_ptr(), libc::MFD_CLOEXEC) };
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    let mut file = unsafe { File::from_raw_fd(fd) };
    file.write_all(config.to_string().as_bytes())?;
    file.rewind()?;
    Ok(file)
}

impl Options {
    fn config(&self) -> Result<Value> {
        let server = self.server.as_deref();
        let bind = &self.bind;
        let tls = &self.tls;
        let users = self.users.as_deref();
        let host_port = self.host_port;
        if let Some(port) = host_port {
            ensure!(
                port >= 1024 && users.is_some() && server.is_none(),
                "--host-port requires --users, an unprivileged port and no fixed server"
            );
            ensure!(
                bind.parse::<std::net::SocketAddr>().is_ok(),
                "--host-port requires an IP address in --bind"
            );
        }
        let accounts = match users {
            Some(file) => accounts(file)?,
            None => Map::new(),
        };
        let mut c = json!({
            "server": {
                "bind": [if tls.is_empty() { "tcp" } else { "tlstcp" }, bind],
                "tls_keypair": (!tls.is_empty()).then_some(tls),
                "max_message_size": MESSAGE,
                "allowed_origins": (!self.origins.is_empty()).then_some(&self.origins),
            },
            "wisp": {
                "allow_wsproxy": false,
                "extensions": ["udp", "motd"],
                "buffer_size": self.buffer_packets,
                "max_streams": self.max_streams,
                "auth_extension": users.map(|_| "password"),
                "password_extension_users": accounts,
            },
            "stream": {
                "allow_tcp_hosts": [r"(^|\.)factorio\.com$"],
                "block_tcp_hosts": [".*"],
                "allow_tcp_ports": [[443, 443]],
                "block_tcp_ports": [[0, 65535]],
            },
        });
        // UDP to one server, or to any public address on ports from 1024: below lie DNS, NTP and other services no
        // Factorio server uses
        let (scope, udp, ports) = match server {
            None => {
                c["wisp"]["extensions"] = json!(["udp", "motd", "factorio"]);
                c["wisp"]["host_port"] = host_port.into();
                c["wisp"]["host_bind"] = json!(self.host_bind);
                c["wisp"]["read_limit"] = DOWNLOAD.into();
                c["wisp"]["write_limit"] = UPLOAD.into();
                for no in ["allow_loopback", "allow_multicast", "allow_non_global"] {
                    c["stream"][no] = false.into();
                }
                c["server"]["resolve_ipv6"] = true.into();
                let scope = match host_port {
                    Some(port) => format!("any public server, hosting on UDP port {port}"),
                    None => "any public server".into(),
                };
                (scope, ".*".into(), [1024, 65535])
            }
            Some(server) => {
                let (host, port) = address(server)?;
                c["server"]["resolve_ipv6"] = host.contains(':').into();
                let host = format!("(?i)^{}$", host.replace('.', r"\."));
                (format!("only {server}"), host, [port, port])
            }
        };
        c["wisp"]["motd_extension"] = scope.into();
        let s = &mut c["stream"];
        s["allow_udp_hosts"] = json!([udp]);
        s["block_udp_hosts"] = json!([".*"]);
        s["allow_udp_ports"] = json!([ports]);
        s["block_udp_ports"] = json!([[0, 65535]]);
        Ok(c)
    }
}

// A server as host:port, an IPv6 host in brackets.
fn address(server: &str) -> Result<(&str, u16)> {
    let (host, port) = server
        .rsplit_once(':')
        .with_context(|| format!("{server} is not host:port"))?;
    let host = host
        .strip_prefix('[')
        .and_then(|h| h.strip_suffix(']'))
        .unwrap_or(host);
    let valid = |c: char| c.is_ascii_alphanumeric() || ".:-".contains(c);
    ensure!(
        !host.is_empty() && host.chars().all(valid),
        "{host} is not a host name or address"
    );
    match port.parse() {
        Ok(port @ 1..) => Ok((host, port)),
        _ => bail!("{port} is not a port"),
    }
}

// name:password lines
fn accounts(file: &Path) -> Result<Map<String, Value>> {
    let text = fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
    let users = text
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| match l.split_once(':') {
            Some((name, password))
                if !name.is_empty() && name.len() < 256 && !password.is_empty() =>
            {
                Ok((name.into(), password.into()))
            }
            _ => bail!("{}: a line is not name:password", file.display()),
        })
        .collect::<Result<Map<_, _>>>()?;
    ensure!(!users.is_empty(), "{}: no accounts", file.display());
    Ok(users)
}

#[cfg(test)]
mod tests {
    use super::*;

    use clap::{Args, FromArgMatches};

    fn config(args: &[&str]) -> Result<Value> {
        let matches = Options::augment_args(clap::Command::new("relay"))
            .mut_args(|arg| arg.env(None::<&str>))
            .try_get_matches_from(["relay", "server"].into_iter().chain(args.iter().copied()))?;
        Options::from_arg_matches(&matches)?.config()
    }

    #[test]
    fn empty_users_file_does_not_disable_authentication() {
        assert!(config(&["--users", "/dev/null"]).is_err());
        assert!(config(&[]).unwrap()["wisp"]["auth_extension"].is_null());
    }

    #[test]
    fn hosting_requires_an_authenticated_internet_relay() {
        assert!(config(&["--host-port", "34197"]).is_err());
        let single = config(&["127.0.0.1:34197"]).unwrap();
        assert_eq!(single["wisp"]["extensions"], json!(["udp", "motd"]));
        assert!(config(&[]).unwrap()["wisp"]["host_port"].is_null());
    }

    #[test]
    fn optional_origins_and_stream_limits() {
        let defaults = config(&[]).unwrap();
        assert!(defaults["server"]["allowed_origins"].is_null());
        assert_eq!(defaults["wisp"]["buffer_size"], 16);
        assert_eq!(defaults["wisp"]["max_streams"], 32);
        let options = config(&[
            "--origin",
            "https://Game.Example:443/",
            "--origin",
            "http://[::1]:8080",
            "--max-streams",
            "64",
            "--buffer-packets",
            "32",
        ])
        .unwrap();
        assert_eq!(
            options["server"]["allowed_origins"],
            json!(["https://game.example", "http://[::1]:8080"])
        );
        assert_eq!(options["wisp"]["buffer_size"], 32);
        assert_eq!(options["wisp"]["max_streams"], 64);
        for arg in ["--max-streams", "--buffer-packets"] {
            assert!(config(&[arg, "0"]).is_err());
        }
        for value in [
            "null",
            "*",
            "https://*.example",
            "ws://server",
            "https://a/path",
            "https://x#f",
            "https://u@h",
            "http://a:70000",
            "https://a?x",
        ] {
            assert!(config(&["--origin", value]).is_err(), "{value}");
        }
    }

    #[test]
    fn relay_input_can_exceed_pipe_capacity() {
        let users: Map<_, _> = (0..4096)
            .map(|i| (i.to_string(), "test".repeat(16).into()))
            .collect();
        let config = json!({ "wisp": { "password_extension_users": users } });
        let input = relay_input(&config).unwrap();
        assert_eq!(serde_json::from_reader::<_, Value>(input).unwrap(), config);
    }
}
