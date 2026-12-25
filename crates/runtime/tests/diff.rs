// Each C or C++ program in tests/guest runs natively under qemu-aarch64 and translated in node; stdout, stderr and
// exit status must match. Both runs reach UDP and TCP echo servers on port ECHO_PORT and bind UDP port HOST_PORT, the
// translated one through a wisp relay at WISP_URL (tests/relay.toml).
#[path = "../../recomp/tests/support/mod.rs"]
mod support;

use std::{
    collections::BTreeSet,
    ffi::OsStr,
    fs, io,
    io::Read,
    net::{TcpListener, TcpStream, UdpSocket},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::{Child, Command, ExitCode, Output, Stdio},
    sync::OnceLock,
    thread,
    time::{Duration, Instant},
};

use libtest_mimic::{Arguments, Failed, Trial};
use recomp::{Program, defined, translate_into};
use support::{first_difference, prefix};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const GUEST: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/guest");
const RELAY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/relay.toml");
const LOOPBACK: &str = "127.0.0.1";

type Env = [(&'static str, String); 3];

fn memory64() -> bool {
    std::env::var_os("WASM_BITS").is_some_and(|bits| bits == "64")
}

// Generated C can be byte-identical for both widths, but cached objects cannot be reused.
fn work() -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join(if memory64() { "wasm64" } else { "wasm32" })
}

fn ok(cmd: &mut Command) -> Result<Output, Failed> {
    Ok(support::ok(cmd)?)
}

fn just(args: &[&str]) -> Command {
    let mut cmd = Command::new("just");
    cmd.arg("--justfile")
        .arg(format!("{ROOT}/justfile"))
        .args(args);
    cmd
}

// what the runtime archive defines, built once for all cases
fn runtime() -> Result<&'static BTreeSet<String>, Failed> {
    static DEFINED: OnceLock<Result<BTreeSet<String>, String>> = OnceLock::new();
    let build = || -> Result<BTreeSet<String>, Failed> {
        ok(&mut just(&["runtime"]))?;
        let lib = String::from_utf8(ok(&mut just(&["--evaluate", "runtime"]))?.stdout)?;
        Ok(defined(&fs::read(Path::new(ROOT).join(lib.trim()))?)?)
    };
    DEFINED
        .get_or_init(|| build().map_err(|e| e.message().unwrap_or_default().to_owned()))
        .as_ref()
        .map_err(|e| e.as_str().into())
}

// Each run starts in an empty directory of its own, so files one run makes never meet the other, and is killed
// after two minutes, so a hang fails its case instead of holding up the suite.
fn guest(dir: &Path, name: &str, cmd: &mut Command) -> Result<Output, Failed> {
    let cwd = dir.join(name);
    let _ = fs::remove_dir_all(&cwd);
    fs::create_dir_all(&cwd)?;
    let mut child = cmd
        .current_dir(cwd)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let read = |mut pipe: Box<dyn Read + Send>| {
        thread::spawn(move || {
            let mut bytes = Vec::new();
            pipe.read_to_end(&mut bytes).map(|_| bytes)
        })
    };
    let stdout = read(Box::new(child.stdout.take().ok_or("no stdout")?));
    let stderr = read(Box::new(child.stderr.take().ok_or("no stderr")?));
    let start = Instant::now();
    let status = loop {
        match child.try_wait()? {
            Some(status) => break status,
            None if start.elapsed() > Duration::from_secs(120) => {
                child.kill()?;
                return Err(format!("{name} run timed out").into());
            }
            None => thread::sleep(Duration::from_millis(10)),
        }
    };
    let join = |t: thread::JoinHandle<std::io::Result<Vec<u8>>>| -> Result<Vec<u8>, Failed> {
        Ok(t.join().map_err(|_| "reading output failed")??)
    };
    Ok(Output {
        status,
        stdout: join(stdout)?,
        stderr: join(stderr)?,
    })
}

fn status(o: &Output) -> i32 {
    o.status
        .code()
        .unwrap_or_else(|| 128 + o.status.signal().unwrap_or(0))
}

// UDP and TCP echo servers on one free loopback port with nothing listening on the next, as net_echo.c expects.
fn echo() -> io::Result<u16> {
    loop {
        let tcp = TcpListener::bind((LOOPBACK, 0))?;
        let port = tcp.local_addr()?.port();
        let next_free = port
            .checked_add(1)
            .is_some_and(|next| TcpListener::bind((LOOPBACK, next)).is_ok());
        let udp = match (UdpSocket::bind((LOOPBACK, port)), next_free) {
            (Ok(udp), true) => udp,
            _ => continue,
        };
        thread::spawn(move || {
            for s in tcp.incoming().flatten() {
                thread::spawn(move || io::copy(&mut &s, &mut &s));
            }
        });
        thread::spawn(move || {
            let mut b = vec![0; 1 << 16];
            while let Ok((n, from)) = udp.recv_from(&mut b) {
                if udp.send_to(&b[..n], from).is_err() {
                    break;
                }
            }
        });
        return Ok(port);
    }
}

// A TCP port for the relay with its UDP twin for the relay's lease. Suites of other checkouts run at the same time:
// the listener on another loopback address reserves the number. Linux assigns ports from 32768.
fn reserve() -> Option<(TcpListener, u16)> {
    (4101..32768)
        .filter(|&p| TcpListener::bind((LOOPBACK, p)).is_ok())
        .filter(|&p| UdpSocket::bind(("0.0.0.0", p)).is_ok())
        .find_map(|p| Some((TcpListener::bind(("127.0.0.2", p)).ok()?, p)))
}

fn relay(port: u16) -> Result<Child, Failed> {
    ok(&mut just(&["relay-build"]))?;
    let config = work().join("relay.toml");
    fs::create_dir_all(work())?;
    fs::write(
        &config,
        fs::read_to_string(RELAY)?.replace("4101", &port.to_string()),
    )?;
    let exe = String::from_utf8(ok(&mut just(&["--evaluate", "relay"]))?.stdout)?;
    let mut relay = Command::new(Path::new(ROOT).join(exe.trim()))
        .arg(config)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    let start = Instant::now();
    while TcpStream::connect((LOOPBACK, port)).is_err() {
        if let Some(status) = relay.try_wait()? {
            return Err(format!("the relay exited with {status}; is port {port} in use?").into());
        }
        if start.elapsed() > Duration::from_secs(10) {
            relay.kill()?;
            relay.wait()?;
            return Err(format!("the relay is not listening on port {port}").into());
        }
        thread::sleep(Duration::from_millis(20));
    }
    Ok(relay)
}

// A guest program built for AArch64 in dir, and its translation linked for node in dir/out
fn build(src: &Path, dir: &Path, trace: bool) -> Result<(PathBuf, PathBuf), Failed> {
    let name = src.file_stem().ok_or("bad name")?;
    fs::create_dir_all(dir)?;
    let cxx = src.extension().is_some_and(|e| e == "cc");
    let exe = dir.join(name);
    ok(support::aarch64(if cxx { "clang++" } else { "clang" })
        .args(["-pthread", "-static-libgcc", "-gmlt"])
        .args(cxx.then_some("-static-libstdc++"))
        .arg(src)
        .args(["-Wl,--as-needed", "-lresolv"])
        .arg("-o")
        .arg(&exe))?;
    let out = dir.join("out");
    let bytes = fs::read(&exe)?;
    let program = Program::parse(&bytes)?;
    let registers = name == "registers" && !trace;
    if registers {
        // The callback reenters the tick. Exercise both the constant address
        // and the ordinary copy on the competing thread.
        let tick = program.names["_ZN3Map13runUpdateTickEP10LuaContext"]
            .first()
            .unwrap();
        let frame = format!(r#"{{"functionName":"f_{tick:x}","url":"wasm://game"}}"#);
        let samples = format!(
            r#"{{"nodes":[
            {{"id":1,"callFrame":{frame},"hitCount":1,"children":[2]}},
            {{"id":2,"callFrame":{frame},"hitCount":20}}
        ]}}"#
        );
        fs::write(dir.join("tick.cpuprofile"), samples)?;
    }
    let stats = translate_into(
        &program,
        &out,
        trace,
        runtime()?,
        registers.then_some(dir),
        &Default::default(),
    )?;
    if registers {
        let c = fs::read_to_string(out.join("f0000.c"))?;
        assert!(c.contains("TAIL(plain_"));
    }
    // the counts of shared_ptr and the guards of statics
    assert!(name != "atomics" || stats.narrowed > 0);
    ok(&mut just(&["_link", out.to_str().ok_or("bad path")?]))?;
    Ok((exe, out))
}

// time_* programs read the local time zone and run once per zone, named by TZ in both runs' environment.
const ZONES: [&str; 6] = [
    "UTC",
    "America/New_York",
    "Europe/Berlin",
    "Australia/Sydney",
    "Asia/Kolkata",
    "America/St_Johns",
];

fn case(src: &Path, env: &Env) -> Result<(), Failed> {
    let name = src.file_stem().ok_or("bad name")?;
    let dir = work().join("guest").join(name);
    let (_, out) = build(src, &dir, false)?;
    let zones: Vec<Option<&str>> = match name.to_string_lossy().starts_with("time_") {
        true => ZONES.into_iter().map(Some).collect(),
        false => vec![None],
    };
    for tz in zones {
        compare(&dir, name, &out, env, tz).map_err(|e| match tz {
            Some(tz) => format!("TZ={tz}: {}", e.message().unwrap_or_default()).into(),
            None => e,
        })?;
    }
    Ok(())
}

fn compare(
    dir: &Path,
    name: &OsStr,
    out: &Path,
    env: &Env,
    tz: Option<&str>,
) -> Result<(), Failed> {
    // named from the run's own directory, so /proc/self/exe has a relative path to resolve
    let exe = Path::new("..").join(name);
    let want = guest(
        dir,
        "qemu",
        Command::new("qemu-aarch64")
            .arg("-L")
            .arg(format!("{}/aarch64-linux-gnu", prefix()))
            .arg(&exe)
            .envs(env.clone())
            // qemu finds no gconv-modules.cache under the prefix and opens the host's, which names x86 modules; with
            // GCONV_PATH set glibc reads the prefix's gconv-modules instead
            .env("GCONV_PATH", "")
            .envs(tz.map(|tz| ("TZ", tz))),
    )?;
    let got = guest(
        dir,
        "node",
        Command::new("node")
            .arg(out.join("main.js"))
            .arg(&exe)
            .envs(env.clone())
            .env("FORK_BESIDE_THREADS", "1")
            .envs(tz.map(|tz| ("TZ", tz))),
    )?;
    let log = String::from_utf8_lossy(&got.stderr);
    // qemu's own report of a guest killed by a signal, which the exit status carries
    let want_stderr: Vec<&[u8]> = want
        .stderr
        .split_inclusive(|&b| b == b'\n')
        .filter(|l| !l.starts_with(b"qemu: uncaught target signal"))
        .collect();
    let want_stderr = want_stderr.concat();
    if let Some(d) = first_difference(&want.stdout, &got.stdout) {
        return Err(format!("stdout {d}\n{log}").into());
    }
    if let Some(d) = first_difference(&want_stderr, &got.stderr) {
        return Err(format!("stderr {d}").into());
    }
    match (status(&want), status(&got)) {
        (w, g) if w != g => Err(format!("exit status: want {w}, got {g}\n{log}").into()),
        _ => Ok(()),
    }
}

// `fw translate --trace` prints the address of each instruction run in the executable, the sequence qemu logs with
// -one-insn-per-tb -d exec,nochain less the load base, apart from the PLT (its header and a 16-byte stub per
// import), which the translation leaves out by calling imports directly.
fn trace() -> Result<(), Failed> {
    let dir = work().join("trace");
    let (exe, out) = build(&Path::new(GUEST).join("jump.c"), &dir, true)?;
    let log = dir.join("qemu.log");
    guest(
        &dir,
        "qemu",
        Command::new("qemu-aarch64")
            .arg("-L")
            .arg(format!("{}/aarch64-linux-gnu", prefix()))
            .args(["-one-insn-per-tb", "-d", "exec,nochain", "-D"])
            .arg(&log)
            .arg(&exe),
    )?;
    let got = guest(
        &dir,
        "node",
        Command::new("node").arg(out.join("main.js")).arg(&exe),
    )?;
    let data = fs::read(&exe)?;
    let p = Program::parse(&data)?;
    let main = p
        .names
        .get("main")
        .and_then(|a| a.first())
        .ok_or("no main")?;
    let stubs = p.stubs.keys();
    let plt = stubs.clone().next().map_or(0, |a| a - 32)..stubs.last().map_or(0, |a| a + 16);
    // Trace <cpu>: <host code> [<cs base>/<pc>/<flags>/<cflags>] <symbol>
    let log = fs::read_to_string(&log)?;
    let pcs: Vec<(u64, &str)> = log
        .lines()
        .filter_map(|l| {
            let (fields, symbol) = l.split_once('[')?.1.split_once(']')?;
            Some((
                u64::from_str_radix(fields.split('/').nth(1)?, 16).ok()?,
                symbol.trim(),
            ))
        })
        .collect();
    let base = pcs
        .iter()
        .find(|(_, s)| *s == "main")
        .ok_or("qemu ran no main")?
        .0
        - main;
    let want: String = pcs
        .iter()
        .map(|(pc, _)| pc.wrapping_sub(base))
        .filter(|a| *a < p.end() && !plt.contains(a))
        .map(|a| format!("{a:016x}\n"))
        .collect();
    match first_difference(want.as_bytes(), &got.stderr) {
        Some(d) => Err(format!("trace {d}").into()),
        None => Ok(()),
    }
}

fn main() -> ExitCode {
    let echo = echo().expect("starting the echo servers");
    let (_reserved, port) = reserve().expect("no free port for the relay");
    let mut relay = relay(port).expect("starting the relay");
    let env: Env = [
        ("ECHO_PORT", echo.to_string()),
        ("HOST_PORT", port.to_string()),
        (
            "WISP_URL",
            format!("ws://guest:loopback@{LOOPBACK}:{port}/"),
        ),
    ];
    let mut sources: Vec<PathBuf> = fs::read_dir(GUEST)
        .and_then(|d| d.map(|e| e.map(|e| e.path())).collect())
        .expect("reading tests/guest");
    sources.retain(|p| {
        p.extension().is_some_and(|e| e == "c" || e == "cc")
            && (memory64()
                || !p
                    .file_stem()
                    .is_some_and(|s| s.to_string_lossy().ends_with("memory64")))
    });
    sources.sort();
    let trials = sources
        .into_iter()
        .map(|src| {
            let name = src
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            let env = env.clone();
            Trial::test(name, move || case(&src, &env))
        })
        .chain([Trial::test("trace", trace)])
        .collect();
    let code = libtest_mimic::run(&Arguments::from_args(), trials).exit_code();
    relay
        .kill()
        .and_then(|()| relay.wait())
        .expect("stopping the relay");
    code
}
