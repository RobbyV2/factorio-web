// What the differential tests of the translator and of the runtime share: aarch64 builds against the glibc and GCC
// installed under AARCH64_PREFIX (default /usr, where distribution cross packages go), and output comparison.
use std::{
    env,
    process::{Command, Output},
};

pub fn prefix() -> String {
    env::var("AARCH64_PREFIX").unwrap_or_else(|_| "/usr".into())
}

pub fn aarch64(compiler: &str) -> Command {
    let prefix = prefix();
    let mut cmd = Command::new(compiler);
    cmd.args(["--target=aarch64-linux-gnu", "-O2", "-fuse-ld=lld"])
        .arg(format!("--sysroot={prefix}/aarch64-linux-gnu"))
        .arg(format!("--gcc-toolchain={prefix}"));
    cmd
}

pub fn run(cmd: &mut Command) -> Result<Output, String> {
    cmd.output().map_err(|e| format!("{cmd:?}: {e}"))
}

pub fn ok(cmd: &mut Command) -> Result<Output, String> {
    let out = run(cmd)?;
    match out.status.success() {
        true => Ok(out),
        false => Err(format!("{cmd:?}\n{}", String::from_utf8_lossy(&out.stderr))),
    }
}

pub fn first_difference(want: &[u8], got: &[u8]) -> Option<String> {
    if want == got {
        return None;
    }
    let (expected, actual) = (String::from_utf8_lossy(want), String::from_utf8_lossy(got));
    let line = expected
        .lines()
        .chain(["(end)"])
        .zip(actual.lines().chain(["(end)"]))
        .enumerate()
        .find(|(_, (w, g))| w != g);
    Some(match line {
        Some((n, (w, g))) => format!("line {}: want {w:?}, got {g:?}", n + 1),
        None => {
            let at = want.iter().zip(got).take_while(|(w, g)| w == g).count();
            format!("byte {at}: want {:?}, got {:?}", want.get(at), got.get(at))
        }
    })
}
