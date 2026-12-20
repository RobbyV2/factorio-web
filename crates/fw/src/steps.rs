#![cfg(target_family = "wasm")]
//! The steps of a build in the browser that this workspace does itself. web/build/worker.js calls them on a thread of
//! its own, passing files in memory from `alloc`, and takes what they make through `write`.
use std::{
    io::{self, BufReader, Read},
    slice, str,
};

use anyhow::{Error, Result};
use recomp::Program;

// Both suspend the step until the worker is done. A failed write ends it with the worker's error.
#[link(wasm_import_module = "page")]
unsafe extern "C" {
    fn page_read(buf: *mut u8, len: usize) -> usize;
    fn page_write(name: *const u8, name_len: usize, data: *const u8, len: usize);
}

struct Archive;

impl Read for Archive {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        Ok(unsafe { page_read(buf.as_mut_ptr(), buf.len()) })
    }
}

fn archive() -> impl Read {
    BufReader::with_capacity(1 << 20, Archive)
}

fn put(name: &str, data: &[u8]) -> Result<()> {
    unsafe { page_write(name.as_ptr(), name.len(), data.as_ptr(), data.len()) };
    Ok(())
}

fn finish(result: Result<()>) {
    if let Err(e) = result {
        _ = put("error", format!("{e:#}").as_bytes());
    }
}

fn bytes(at: *const u8, len: usize) -> &'static [u8] {
    unsafe { slice::from_raw_parts(at, len) }
}

/// Memory for one input, kept until the instance ends.
#[unsafe(no_mangle)]
extern "C" fn alloc(len: usize) -> *mut u8 {
    vec![0; len].leak().as_mut_ptr()
}

#[unsafe(no_mangle)]
extern "C" fn identify(name: *const u8, name_len: usize) {
    let game = str::from_utf8(bytes(name, name_len))
        .map_err(Error::from)
        .and_then(|name| assets::unpack::identify(archive(), name));
    finish(game.and_then(|game| put("game", game.to_string().as_bytes())))
}

#[unsafe(no_mangle)]
extern "C" fn unpack() {
    finish(assets::unpack::unpack(archive(), &mut put))
}

#[unsafe(no_mangle)]
extern "C" fn translate(
    exe: *const u8,
    exe_len: usize,
    runtime: *const u8,
    runtime_len: usize,
    threads: usize,
) {
    let run = || {
        rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .use_current_thread()
            .build_global()?;
        let runtime = recomp::defined(bytes(runtime, runtime_len))?;
        let program = Program::parse(bytes(exe, exe_len))?;
        recomp::translate(&program, &mut put, false, &runtime, None)?;
        Ok(())
    };
    finish(run())
}

#[unsafe(no_mangle)]
extern "C" fn glue(template: *const u8, template_len: usize, wasm: *const u8, wasm_len: usize) {
    let js = assets::page::glue(bytes(template, template_len), bytes(wasm, wasm_len));
    finish(js.and_then(|js| put("game.js", js.as_bytes())))
}
