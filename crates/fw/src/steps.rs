#![cfg(target_family = "wasm")]
//! What web/build/worker.js calls: files come in through `alloc`, results leave through `write`.
use std::{
    collections::BTreeSet,
    io::{self, BufReader, Read},
    slice, str,
};

use anyhow::{Error, Result};
use recomp::{Optimizations, Program};

mod choice;
use choice::Choice;

// Both suspend the step. A failed write ends it.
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

#[unsafe(no_mangle)]
extern "C" fn alloc(len: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; len].into_boxed_slice()).cast()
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

fn share(threads: usize) -> Result<()> {
    Ok(rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .use_current_thread()
        .build_global()?)
}

// `optimizations` are the rules of the game's version, or nothing. Answers what the page's list shows for a choice.
#[unsafe(no_mangle)]
extern "C" fn choose(
    optimizations: *const u8,
    optimizations_len: usize,
    choice: *const u8,
    choice_len: usize,
    bits: u32,
) {
    // This worker lives across clicks, unlike the single-use build workers.
    let take = |p: *const u8, n| unsafe {
        Box::from_raw(std::ptr::slice_from_raw_parts_mut(p.cast_mut(), n))
    };
    let (bundle, text) = (
        take(optimizations, optimizations_len),
        take(choice, choice_len),
    );
    let run = || {
        let list = choice::list(&bundle)?;
        let choice = Choice::read(&list, str::from_utf8(&text)?);
        put("choice", &serde_json::to_vec(&choice.view(Some(bits)))?)
    };
    finish(run())
}

#[unsafe(no_mangle)]
extern "C" fn translate(
    exe: *const u8,
    exe_len: usize,
    runtime: *const u8,
    runtime_len: usize,
    optimizations: *const u8,
    optimizations_len: usize,
    choice: *const u8,
    choice_len: usize,
    threads: usize,
) {
    let run = || {
        share(threads)?;
        let archive = bytes(runtime, runtime_len);
        let exe = bytes(exe, exe_len);
        let bundle = bytes(optimizations, optimizations_len);
        let choice = str::from_utf8(bytes(choice, choice_len))?;
        let off = choice::off(&choice::list(bundle)?, choice, &BTreeSet::new())?;
        let mut optimizations = match bundle {
            [] => Optimizations::default(),
            bundle => Optimizations::new(bundle, exe)?,
        }
        .without(off);
        let runtime = optimizations.runtime(archive)?;
        let program = Program::parse(exe)?;
        let stats = optimizations.translate_browser(&program, &mut put, &runtime, choice)?;
        let checked = match stats.optimizations.checked {
            Some(_) => "checked",
            None => "not checked",
        };
        let report = format!("{}, translation {checked}", stats.optimizations);
        put("optimizations", report.as_bytes())
    };
    finish(run())
}

#[unsafe(no_mangle)]
extern "C" fn settle(
    wasm: *const u8,
    wasm_len: usize,
    map: *const u8,
    map_len: usize,
    choice: *const u8,
    choice_len: usize,
    threads: usize,
) {
    let run = || {
        share(threads)?;
        let map = str::from_utf8(bytes(map, map_len))?;
        let (code, _) = recomp::open::settle(bytes(wasm, wasm_len), map)?;
        let choice = str::from_utf8(bytes(choice, choice_len))?;
        let code = match choice::linked(choice, "static-branch-hints")? {
            true => recomp::hints::static_hints(&code, map)?.0,
            false => code,
        };
        put("game.wasm", &code)
    };
    finish(run())
}

#[unsafe(no_mangle)]
extern "C" fn glue(template: *const u8, template_len: usize, wasm: *const u8, wasm_len: usize) {
    let js = assets::page::glue(bytes(template, template_len), bytes(wasm, wasm_len));
    finish(js.and_then(|js| put("game.js", js.as_bytes())))
}
