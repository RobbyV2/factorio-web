# Research

Facts and repositories behind porting Factorio with Space Age to the browser.

## Findings

- Factorio's Linux executables are unstripped position-independent ELF files. Symbols name all but a few functions, and DWARF line tables and inlining records cover the code. Class and struct layouts are absent. The Windows build's `factorio.pdb` has full type records, and the macOS dSYM has line tables only. `just inspect` prints the details for a given build.
- At load time the Linux builds link only glibc (`libc`, `libm`, `libresolv`, plus the `ld-linux` loader on x86-64). SDL 3, SDL_mixer 3, Wube's Lua 5.2 fork, libcurl, OpenSSL, zlib, zstd and Vorbis are compiled in. The window system, OpenGL, audio and Steam libraries are opened with `dlopen` while the game runs, and the executable loads without any of them installed.
- Linux rendering uses OpenGL 3.3. The shaders ship as GLSL 330 source in `data/core/graphics/shaders`, and some declare `samplerBuffer`, which WebGL2 lacks.
- The arm64 Linux build, available since 2.1, uses explicit acquire and release instructions for atomics and almost no fused multiply-adds. The x86-64 build relies on x86's stronger ordering of plain memory accesses, which WebAssembly lacks, leaving arm64 as the build to translate.
- The main menu, mod manager and save dialogs are native C++ on a modified Agui library. Lua mods can add GUI only inside a running game.
- Multiplayer is deterministic lockstep over UDP, port 34197 by default, with its own reliability layer. A server accepts only clients of its exact version.
- factorio.com endpoints send no CORS headers.
- Wisp v2 carries TCP and UDP streams over one WebSocket. It cannot accept inbound connections, and hosting a game from a browser takes a separate relay with a public UDP port.
- Chrome limits a WebAssembly module to 1 GiB and 1,000,000 functions. Memory64 makes memory access 10% to over 100% slower than wasm32. Firefox caps storage at 10 GiB until the user grants persistent storage.

| Browser feature | Chrome | Firefox |
|---|---|---|
| Threads (SharedArrayBuffer, with COOP and COEP headers) | 68 | 79 |
| Exception handling (exnref) | 137 | 131 |
| Memory64 | 133 | 134 |
| WebGL2 in an OffscreenCanvas | 69 | 105 |
| OPFS synchronous access (workers) | 102 | 111 |
| File picker API | 86 | none |

## Repositories

Used, as submodules in `third_party/`:

| Repository | Used for |
|---|---|
| [MercuryWorkshop/epoxy-tls](https://github.com/MercuryWorkshop/epoxy-tls) | wisp client library `wisp-mux` (MIT) and relay server `epoxy-server` (AGPL, run as a separate program) |
| [libsdl-org/SDL](https://github.com/libsdl-org/SDL) | headers of the SDL version compiled into the game, which define the struct layouts a replacement SDL layer reproduces |

Rust crates come from crates.io, pinned in `Cargo.lock`.

Studied for reference:

| Repository | What it is |
|---|---|
| [HeyPuter/gex](https://github.com/HeyPuter/gex) | x86-64 and arm64 Linux programs translated ahead of time to wasm, on a Linux kernel written in Rust (AGPL) |
| [pithings/unkernel](https://github.com/pithings/unkernel) | Linux 7.3 compiled to wasm, running unmodified arm64 programs through an interpreter and a runtime JIT. Guest OpenGL 2.1 and GLES 3.0 go through virglrenderer onto WebGL2, Vulkan onto WebGPU (GPL-2.0, SDK MIT) |
| [T4ctica1YT/UEWASM](https://github.com/T4ctica1YT/UEWASM) | Windows Unreal games translated to C, then wasm (AGPL) |
| [finalpantasy/recomp-forge](https://github.com/finalpantasy/recomp-forge) | Rust recompiler for x86-64 and arm64 that outputs C or Cranelift, no wasm output |
| [N64Recomp/N64Recomp](https://github.com/N64Recomp/N64Recomp) | Nintendo 64 to C, with patches and mods that replace functions |
| [hedge-dev/XenonRecomp](https://github.com/hedge-dev/XenonRecomp) | Xbox 360 to C++, where a port overrides any function and calls the original as `__imp__` |
| [hedge-dev/UnleashedRecomp](https://github.com/hedge-dev/UnleashedRecomp) | adds entries to the game's own title menu by replacing its code |
| [Zelda64Recomp/Zelda64Recomp](https://github.com/Zelda64Recomp/Zelda64Recomp) | installs mods from a file dialog or drag and drop |
| [sp00nznet/ps3recomp](https://github.com/sp00nznet/ps3recomp), [ran-j/PS2Recomp](https://github.com/ran-j/PS2Recomp), [rexglue/rexglue-sdk](https://github.com/rexglue/rexglue-sdk) | console recompilers that replace imported functions through generated tables |
| [lifting-bits/remill](https://github.com/lifting-bits/remill) | instruction semantics for x86-64 and arm64 |
| [yomaytk/elfconv](https://github.com/yomaytk/elfconv) | statically linked arm64 Linux programs to wasm, built on remill |
| [icicle-emu/icicle-emu](https://github.com/icicle-emu/icicle-emu) | Ghidra's instruction specifications (Sleigh) in Rust |
| [MercuryWorkshop/mesa-wink](https://github.com/MercuryWorkshop/mesa-wink) | desktop OpenGL up to 4.6 on WebGPU |
| [MercuryWorkshop/wisp-protocol](https://github.com/MercuryWorkshop/wisp-protocol) | the wisp v2 specification |
| [Octember/wisp-wt](https://github.com/Octember/wisp-wt) | wisp over WebTransport, with latency measurements |
| [MercuryWorkshop/celeste-wasm](https://github.com/MercuryWorkshop/celeste-wasm), [MercuryWorkshop/terraria-wasm](https://github.com/MercuryWorkshop/terraria-wasm) | browser ports that copy the player's game folder into OPFS. celeste-wasm also routes sockets through wisp |
| [gzuidhof/coi-serviceworker](https://github.com/gzuidhof/coi-serviceworker) | cross-origin isolation from a service worker on hosts that cannot set headers |
| [ikkei1/buffer-chest](https://github.com/ikkei1/buffer-chest) | Factorio's headless server in an emulated x86-64 machine in the browser |
| [Hornwitser/factorio_dissector](https://github.com/Hornwitser/factorio_dissector) | Wireshark dissector for the Factorio network protocol |
| [morganchristiansson/factorio-packettools](https://github.com/morganchristiansson/factorio-packettools) | protocol notes and a client that joins servers without the game |
| [wube/factorio-data](https://github.com/wube/factorio-data) | the game's Lua prototype files and changelog |
| [Rseding91/Factorio-Lua](https://github.com/Rseding91/Factorio-Lua) | source of the game's Lua 5.2 fork |
| [encounter/decomp-toolkit](https://github.com/encounter/decomp-toolkit), [encounter/objdiff](https://github.com/encounter/objdiff) | decompilation tools that keep per-game symbol and split lists as small text files |
| [akiselev/ghidra-cli](https://github.com/akiselev/ghidra-cli) | command line queries against a Ghidra project |
