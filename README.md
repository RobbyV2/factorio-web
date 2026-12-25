# <img src="web/icon.png" alt="" width="44" align="absmiddle"> factorio-web

A project for porting Factorio (+ Space Age) to a browser by translating the game ahead of time into WebAssembly and also packaging it as an installable web app capable of joining multiplayer servers. This repository contains no game code or assets, you will need your own copy of the game.

This project also contains a versatile system for optimizations to translated game code. Uniquely, for many of the optimizations, [Anneal](https://github.com/google/anneal) is used to [prove in Lean](crates/check/proof/rows/) that low level code optimizations are valid. For example, we add a rule for skipping ARM64 register writes while provably ensuring that the game will never need them, keeping behavior identical.

Not affiliated with Wube Software. Factorio is a trademark of Wube Software.

![Factorio running in the browser](assets/factorio-web.gif)

To play without setting anything up, open [the build page](https://robbyv2.github.io/factorio-web/) and drop in your Linux arm64 archive from factorio.com. Your browser will build the game and store it locally.

## Linux setup

Install [rustup](https://rustup.rs/) and [just](https://github.com/casey/just) (`cargo install just --locked`). Rustup reads the compiler version and WebAssembly target from `rust-toolchain.toml`. On Debian or Ubuntu, install the host tools and software OpenGL driver with

```sh
sudo apt install build-essential git curl tar xz-utils cmake ninja-build bison flex \
    python3 python3-venv xvfb xauth libgl1 libglx-mesa0 libgl1-mesa-dri
```

Use CMake 3.22.1 or newer and Python 3.10 or newer. For the sake of not having multiple repo forks due to our patches, this repository includes the raw sources under `third_party/`.

```sh
git clone https://github.com/RobbyV2/factorio-web.git
cd factorio-web
just doctor
just fetch
mkdir -p games
```

`just fetch` downloads the dependencies for both the workspace and the relay. The first build installs the Emscripten SDK, including Node, and fetches mesa-wink’s build dependencies into the user cache.

Place your game archives in `games/` (make sure they're the same version).

| Archive | Needed for |
|---|---|
| `factorio-space-age_linux-arm64_*.tar.xz` | Translation on every host and sprite caches on arm64 |
| `factorio-space-age_linux_*.tar.xz` | Sprite caches on x86-64 |
| `factorio-headless_linux_*.tar.xz` or `factorio-headless_linux-arm64_*.tar.xz` | Only for `just host` |

Run `just extract` and then `just serve` to build and play on localhost. `just site` builds without starting the server. 

The optional `just check` suite compares translated programs against AArch64 Linux under QEMU. On x86-64 Debian or Ubuntu, install `clang lld qemu-user g++-aarch64-linux-gnu libc6-dev-arm64-cross`. Set `AARCH64_PREFIX` if the cross toolchain lives outside `/usr`. `just doctor` reports test prerequisites separately.

## Profile-guided builds

`just profile games/world.zip` runs a save through the Node build and records CPU samples under `games/profiles/`. Profile several saves to cover different workloads. The next `just site` uses profiles for the exact input executable to group hot functions, specialize indirect calls and tell the browser’s compiler which branches are rarely taken. Branch counts apply only to the code and memory width that recorded them. New CPU samples change the hot functions, so finish with one more run for each width (`WASM_BITS=64` for Memory64). Unexpected targets still use normal dispatch. Set `PGO=0` to build without profiles. The site contains neither the profiles nor the recorder.

## Verifying optimizations

`just prove` runs [Anneal](https://github.com/google/anneal) on the Rust and C code for each optimization in the proof suite. Each proof states what the game must observe before and after the change. For example, shortening the calculation of an inserter’s arm position must leave the inserter in the same state, and skipping a register write must preserve the value a later instruction reads, even across branches and loops.

Lean checks these claims for all inputs covered by their specifications. To check how the optimizations work together, `just check` runs the same programs under AArch64 Linux and WebAssembly and compares their output and exit status.

## Browser

Serve the contents of `build/site/space-age_linux-arm64/` on localhost or over HTTPS. On a first browser visit, the game starts while the remaining files download. The current menu simulation and files the game requests take priority.

The browser offers PWA installation once the full game is ready for offline play. An app launch finishes any interrupted installation before starting. Allow roughly 6 GiB of browser storage for Space Age, plus room for saves, mods and updates. **Settings -> Memory** limits the game’s Wasm linear memory.

The browser stores saves, mods and settings in site storage. Import and export saves in Load game, install mods in Mods, or drop a save or mod zip onto the page. If you find that the game settings file is malformed, the browser build keeps a copy as `config.ini.bak`.

By default, `just site` builds both memory widths. Browsers with Memory64 install the 64-bit game, which can grow to 16 GiB. Other browsers install the 32-bit game, which can grow to just under 4 GiB. Both start small. To build only one version, set `WASM_BITS=32` or `WASM_BITS=64`.

The memory slider applies immediately unless you set it below the current allocation. In that case the new limit takes effect on restart.

To train the 64-bit allocator, run `WASM_BITS=64 HEAP_PROFILE=1 just profile games/world.zip` on at least two different local saves. The next build can separate short-lived allocations during map loading when the other saves predict less fragmentation. The game still frees each object normally.

## Multiplayer

The browser sends game traffic over a WebSocket to a Wisp relay. The relay carries HTTPS to factorio.com for login, public games and account login. It forwards UDP to the game servers. Essentially, this whole model was inspired by everything done with Eaglercraft in efforts to port versions of Minecraft to web.

- `just relay` listens on port 4000 and allows UDP to public servers. Pass `host:port` to limit UDP to one destination.
- The general relay supports Factorio’s `_factorio._udp` SRV records. Clients fall back to ordinary connections on relays without this extension.
- Use `--host-bind` to listen for UDP players on a different IP from the WebSocket listener, for example when the WebSocket runs behind a local reverse proxy.
- To host from the browser, run `just relay --users users.txt --host-port 34197` on a machine with a reachable UDP port. Authenticate in **Settings -> Relay**, then host a multiplayer game on that same UDP port. Other players can then connect to the relay's address and UDP port. Your page will need to remain open for your client to be a server.
- `just host games/world.zip` starts a native headless server and a dedicated relay (or creates a save if not present). Server data and mods are stored in `games/server/`. Keep your saves outside `build/`. The included `relay/server-settings.json` disables account verification so players can join with a LAN name without needing to login (though, logging in is supported). If you aren't hosting the client, make sure you trust the hoster before logging in!

In **Settings → Relay**, enter the address and any required credentials. The dialog checks the connection as you type and shows the round trip and allowed destinations. The default address uses the page’s host and port 4000. Links can specify `?relay=wss://host:port/` or `?connect=host:port`. Changing the relay through a link or joining through one requires confirmation.

Browser APIs for forms have been implemented, so relay URLs and passwords can be remembered as on a normal website. On HTTPS, use a `wss://` relay with `--tls` or a reverse proxy. To require authentication, pass `--users` and a file containing one `name:password` entry per line.

The general relay allows UDP to public addresses on ports 1024–65535 and HTTPS to factorio.com. Each connection can receive 8 MiB/s and send 1 MiB/s. A relay restricted to a single game server has no rate limits.

Origin filtering is optional. Use `just relay --origin https://play.example.com` to accept WebSocket connections only from that page origin. Repeat `--origin` for additional sites.

Each connection allows 32 streams by default, with 16 unacknowledged TCP packets per stream. Adjust these with `--max-streams` and `--buffer-packets`. Both `just relay` and `just host` also read `RELAY_MAX_STREAMS`, `RELAY_BUFFER_PACKETS` and `RELAY_ORIGINS` (comma-separated).

## License

MIT or Apache-2.0, at your option. The projects under `third_party/` retain their own licenses.
