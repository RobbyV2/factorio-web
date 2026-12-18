# factorio-web

Tooling for porting Factorio with Space Age to the browser by translating the game ahead of time into WebAssembly and packaging it as an installable web app that joins multiplayer servers. The repository contains no game code or assets, and every build starts from your own copy of the game.

Not affiliated with Wube Software. Factorio is a trademark of Wube Software.

## Requirements

- Rust (version pinned in `rust-toolchain.toml`) and [just](https://github.com/casey/just)
- `tar`, `xz` and a C compiler

## Setup

```sh
git clone <repository url> factorio-web
cd factorio-web
just setup
```

Put the Linux archives from factorio.com (`factorio-space-age_linux*.tar.xz`, `factorio-headless_linux*.tar.xz`, any version) into `games/`, which git ignores.

## Use

`just` lists the recipes. A build is named by the part of its archive name between `factorio-` and the version, such as `space-age_linux-arm64` or `headless_linux`, and recipes use its newest extracted version. `research/README.md` lists findings and the repositories used and studied.

## Distribution

Everything under `build/` is derived from the game and stays on your machine. Wube's terms of service forbid distributing altered versions of the game.

## License

MIT or Apache-2.0, at your option.
