set shell := ["bash", "-euo", "pipefail", "-c"]

input := "space-age_linux-arm64"

# List recipes
default:
    @just --list --unsorted

# Fetch the pinned submodules
setup:
    git submodule update --init

# Unpack each archive in games/ into build/game/<archive name>
extract:
    #!/usr/bin/env bash
    set -euo pipefail
    shopt -s nullglob
    archives=(games/factorio-*.tar*)
    (( ${#archives[@]} )) || { echo "no factorio-*.tar* archives in games/" >&2; exit 1; }
    for archive in "${archives[@]}"; do
        name=${archive##*/}
        out=build/game/${name%.tar*}
        [[ -d $out ]] && continue
        rm -rf "$out.part" && mkdir -p "$out.part"
        tar -xf "$archive" -C "$out.part"
        mv "$out.part" "$out"
    done

# Print the newest extracted game of a build such as space-age_linux or headless_linux-arm64
dir build=input:
    #!/usr/bin/env bash
    set -euo pipefail
    shopt -s nullglob
    dirs=(build/game/factorio-{{build}}_*/)
    (( ${#dirs[@]} )) || { echo "no build/game/factorio-{{build}}_*, run just extract" >&2; exit 1; }
    printf '%s\n' "${dirs[@]%/}" | sort -V | tail -n1

# Print the executable of the newest extracted game of a build, for any disassembler or debugger
exe build=input:
    @ls -d "$({{just_executable()}} dir {{build}})"/factorio/bin/*/factorio

# Summarize what the translator reads from that executable
inspect build=input:
    @cargo run -q --release --locked -p fw -- inspect "$({{just_executable()}} exe {{build}})"

# Run the wisp relay that browser builds connect through
wisp:
    @cargo run -q --release --locked --manifest-path third_party/epoxy-tls/Cargo.toml -p epoxy-server -- wisp.toml

# Check formatting, lint and test
check:
    cargo fmt --check
    cargo clippy -q --all-targets -- -D warnings
    cargo test -q
