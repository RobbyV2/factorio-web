set shell := ["bash", "-euo", "pipefail", "-c"]
set dotenv-load

input := "space-age_linux-arm64"
server := if arch() == "aarch64" { "headless_linux-arm64" } else { "headless_linux" }
native := if arch() == "aarch64" { "space-age_linux-arm64" } else { "space-age_linux" }
relay := "third_party/epoxy-tls/target/release/epoxy-server"
emsdk := "third_party/emsdk"
emsdk_version := "7.0.5"
pgo := env("PGO", "1")
profiler := if env("HEAP_PROFILE", "0") == "1" { "record" } else { "profile" }
emcc := emsdk + "/upstream/emscripten/emcc"
emxx := emsdk + "/upstream/emscripten/em++"
bits := env("WASM_BITS", "32")
wide := if bits == "64" { "64" } else if bits == "32" { "" } else { error("WASM_BITS must be 32 or 64") }
target := if wide == "64" { "wasm64-unknown-unknown" } else { "wasm32-wasip1-threads" }
memory := if wide == "64" { "16GB" } else { "4GB" }
runtime := "target/" + target + "/release/libruntime.a"
# No local path in what the browser downloads
remap := "--remap-path-prefix=$(rustc --print sysroot)=/rust --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo"
wink := "build/wink" + wide + "/out/mt"
out := "build/out" + wide + "/"
kit := "build/kit" + wide
cflags := "-m" + bits + " -c -O2 -pthread -msimd128 -mrelaxed-simd -mtail-call -fno-strict-aliasing -ffp-contract=off"
cxxflags := cflags + " -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -Wno-c++11-narrowing -Wno-c99-designator -x c++"

# List recipes
default:
    @just --list --unsorted

# Check host tools needed for extraction, translation, graphics builds and site assembly
doctor:
    #!/usr/bin/env bash
    set -euo pipefail
    required=(cargo rustup just git curl tar xz cc c++ cmake ninja bison flex python3 xvfb-run xauth)
    missing=()
    for tool in "${required[@]}"; do command -v "$tool" >/dev/null || missing+=("$tool"); done
    if command -v python3 >/dev/null && ! python3 -c 'import ensurepip, sys, venv; sys.exit(sys.version_info < (3, 10))'; then
        missing+=("python3>=3.10 with venv")
    fi
    if command -v cmake >/dev/null && ! printf '%s\n' 3.22.1 "$(cmake --version | awk 'NR == 1 {print $3}')" | sort -VC; then
        missing+=("cmake>=3.22.1")
    fi
    if ((${#missing[@]})); then
        printf 'missing host tools: %s\n' "${missing[*]}" >&2
        exit 1
    fi
    printf 'host tools are ready\n'
    prefix=${AARCH64_PREFIX:-/usr}
    sysroot=$prefix/aarch64-linux-gnu
    for tool in qemu-aarch64 clang clang++ ld.lld wasm-ld; do command -v "$tool" >/dev/null || missing+=("$tool"); done
    if ! printf '%s\n' 2.38 "$(getconf GNU_LIBC_VERSION | cut -d' ' -f2)" | sort -VC; then
        missing+=("host glibc>=2.38")
    fi
    if [[ ! -f "$sysroot/include/stdio.h" ]] || ! grep -aq __isoc23_fscanf "$sysroot/lib/libc.so.6" 2>/dev/null; then
        missing+=("AArch64 glibc>=2.38 under $sysroot")
    fi
    if command -v clang++ >/dev/null; then
        lib=$(clang++ --target=aarch64-linux-gnu --sysroot="$sysroot" --gcc-toolchain="$prefix" --print-file-name=libstdc++.a)
        [[ -f "$lib" ]] || missing+=("AArch64 libstdc++")
    fi
    if ((${#missing[@]})); then
        printf 'just check also needs: %s\n' "${missing[*]}" >&2
    else
        printf 'differential test sysroot: %s\n' "$sysroot"
    fi

# Fetch all Rust dependencies from the two locked workspaces
fetch:
    cargo fetch --locked
    cargo fetch --locked --manifest-path third_party/epoxy-tls/Cargo.toml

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

# Run a wisp relay on port 4000 for any public server or a single host:port (see `just relay --help`)
[positional-arguments]
relay *args: relay-build
    @cargo run -q --release --locked -p fw -- relay {{relay}} "$@"

# Host a save on the native headless server with a dedicated relay on port 4000
[positional-arguments]
host save *args: relay-build
    #!/usr/bin/env bash
    set -euo pipefail
    exe=$({{just_executable()}} exe {{server}})
    save=$1
    shift
    mkdir -p games/server
    config=$PWD/games/server/config.ini
    if [[ ! -f "$config" ]]; then
        { head -n1 crates/runtime/src/config.ini; printf '[path]\nread-data=__PATH__executable__/../../data\nwrite-data=%s\n' "$PWD/games/server"; } > "$config"
    fi
    [[ -f "$save" ]] || "$exe" --config "$config" --create "$save"
    cargo run -q --release --locked -p fw -- relay {{relay}} 127.0.0.1:34197 &
    proxy=$!
    "$exe" --config "$config" --start-server "$save" --server-settings relay/server-settings.json "$@" <&0 &
    game=$!
    trap 'kill "$proxy" "$game" 2>/dev/null || true; wait' EXIT
    wait -n "$proxy" "$game"

# Install the Emscripten release pinned in the bundled SDK
emsdk:
    #!/usr/bin/env bash
    set -euo pipefail
    version={{emsdk_version}}
    [[ -x {{emcc}} && -f {{emsdk}}/.emscripten && $(cat {{emsdk}}/upstream/.installed 2>/dev/null) == "$version" ]] && exit 0
    {{emsdk}}/emsdk install "$version"
    {{emsdk}}/emsdk activate "$version" >/dev/null
    echo "$version" > {{emsdk}}/upstream/.installed

# Build mesa-wink's OpenGL on WebGPU for a thread variant (mt or st) into build/wink/out/<variant>
wink variant="mt": emsdk
    WINK_MEMORY64={{if wide == "64" { "1" } else { "0" }}} WINK_EMSDK_VERSION=$(cat {{emsdk}}/upstream/.installed) third_party/mesa-wink/wink/build.sh --variant={{variant}} \
        --emsdk={{emsdk}} --build-dir=build/wink{{wide}}

# Build SDL for Emscripten into build/sdl without GL (gl.rs creates the context)
sdl: emsdk
    {{emsdk}}/upstream/emscripten/emcmake cmake -S third_party/SDL -B build/sdl{{wide}} -G Ninja -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_FLAGS=-m{{bits}} -DCMAKE_CXX_FLAGS=-m{{bits}} \
        -DSDL_PTHREADS=ON -DSDL_OPENGL=OFF -DSDL_OPENGLES=OFF -DSDL_GPU=OFF -DSDL_RENDER=OFF -DSDL_CAMERA=OFF \
        -DSDL_HAPTIC=OFF -DSDL_SENSOR=OFF -DSDL_HIDAPI=OFF -DSDL_VIRTUAL_JOYSTICK=OFF -DSDL_DIALOG=OFF -DSDL_TRAY=OFF \
        -DSDL_DUMMYVIDEO=OFF -DSDL_OFFSCREEN=OFF -DSDL_DUMMYAUDIO=OFF -DSDL_DISKAUDIO=OFF -DSDL_TEST_LIBRARY=OFF >/dev/null
    cmake --build build/sdl{{wide}}

# Build clang and wasm-ld as one WebAssembly module, from the LLVM revision of the SDK, into build/llvm/bin
llvm: emsdk
    #!/usr/bin/env bash
    set -euo pipefail
    rev=$({{emsdk}}/upstream/bin/clang --version | grep -oE '[0-9a-f]{40}')
    built="$rev $({{just_executable()}} --show llvm | sha256sum)"
    [[ $(cat build/llvm/revision 2>/dev/null) == "$built" ]] && exit 0
    src=${XDG_CACHE_HOME:-$HOME/.cache}/factorio-web/llvm-$rev
    if [[ ! -d "$src" ]]; then
        rm -rf "$src.part" && mkdir -p "$src.part"
        curl -fsSL "https://github.com/llvm/llvm-project/archive/$rev.tar.gz" | tar -xz -C "$src.part" --strip-components=1 \
            "llvm-project-$rev"/{clang,cmake,libc,libunwind/include,lld,llvm,third-party}
        mv "$src.part" "$src"
    fi
    off=()
    for dir in "$src"/{llvm,clang}/tools/*/CMakeLists.txt; do
        tool=${dir%/*} kind=${dir#"$src"/} && tool=${tool##*/} kind=${kind%%/*}
        case $kind/$tool in llvm/llvm-driver|clang/driver) continue ;; esac
        name=${kind}_tool_${tool//-/_} && off+=("-D${name^^}_BUILD=OFF")
    done
    export CMAKE_BUILD_PARALLEL_LEVEL=${JOBS:-$(nproc)}
    # The page starts each tool with callMain on files it put into the module's memory file system.
    cmake -Wno-author -S "$src/llvm" -B build/llvm -G Ninja -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_WARNINGS=OFF \
        -DCMAKE_TOOLCHAIN_FILE="$PWD/{{emsdk}}/upstream/emscripten/cmake/Modules/Platform/Emscripten.cmake" \
        -DCMAKE_EXE_LINKER_FLAGS="-sMODULARIZE -sEXPORT_NAME=llvm -sENVIRONMENT=worker,node -sINVOKE_RUN=0 -sFORCE_FILESYSTEM -sEXPORTED_RUNTIME_METHODS=callMain,FS -sALLOW_MEMORY_GROWTH -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=8MB -sMALLOC=mimalloc" \
        -DLLVM_ENABLE_PROJECTS="clang;lld" -DLLVM_TARGETS_TO_BUILD=WebAssembly -DLLVM_DEFAULT_TARGET_TRIPLE=wasm32-unknown-emscripten \
        -DLLVM_TOOL_LLVM_DRIVER_BUILD=ON "${off[@]}" -DCLANG_ENABLE_CIR=OFF -DCLANG_ENABLE_STATIC_ANALYZER=OFF -DCLANG_ENABLE_OBJC_REWRITER=OFF \
        -DLLVM_BUILD_STATIC=ON -DLLVM_ENABLE_PIC=OFF -DLLVM_ENABLE_THREADS=OFF -DLLVM_ENABLE_BACKTRACES=OFF -DLLVM_ENABLE_CRASH_OVERRIDES=OFF \
        -DLLVM_ENABLE_ZLIB=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_LIBXML2=OFF -DLLVM_ENABLE_LIBEDIT=OFF -DLLVM_ENABLE_LIBPFM=OFF \
        -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF -DLLVM_INCLUDE_EXAMPLES=OFF -DLLVM_INCLUDE_UTILS=OFF -DLLVM_INCLUDE_DOCS=OFF \
        -DHAVE_MALLINFO=OFF >/dev/null
    cmake --build build/llvm --target llvm-driver
    echo "$built" > build/llvm/revision

# Translate the executable of a build into C under build/out/<build>, with the runtime's hooks
translate build=input: runtime
    #!/usr/bin/env bash
    set -euo pipefail
    exe=$({{just_executable()}} exe {{build}})
    args=()
    if [[ {{quote(pgo)}} == 1 && -d games/profiles/{{build}} ]]; then
        profiles=games/profiles/{{build}}/$(git hash-object "$exe")
        if compgen -G "$profiles/*.cpuprofile" >/dev/null; then args+=(--profile "$profiles"); fi
    fi
    cargo run -q --release --locked -p fw -- translate "$exe" {{out}}{{build}} --runtime {{runtime}} "${args[@]}"

# Record CPU samples, indirect calls and branches. WASM_BITS=64 HEAP_PROFILE=1 records placement instead of calls.
[positional-arguments]
profile save build=input ticks="1200": (compile build) wink sdl (link out + build profiler)
    #!/usr/bin/env bash
    set -euo pipefail
    exe=$(realpath "$({{just_executable()}} exe "$2")")
    dest=$PWD/games/profiles/$2/$(git hash-object "$exe")
    mkdir -p "$dest"
    work=$(mktemp -d "$dest/.record-XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    EMSDK_QUIET=1 source {{emsdk}}/emsdk_env.sh
    extra=
    if [[ {{profiler}} == record ]]; then
        extra="$work/$(git hash-object -- "$1").heap64"
        export RECORD_PLACEMENT="$extra"
    elif [[ -s "{{out}}$2/calls.rsp" ]]; then
        # Existing guards bypass lookup, so each run adds evidence for the remaining targets.
        extra="$work/${work##*/.}.calls"
        export RECORD_CALLS="$extra"
    fi
    if [[ {{profiler}} == profile ]]; then export RECORD_BRANCHES="$work/counts"; fi
    "$EMSDK_NODE" --cpu-prof --cpu-prof-dir="$work" "{{out}}$2/{{profiler}}.js" "$exe" \
        --benchmark "$(realpath "$1")" --benchmark-ticks "$3" --benchmark-consistency
    [[ -z "$extra" || -s "$extra" ]] || { echo "Missing profile ${extra##*/}" >&2; exit 1; }
    if [[ {{profiler}} == profile ]]; then
        cargo run -q --release --locked -p fw -- branches collect "{{out}}$2/branches.key" "$work/counts" "$dest/${work##*/.}.branches"
    fi
    mv "$work"/*.cpuprofile "$dest/"
    if [[ -n "$extra" ]]; then mv "$extra" "$dest/"; fi

# Convert the game shaders of a build into the WebGL2 shader table under build/out/<build>
assets build=input:
    @cargo run -q --release --locked -p fw -- assets "$({{just_executable()}} dir {{build}})/factorio" {{out}}{{build}}

# Compile the translated C of a build into wasm objects
compile build=input: (translate build) (assets build) (objects out + build)

# Link the game of a build for node: real files through NODERAWFS, no graphics
node build=input: (compile build) wink sdl (link out + build)

# Link the game of a build for the page into build/out/<build>/game.js
web build=input: (compile build) wink sdl (link out + build "web")

# Run the game in node as `qemu-aarch64 <exe> args` would
[positional-arguments]
run *args: node
    EMSDK_QUIET=1 source {{emsdk}}/emsdk_env.sh && "$EMSDK_NODE" {{out}}{{input}}/main.js "$(realpath "$({{just_executable()}} exe)")" "$@"

# Compile the C files of a translated directory into wasm objects, skipping those that are current
objects dir: emsdk
    #!/usr/bin/env bash
    set -euo pipefail
    for c in "{{dir}}"/*.c; do [[ "$c.o" -nt "$c" && "$c.o" -nt "{{dir}}/rt.h" ]] || echo "$c"; done \
        | xargs -r -P "${JOBS:-$(nproc)}" -I{} bash -c '
            c="$1"
            if [[ "${c##*/}" == shaders.c ]]; then
                exec {{emcc}} {{cflags}} "$c" -o "$c.o"
            fi
            exec {{emxx}} {{cxxflags}} "$c" -o "$c.o"
        ' _ {}

# Link a translated directory with the runtime into <dir>/main.js for node or <dir>/game.js for the page (web)
link dir target="node": runtime (_link dir target)

# The parallel guest tests already build the runtime once before translating.
_link dir target="node": (objects dir)
    #!/usr/bin/env bash
    set -euo pipefail
    # A game's directory holds its shader table (`just assets`) and links SDL and both GL backends, which the runtime's
    # SDL and GL hooks call. imports.c.o comes after the runtime: its weak stand-ins fill only the imports the runtime
    # leaves undefined.
    flags=()
    if [[ {{bits}} == 64 ]]; then flags+=(-sMALLOC=mimalloc); fi
    if [[ -f "{{dir}}/shaders.c.o" ]]; then
        flags+=(-sMAX_WEBGL_VERSION=2 -sDEFAULT_TO_CXX @{{wink}}/wink.rsp --js-library crates/runtime/src/gl.js
            "{{dir}}/shaders.c.o" build/sdl{{wide}}/libSDL3.a {{wink}}/lib/libwink.a
            {{wink}}/lib/libwink_webgpu.a {{wink}}/lib/libwink_tint.a)
    fi
    plan="{{dir}}/placement.rsp"
    if [[ {{target}} == record ]]; then
        plan="{{dir}}/record.rsp"
        [[ {{bits}} == 64 && -s "$plan" ]] || { echo "HEAP_PROFILE needs WASM_BITS=64 and map loading symbols" >&2; exit 1; }
    fi
    if [[ {{bits}} == 64 && -s "$plan" ]]; then
        flags+=(@"$plan" -I"{{dir}}" crates/recomp/src/placement.cpp)
    fi
    if [[ {{target}} == profile && -s "{{dir}}/calls.rsp" ]]; then
        flags+=(@"{{dir}}/calls.rsp" -I"{{dir}}" crates/recomp/src/calls.cpp)
    fi
    # The branch counters take 32 MiB of static data, more than image.rsp leaves.
    if [[ {{target}} == profile ]]; then flags+=(crates/recomp/src/branches.cpp -sINITIAL_MEMORY=256MB); fi
    case {{target}} in
        node|profile|record)
            out={{if target == "node" { "main" } else { target }}}.js
            flags+=(--profiling-funcs -sENVIRONMENT=node -sNODERAWFS -sNODE_HOST_ENV -sEXIT_RUNTIME -sSTACK_SIZE=1MB) ;;
        web)
            if [[ {{bits}} == 64 ]]; then
                flags+=(-sMEMORY_GROWTH_GEOMETRIC_CAP=16MB -Wl,--wrap=_mi_arena_reserve crates/runtime/src/arena.cpp)
            fi
            {{emxx}} -m{{bits}} -c -O2 -pthread -std=c++20 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -I{{emsdk}}/upstream/emscripten/system/lib/wasmfs \
                crates/runtime/src/files.cpp -o "{{dir}}/files.o"
            flags+=(--js-library crates/runtime/src/files.js "{{dir}}/files.o")
            out=game.js; flags+=(-Wl,--compress-relocations,--strip-debug -sENVIRONMENT=web,worker -sWASMFS -sFORCE_FILESYSTEM -sOFFSCREENCANVAS_SUPPORT -sJSPI
                -sEXPORTED_RUNTIME_METHODS=ENV) ;;
        *) echo "unknown link target {{target}}" >&2; exit 1 ;;
    esac
    # Memory grows: a fixed 4 GB is committed up front on Windows. Growth makes JS check the heap buffer at each access
    # (15 ns); emcc's remedy, -sGROWABLE_ARRAYBUFFERS=2, gives heap views that WebGL rejects in Firefox and Chromium.
    {{emxx}} -m{{bits}} -O1 -pthread -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -sPROXY_TO_PTHREAD -sALLOW_MEMORY_GROWTH \
        -Wno-pthreads-mem-growth @"{{dir}}/image.rsp" --js-library crates/runtime/src/start.js \
        --js-library crates/runtime/src/net.js --js-library crates/runtime/src/ui.js --js-library crates/runtime/src/sdl.js \
        "{{dir}}"/f*.c.o \
        "{{dir}}/dispatch.c.o" {{runtime}} "${flags[@]}" -sMAXIMUM_MEMORY={{memory}} "{{dir}}/imports.c.o" -Wl,-Map="{{dir}}/${out%.js}.map" -o "{{dir}}/$out"
    branches=(cargo run -q --release --locked -p fw -- branches)
    if [[ {{target}} == profile ]]; then
        "${branches[@]}" count "{{dir}}/profile.wasm" "{{dir}}/profile.map" "{{dir}}/branches.key"
    elif [[ -s "{{dir}}/branches.txt" ]]; then
        "${branches[@]}" hint "{{dir}}/${out%.js}.wasm" "{{dir}}/${out%.js}.map" "{{dir}}/branches.txt"
    fi

# Build the runtime staticlib that links into the browser module
runtime:
    #!/usr/bin/env bash
    set -euo pipefail
    args=()
    export RUSTFLAGS="${RUSTFLAGS:-} {{remap}}"
    if [[ {{bits}} == 64 ]]; then
        # wasm64 has no prebuilt atomics-enabled core or alloc.
        export RUSTC_BOOTSTRAP=1 RUSTFLAGS="$RUSTFLAGS -Zllvm-target-feature=+atomics"
        args+=(-Zbuild-std=core,alloc)
    fi
    cargo build -q --release --locked -p runtime --target {{target}} "${args[@]}"

# Make the sprite caches a build's page installs and its data read order with the host's native game under xvfb-run
cache build=input:
    @cargo run -q --release --locked -p fw -- cache "$({{just_executable()}} exe {{native}})" \
        "$({{just_executable()}} dir {{build}})/factorio/data" crates/runtime/src/config.ini build/out/{{build}}/cache

# Install both memory widths, or a single build with WASM_BITS=32 or 64
site build=input: (web build) (cache build) (_link out + build)
    #!/usr/bin/env bash
    set -euo pipefail
    args=()
    if [[ ! -v WASM_BITS ]]; then
        WASM_BITS=64 {{just_executable()}} web {{build}}
        args+=(--memory64 "build/out64/{{build}}/game.js")
    fi
    # Run the translated audio decoder at build time with the SDK's Node.
    EMSDK_QUIET=1 source {{emsdk}}/emsdk_env.sh
    args+=(--decoder "{{out}}{{build}}/main.js")
    cargo run -q --release --locked -p fw -- site web "$({{just_executable()}} dir {{build}})/factorio/data" \
        {{out}}{{build}}/game.js build/out/{{build}}/cache build/site/{{build}} "${args[@]}"

# Link the runtime for a stand-in that uses all of it, recording what a browser links a translated game with
kit: runtime wink sdl
    #!/usr/bin/env bash
    set -euo pipefail
    {{emsdk}}/upstream/bin/llvm-nm --defined-only --format=posix {{runtime}} 2>/dev/null \
        | cargo run -q --release --locked -p fw -- stand-in {{kit}}
    {{emxx}} {{cxxflags}} -### {{kit}}/dispatch.c -o {{kit}}/dispatch.c.o 2> {{kit}}/compile.txt
    if [[ {{bits}} == 64 ]]; then
        placement="-m{{bits}} -O1 -pthread -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -I{{kit}} crates/recomp/src/placement.cpp"
        {{emxx}} $placement -c -### -o {{kit}}/placement.o 2> {{kit}}/placement.txt
        {{emxx}} $placement -E -P -frewrite-includes -o {{kit}}/placement.ii
    fi
    LLD_REPRODUCE={{kit}}/link.tar {{just_executable()}} _link {{kit}} web
    rm -rf {{kit}}/link && mkdir {{kit}}/link
    tar -xkf {{kit}}/link.tar -C {{kit}}/link --transform='s|.*/||'
    # The SDK's libraries carry debug info, which names local paths.
    find {{kit}}/link -name '*.a' -exec {{emsdk}}/upstream/bin/llvm-strip --strip-debug {} +

# Assemble the page that builds the game from a visitor's archive into build/page. It holds no game file.
page: llvm
    #!/usr/bin/env bash
    set -euo pipefail
    for bits in 32 64; do WASM_BITS=$bits {{just_executable()}} kit; done
    # Translation peaks at 2.3 GB.
    RUSTFLAGS="{{remap}} -C link-arg=--max-memory=4294967296" \
        cargo build -q --release --locked -p fw --lib --target wasm32-wasip1-threads
    cargo run -q --release --locked -p fw -- page web build/llvm/bin/llvm target/wasm32-wasip1-threads/release/steps.wasm build/page \
        --kit 32=build/kit --kit 64=build/kit64
    # The licenses of all it redistributes
    shopt -s nullglob globstar
    dawn=("${XDG_CACHE_HOME:-$HOME/.cache}"/mesa-wink/dawn/src-*/)
    texts=(LICENSE-MIT LICENSE-APACHE web/build/OFL.txt third_party/SDL/LICENSE.txt third_party/mesa-wink/docs/license.rst
        "${dawn[0]}"{LICENSE,third_party/{abseil-cpp,spirv-headers/src,spirv-tools/src}/LICENSE}
        {{emsdk}}/upstream/emscripten/LICENSE {{emsdk}}/upstream/emscripten/system/lib/**/{LICENSE*,COPYRIGHT})
    for crate in $(cargo tree --locked -p fw -p runtime -e normal --target wasm32-wasip1-threads --prefix none -f '{p}' | awk 'NF == 2 {print $1 "-" substr($2, 2)}' | sort -u); do
        texts+=("${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/"$crate"/{LICENSE,COPYING,UNLICENSE}*)
    done
    {
        for text in "${texts[@]}"; do name=${text#*/registry/src/*/}; printf '\n%s\n\n' "${name#*/mesa-wink/dawn/}"; cat "$text"; done
        curl -fsSL https://raw.githubusercontent.com/WebAssembly/wasi-libc/wasi-sdk-27/{LICENSE,LICENSE-MIT,libc-bottom-half/cloudlibc/LICENSE}
        sed 's/<[^>]*>//g' "$(rustc --print sysroot)/share/doc/rust/COPYRIGHT-library.html"
    } > build/page/build/licenses.txt

# Assemble the site of a build, then serve it on localhost as a plain static host would
serve build=input port="8000": (site build)
    @cargo run -q --release --locked -p fw -- serve build/site/{{build}} --port {{port}}

[private]
relay-build:
    cargo build -q --release --locked --manifest-path third_party/epoxy-tls/Cargo.toml -p epoxy-server

# Check formatting, lint and test
check: emsdk
    cargo fmt --check
    cargo clippy -q --locked --all-targets -- -D warnings
    cargo clippy -q --locked -p runtime --target wasm32-wasip1-threads -- -D warnings
    RUSTC_BOOTSTRAP=1 RUSTFLAGS=-Zllvm-target-feature=+atomics cargo clippy -q -Zbuild-std=core,alloc --release --locked -p runtime --target wasm64-unknown-unknown -- -D warnings
    EMSDK_QUIET=1 source {{emsdk}}/emsdk_env.sh && PATH="${EMSDK_NODE%/*}:$PATH" WASM_BITS=32 cargo test -q --locked
    EMSDK_QUIET=1 source {{emsdk}}/emsdk_env.sh && PATH="${EMSDK_NODE%/*}:$PATH" WASM_BITS=64 cargo test -q --locked -p runtime --test diff

# Verify all optimization proofs, or one by module name
[positional-arguments]
prove module="":
    #!/usr/bin/env bash
    set -euo pipefail
    root=${XDG_CACHE_HOME:-"$HOME/.cache"}/factorio-web/anneal
    version=0.2.0-alpha.19
    export PATH="$root/bin:$PATH"
    if [[ $(cargo anneal --version 2>/dev/null) != "cargo-anneal $version" ]]; then
        cargo install --locked --root "$root" --version "=$version" cargo-anneal
    fi
    cargo anneal setup </dev/null
    shopt -s nullglob
    verified=0
    for proof in crates/*/proof/*/; do
        name=$(basename "$proof")
        [[ -z "$1" || "$1" == "$name" ]] || continue
        src=${proof%/proof/*}/src/proof/$name.rs
        cargo anneal verify rustc "$src" --crate-name "$name" \
            --spec-file "Spec=${proof}Spec.lean" --proof-file "Proof=${proof}Proof.lean"
        ((++verified))
    done
    ((verified)) || { echo "no matching optimization proofs" >&2; exit 1; }
