set shell := ["bash", "-euo", "pipefail", "-c"]
set script-interpreter := ["bash", "-euo", "pipefail"]
set dotenv-load

# Builds of the game, as the archives in games/ name them
input := "space-age_linux-arm64"
server := if arch() == "aarch64" { "headless_linux-arm64" } else { "headless_linux" }
native := if arch() == "aarch64" { "space-age_linux-arm64" } else { "space-age_linux" }
pgo := env("PGO", "1")
optimizations := env("OPTIMIZATIONS", "default")
profiler := if env("HEAP_PROFILE", "0") == "1" { "record" } else { "profile" }

just := just_executable()
fw := "cargo run -q --release --locked -p fw --"
relay := "third_party/epoxy-tls/target/release/epoxy-server"
emsdk := "third_party/emsdk"
emsdk_version := "7.0.5"
emscripten := emsdk + "/upstream/emscripten"
emxx := emscripten + "/em++"
# sets EMSDK_NODE
node := "EMSDK_QUIET=1 source " + emsdk + "/emsdk_env.sh"

bits := env("WASM_BITS", "32")
wide := if bits == "64" { "64" } else if bits == "32" { "" } else { error("WASM_BITS must be 32 or 64") }
target := if wide == "64" { "wasm64-unknown-unknown" } else { "wasm32-wasip1-threads" }
memory := if wide == "64" { "16GB" } else { "4GB" }
runtime := "target/" + target + "/release/libruntime.a"
wink := "build/wink" + wide + "/out/mt"
out := "build/out" + wide + "/"
kit := "build/kit" + wide

# No local path in what the browser downloads.
remap := "--remap-path-prefix=$(rustc --print sysroot)=/rust --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo"
exceptions := "-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0"
cflags := "-m" + bits + " -c -O2 -pthread -msimd128 -mtail-call -fno-strict-aliasing -ffp-contract=off -Werror=parentheses -Werror=logical-not-parentheses"
cxxflags := cflags + " " + exceptions + " -Wno-c++11-narrowing -Wno-c99-designator -x c++"

# List recipes
default:
    @{{just}} --list --unsorted

# Check that the tools are installed
[script]
doctor:
    missing=()
    has() { command -v "$1" >/dev/null; }
    need() { for tool; do has "$tool" || missing+=("$tool"); done; }
    from() { printf '%s\n' "$@" | sort -VC; }
    need cargo rustup just git curl tar xz cc c++ cmake ninja bison flex python3 xvfb-run xauth
    if has python3 && ! python3 -c 'import ensurepip, sys, venv; sys.exit(sys.version_info < (3, 10))'; then
        missing+=("python3>=3.10 with venv")
    fi
    if has cmake && ! from 3.22.1 "$(cmake --version | awk 'NR == 1 {print $3}')"; then missing+=("cmake>=3.22.1"); fi
    if ((${#missing[@]})); then
        echo "missing host tools: ${missing[*]}" >&2
        exit 1
    fi
    echo "host tools are ready"
    prefix=${AARCH64_PREFIX:-/usr}
    sysroot=$prefix/aarch64-linux-gnu
    need qemu-aarch64 clang clang++ ld.lld wasm-ld
    from 2.38 "$(getconf GNU_LIBC_VERSION | cut -d' ' -f2)" || missing+=("host glibc>=2.38")
    if [[ ! -f $sysroot/include/stdio.h ]] || ! grep -aq __isoc23_fscanf "$sysroot/lib/libc.so.6" 2>/dev/null; then
        missing+=("AArch64 glibc>=2.38 under $sysroot")
    fi
    if has clang++ && [[ ! -f $(clang++ --target=aarch64-linux-gnu --sysroot="$sysroot" --gcc-toolchain="$prefix" \
        --print-file-name=libstdc++.a) ]]; then missing+=("AArch64 libstdc++"); fi
    if ((${#missing[@]})); then
        echo "just check also needs: ${missing[*]}" >&2
    else
        echo "differential test sysroot: $sysroot"
    fi

# Download the Rust dependencies
fetch:
    cargo fetch --locked
    cargo fetch --locked --manifest-path third_party/epoxy-tls/Cargo.toml

# Unpack the archives in games/ into build/game
[script]
extract:
    shopt -s nullglob
    archives=(games/factorio-*.tar*)
    ((${#archives[@]})) || { echo "no factorio-*.tar* archives in games/" >&2; exit 1; }
    for archive in "${archives[@]}"; do
        name=${archive##*/}
        out=build/game/${name%.tar*}
        [[ -d $out ]] && continue
        rm -rf "$out.part" && mkdir -p "$out.part"
        tar -xf "$archive" -C "$out.part"
        mv "$out.part" "$out"
    done

# Print the newest extracted game of a build
[script]
dir build=input:
    shopt -s nullglob
    dirs=(build/game/factorio-{{build}}_*/)
    ((${#dirs[@]})) || { echo "no build/game/factorio-{{build}}_*, run just extract" >&2; exit 1; }
    printf '%s\n' "${dirs[@]%/}" | sort -V | tail -n1

# Print the executable of that game
exe build=input:
    @ls -d "$({{just}} dir {{build}})"/factorio/bin/*/factorio

[private]
[script]
rules build:
    dir=$({{just}} dir {{build}})
    echo "crates/recomp/optimizations/${dir##*_}"

# Summarize what the translator reads from that executable
inspect build=input:
    @{{fw}} inspect "$({{just}} exe {{build}})"

# Run a relay on port 4000 for browser players (see `just relay --help`)
[positional-arguments]
relay *args: relay-build
    @{{fw}} relay {{relay}} "$@"

# Host a save on the native server, with a relay on port 4000
[positional-arguments]
[script]
host save *args: relay-build
    exe=$({{just}} exe {{server}})
    save=$1
    shift
    mkdir -p games/server
    config=$PWD/games/server/config.ini
    if [[ ! -f $config ]]; then
        { head -n1 crates/runtime/src/config.ini; printf '[path]\nread-data=__PATH__executable__/../../data\nwrite-data=%s\n[other]\nenable-crash-log-uploading=false\n' "$PWD/games/server"; } > "$config"
    fi
    [[ -f $save ]] || "$exe" --config "$config" --create "$save"
    {{fw}} relay {{relay}} 127.0.0.1:34197 &
    proxy=$!
    "$exe" --config "$config" --start-server "$save" --server-settings relay/server-settings.json "$@" <&0 &
    game=$!
    trap 'kill "$proxy" "$game" 2>/dev/null || true; wait' EXIT
    wait -n "$proxy" "$game"

# Install the Emscripten SDK, with its Node
[script]
emsdk:
    version={{emsdk_version}} installed={{emsdk}}/upstream/.installed
    [[ -x {{emxx}} && -f {{emsdk}}/.emscripten && $(cat $installed 2>/dev/null) == "$version" ]] && exit 0
    {{emsdk}}/emsdk install "$version"
    {{emsdk}}/emsdk activate "$version" >/dev/null
    echo "$version" > $installed

# Build mesa-wink, OpenGL on WebGPU, with threads (mt) or without (st)
wink variant="mt": emsdk
    WINK_MEMORY64={{if wide == "64" { "1" } else { "0" }}} WINK_EMSDK_VERSION=$(cat {{emsdk}}/upstream/.installed) \
        third_party/mesa-wink/wink/build.sh --variant={{variant}} --emsdk={{emsdk}} --build-dir=build/wink{{wide}}

# Build SDL for Emscripten, without GL
sdl: emsdk
    {{emscripten}}/emcmake cmake -S third_party/SDL -B build/sdl{{wide}} -G Ninja -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_FLAGS=-m{{bits}} -DCMAKE_CXX_FLAGS=-m{{bits}} \
        -DSDL_PTHREADS=ON -DSDL_OPENGL=OFF -DSDL_OPENGLES=OFF -DSDL_GPU=OFF -DSDL_RENDER=OFF -DSDL_CAMERA=OFF \
        -DSDL_HAPTIC=OFF -DSDL_SENSOR=OFF -DSDL_HIDAPI=OFF -DSDL_VIRTUAL_JOYSTICK=OFF -DSDL_DIALOG=OFF -DSDL_TRAY=OFF \
        -DSDL_DUMMYVIDEO=ON -DSDL_OFFSCREEN=OFF -DSDL_DUMMYAUDIO=ON -DSDL_DISKAUDIO=OFF -DSDL_TEST_LIBRARY=OFF >/dev/null
    cmake --build build/sdl{{wide}}

# Build clang and wasm-ld as one WebAssembly module, from the LLVM revision of the SDK
[script]
llvm: emsdk
    rev=$({{emsdk}}/upstream/bin/clang --version | grep -oE '[0-9a-f]{40}')
    built="$rev $({{just}} --show llvm | sha256sum)"
    [[ $(cat build/llvm/revision 2>/dev/null) == "$built" ]] && exit 0
    src=${XDG_CACHE_HOME:-$HOME/.cache}/factorio-web/llvm-$rev
    if [[ ! -d $src ]]; then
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
    link="-sMODULARIZE -sEXPORT_NAME=llvm -sENVIRONMENT=worker,node -sINVOKE_RUN=0 -sFORCE_FILESYSTEM"
    link+=" -sEXPORTED_RUNTIME_METHODS=callMain,FS -sALLOW_MEMORY_GROWTH -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=8MB -sMALLOC=mimalloc"
    cmake -Wno-author -S "$src/llvm" -B build/llvm -G Ninja -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_WARNINGS=OFF \
        -DCMAKE_TOOLCHAIN_FILE="$PWD/{{emscripten}}/cmake/Modules/Platform/Emscripten.cmake" -DCMAKE_EXE_LINKER_FLAGS="$link" \
        -DLLVM_ENABLE_PROJECTS="clang;lld" -DLLVM_TARGETS_TO_BUILD=WebAssembly -DLLVM_DEFAULT_TARGET_TRIPLE=wasm32-unknown-emscripten \
        -DLLVM_TOOL_LLVM_DRIVER_BUILD=ON "${off[@]}" -DCLANG_ENABLE_CIR=OFF -DCLANG_ENABLE_STATIC_ANALYZER=OFF -DCLANG_ENABLE_OBJC_REWRITER=OFF \
        -DLLVM_BUILD_STATIC=ON -DLLVM_ENABLE_PIC=OFF -DLLVM_ENABLE_THREADS=OFF -DLLVM_ENABLE_BACKTRACES=OFF -DLLVM_ENABLE_CRASH_OVERRIDES=OFF \
        -DLLVM_ENABLE_ZLIB=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_LIBXML2=OFF -DLLVM_ENABLE_LIBEDIT=OFF -DLLVM_ENABLE_LIBPFM=OFF \
        -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF -DLLVM_INCLUDE_EXAMPLES=OFF -DLLVM_INCLUDE_UTILS=OFF -DLLVM_INCLUDE_DOCS=OFF \
        -DHAVE_MALLINFO=OFF >/dev/null
    cmake --build build/llvm --target llvm-driver
    echo "$built" > build/llvm/revision

# Choose the optimizations of all later builds, from a list or as a text: just configure default -lane
[positional-arguments]
configure *choice:
    @{{fw}} configure .env --choice={{quote(optimizations)}} -- "$@"

# Translate a game into C, with PGO=0 without profiles, with OPTIMIZATIONS=<choice> as `just configure` writes it
[script]
translate build=input: runtime
    exe=$({{just}} exe {{build}})
    rules=$({{just}} rules {{build}})
    profiles=games/profiles/{{build}}/$(git hash-object "$exe")
    args=(--choice={{quote(optimizations)}})
    if [[ -d $rules ]]; then args+=(--optimizations "$rules"); fi
    if [[ {{quote(pgo)}} == 1 ]] && compgen -G "$profiles/*.cpuprofile" >/dev/null; then args+=(--profile "$profiles"); fi
    {{fw}} translate "$exe" {{out}}{{build}} --runtime {{runtime}} "${args[@]}"

# Carry the rules over to a new version of the game
[script]
adapt build=input: runtime
    shopt -s nullglob
    from=$(printf '%s\n' crates/recomp/optimizations/*/ | sort -V | tail -n1)
    to=$({{just}} rules {{build}})
    old=("build/game/factorio-{{build}}_$(basename "$from")"/factorio/bin/*/factorio)
    {{fw}} adapt "$from" "$to" "$({{just}} exe {{build}})" --runtime {{runtime}} --texts build/adapt "${old[@]/#/--old=}"

# List the optimizations, or those that have all the given tags: + is in the next build, - is left out
optimizations *tags:
    @{{fw}} optimizations --choice={{quote(optimizations)}} {{tags}}

# Check a translation against its Arm code
[script]
verify build=input: (translate build)
    cargo build -q --release --locked -p fw
    exe=$({{just}} exe {{build}})
    rules=$({{just}} rules {{build}})
    dir={{out}}{{build}}
    # Translating again leaves unchanged files alone.
    if [[ -f $dir/verified && ( ! -d $rules || ( -s $rules/translation && -z $(find "$rules" -newer "$dir/verified" -print -quit) ) ) \
        && -z $(find "$dir" target/release/fw -maxdepth 1 -newer "$dir/verified" \
        \( -name 'f*.c' -o -name dispatch.c -o -name rt.h -o -name fw \)) ]]; then exit 0; fi
    args=()
    if [[ -d $rules ]]; then args+=(--optimizations "$rules" --runtime {{runtime}}); fi
    target/release/fw check "$exe" "$dir" --choice={{quote(optimizations)}} "${args[@]}"
    if [[ ${#args[@]} != 0 && $(cat "$rules/executable" 2>/dev/null) == $(sha256sum "$exe" | cut -d' ' -f1) ]]; then
        for choice in all default; do
            text=$(target/release/fw translate "$exe" "$dir/plain" --choice=$choice --verify "${args[@]}" \
                | awk '$1 ~ /^(text|base|rule-sources)$/ {print $2} $1 == "bodies" {print > "/dev/stderr"}')
            if [[ $choice == all ]]; then everything=$text; fi
        done
        [[ ${everything#*$'\n'} == "${text#*$'\n'}" ]] || { echo "Different base translations" >&2; exit 1; }
        printf '%s\n' "${text%%$'\n'*}" "$everything" > "$rules/translation"
    fi
    touch "$dir/verified"

# Record a save's profile for later builds, with HEAP_PROFILE=1 (64 bits only) its allocations
[positional-arguments]
[script]
profile save build=input ticks="1200": (compile build) wink sdl (link out + build profiler)
    exe=$(realpath "$({{just}} exe "$2")")
    dest=$PWD/games/profiles/$2/$(git hash-object "$exe")
    mkdir -p "$dest"
    work=$(mktemp -d "$dest/.record-XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    run=$work/${work##*/.} extra=
    if [[ {{profiler}} == record ]]; then
        extra="$work/$(git hash-object -- "$1").heap64"
        export RECORD_PLACEMENT="$extra"
    else
        export RECORD_BRANCHES="$work/counts"
        # Guards already built in bypass lookup, so each run adds targets.
        if [[ -s {{out}}$2/calls.rsp ]]; then extra=$run.calls; export RECORD_CALLS="$extra"; fi
    fi
    {{node}}
    "$EMSDK_NODE" --cpu-prof --cpu-prof-dir="$work" "{{out}}$2/{{profiler}}.js" "$exe" \
        --benchmark "$(realpath "$1")" --benchmark-ticks "$3" --benchmark-consistency
    [[ -z $extra || -s $extra ]] || { echo "Missing profile ${extra##*/}" >&2; exit 1; }
    if [[ {{profiler}} == profile ]]; then {{fw}} branches collect "{{out}}$2/branches.key" "$work/counts" "$run.branches"; fi
    rm -f "$work/counts"
    mv "$work"/* "$dest/"

# Convert the game's shaders to WebGL2
assets build=input:
    @{{fw}} assets "$({{just}} dir {{build}})/factorio" {{out}}{{build}}

# Compile the translated C
compile build=input: (translate build) (assets build) (objects out + build)

# Link the game for Node
node build=input: (compile build) wink sdl (link out + build)

# Link the game for the page
web build=input: (compile build) wink sdl (link out + build "web")

# Run the game in Node
[positional-arguments]
run *args: node
    {{node}} && "$EMSDK_NODE" {{out}}{{input}}/main.js "$(realpath "$({{just}} exe)")" "$@"

# Compile the changed C files of a directory
[script]
objects dir: emsdk
    for c in "{{dir}}"/*.c; do [[ "$c.o" -nt "$c" && "$c.o" -nt "{{dir}}/rt.h" ]] || echo "$c"; done \
        | xargs -r -P "${JOBS:-$(nproc)}" -I{} bash -c '
            case "$1" in
                */shaders.c) exec {{emscripten}}/emcc {{cflags}} "$1" -o "$1.o" ;;
                *) exec {{emxx}} {{cxxflags}} "$1" -o "$1.o" ;;
            esac' _ {}

# Link a translated directory: main.js (node), game.js (web) or a profiler
link dir target="node": runtime (_link dir target)

# For tests that link in parallel: they have built the runtime.
[script]
_link dir target="node": (objects dir)
    # imports.c.o is linked last: its weak stand-ins fill what the runtime leaves undefined.
    dir="{{dir}}" flags=()
    clock=$(cat "$dir/clock-runtime")
    if [[ $clock != - && $clock != $(sha256sum {{runtime}} | cut -d' ' -f1) ]]; then
        echo "clock runtime changed, translate again" >&2
        exit 1
    fi
    module=$dir/{{if target == "node" { "main" } else if target == "web" { "game" } else { target }}}
    if [[ {{bits}} == 64 ]]; then
        mimalloc={{emscripten}}/system/lib/mimalloc
        flags+=(-sMALLOC=mimalloc -I"$mimalloc/include" -I"$mimalloc/src/arena" crates/runtime/src/spans.cpp)
    fi
    if [[ -f $dir/shaders.c.o ]]; then
        flags+=(-sMAX_WEBGL_VERSION=2 -sDEFAULT_TO_CXX @{{wink}}/wink.rsp --js-library crates/runtime/src/gl.js
            "$dir/shaders.c.o" build/sdl{{wide}}/libSDL3.a {{wink}}/lib/{libwink,libwink_webgpu,libwink_tint}.a)
    fi
    plan=$dir/{{if target == "record" { "record" } else { "placement" }}}.rsp
    if [[ {{bits}} == 64 && -s $plan ]]; then
        flags+=(@"$plan" -I"$dir" crates/recomp/src/placement.cpp)
    elif [[ {{target}} == record ]]; then
        echo "HEAP_PROFILE needs WASM_BITS=64 and map loading symbols" >&2
        exit 1
    fi
    if [[ {{target}} == profile ]]; then
        if [[ -s $dir/calls.rsp ]]; then flags+=(@"$dir/calls.rsp" -I"$dir" crates/recomp/src/calls.cpp); fi
        # The counters take 32 MiB of static data.
        flags+=(crates/recomp/src/branches.cpp -sINITIAL_MEMORY=256MB)
    fi
    case {{target}} in
        node|profile|record)
            flags+=(--profiling-funcs -sENVIRONMENT=node -sNODERAWFS -sNODE_HOST_ENV -sEXIT_RUNTIME -sSTACK_SIZE=1MB)
            if [[ -f $dir/shaders.c.o ]]; then flags+=(--js-library crates/runtime/src/node.js); fi ;;
        web)
            if [[ {{bits}} == 64 ]]; then
                flags+=(-sMEMORY_GROWTH_GEOMETRIC_CAP=16MB -Wl,--wrap=_mi_arena_reserve crates/runtime/src/arena.cpp)
            fi
            {{emxx}} -m{{bits}} -c -O2 -pthread -std=c++20 {{exceptions}} -I{{emscripten}}/system/lib/wasmfs \
                crates/runtime/src/files.cpp -o "$dir/files.o"
            # LLD compresses signed 32-bit address relocations as signed 64-bit values.
            if [[ {{bits}} == 64 ]]; then flags+=(-Wl,--compress-relocations); fi
            flags+=(--js-library crates/runtime/src/files.js "$dir/files.o" -Wl,--strip-debug
                -sENVIRONMENT=web,worker -sWASMFS -sFORCE_FILESYSTEM -sOFFSCREENCANVAS_SUPPORT -sJSPI -sEXPORTED_RUNTIME_METHODS=ENV) ;;
        *) echo "unknown link target {{target}}" >&2; exit 1 ;;
    esac
    # what fork.rs has the game's threads do for the child
    forked=(__syscall_{openat,stat64,lstat64,fstat64,newfstatat,getdents64,fcntl64,faccessat,chmod,fchmodat2,fchownat,mkdirat,renameat,unlinkat}
        __wasi_fd_{close,read,write,seek,fdstat_get})
    # Windows commits a fixed 4 GB up front.
    {{emxx}} -m{{bits}} -O1 -pthread {{exceptions}} -sPROXY_TO_PTHREAD -sALLOW_MEMORY_GROWTH -Wno-pthreads-mem-growth \
        @"$dir/image.rsp" --js-library=crates/runtime/src/{start,net,ui,sdl,fork}.js "${forked[@]/#/-Wl,--wrap=}" \
        "$dir"/f*.c.o "$dir/dispatch.c.o" {{runtime}} "${flags[@]}" -sMAXIMUM_MEMORY={{memory}} "$dir/imports.c.o" \
        -Wl,-Map="$module.map" -o "$module.js"
    # NaN bits are the engine's choice: fixed here in the libraries, guarded in the game's code.
    {{fw}} settle "$module.wasm" "$module.map"
    if [[ {{target}} == profile ]]; then
        {{fw}} branches count "$module.wasm" "$module.map" "$dir/branches.key"
    elif [[ -s $dir/branches.txt ]]; then
        {{fw}} branches hint "$module.wasm" "$module.map" "$dir/branches.txt" --share --choice={{quote(optimizations)}}
    else
        {{fw}} branches predict "$module.wasm" "$module.map" --choice={{quote(optimizations)}}
    fi

# Build the runtime library
[script]
runtime:
    args=()
    export RUSTFLAGS="${RUSTFLAGS:-} {{remap}}"
    if [[ {{bits}} == 64 ]]; then
        # wasm64 has no prebuilt core or alloc with atomics.
        export RUSTC_BOOTSTRAP=1 RUSTFLAGS="$RUSTFLAGS -Zllvm-target-feature=+atomics"
        args+=(-Zbuild-std=core,alloc)
    fi
    cargo build -q --release --locked -p runtime --target {{target}} "${args[@]}"

# Make the sprite caches and the read order with this machine's native game
cache build=input:
    @{{fw}} cache "$({{just}} exe {{native}})" "$({{just}} dir {{build}})/factorio/data" \
        crates/runtime/src/config.ini build/out/{{build}}/cache

# Assemble the site, with WASM_BITS=32 or 64 for one memory width
[script]
site build=input: (verify build) (web build) (cache build) (_link out + build)
    game={{out}}{{build}} cache=build/out/{{build}}/cache args=()
    nodes=(--memory{{bits}} "$game/main.js")
    if [[ ! -v WASM_BITS ]]; then
        WASM_BITS=64 {{just}} web {{build}}
        WASM_BITS=64 {{just}} _link build/out64/{{build}}
        args+=(--memory64 "build/out64/{{build}}/game.js")
        nodes+=(--memory64 "build/out64/{{build}}/main.js")
    fi
    {{node}}
    {{fw}} record "$({{just}} exe {{build}})" "$cache" "${nodes[@]}"
    {{fw}} site web "$({{just}} dir {{build}})/factorio/data" "$game/game.js" "$cache" build/site/{{build}} \
        "${args[@]}" --decoder "$game/main.js"

# Record how a browser links a game, with a stand-in for the game
[script]
kit: runtime wink sdl
    {{emsdk}}/upstream/bin/llvm-nm --defined-only --format=posix {{runtime}} 2>/dev/null | {{fw}} stand-in {{kit}} \
        --optimizations crates/recomp/optimizations
    {{emxx}} {{cxxflags}} -### {{kit}}/dispatch.c -o {{kit}}/dispatch.c.o 2> {{kit}}/compile.txt
    if [[ {{bits}} == 64 ]]; then
        placement="-m{{bits}} -O1 -pthread {{exceptions}} -I{{kit}} crates/recomp/src/placement.cpp"
        {{emxx}} $placement -c -### -o {{kit}}/placement.o 2> {{kit}}/placement.txt
        {{emxx}} $placement -E -P -frewrite-includes -o {{kit}}/placement.ii
    fi
    LLD_REPRODUCE={{kit}}/link.tar {{just}} _link {{kit}} web
    rm -rf {{kit}}/link && mkdir {{kit}}/link
    tar -xkf {{kit}}/link.tar -C {{kit}}/link --transform='s|.*/||'
    # The SDK's debug info names local paths.
    find {{kit}}/link -name '*.a' -exec {{emsdk}}/upstream/bin/llvm-strip --strip-debug {} +

# Assemble the page that builds the game from a visitor's archive
[script]
page: llvm
    for bits in 32 64; do WASM_BITS=$bits {{just}} kit; done
    # Translation peaks at 2.3 GB.
    RUSTFLAGS="{{remap}} -C link-arg=--max-memory=4294967296" cargo build -q --release --locked -p fw --lib --target wasm32-wasip1-threads
    {{fw}} page web build/llvm/bin/llvm target/wasm32-wasip1-threads/release/steps.wasm build/page \
        --kit 32=build/kit --kit 64=build/kit64 --optimizations crates/recomp/optimizations
    # The licenses of all it redistributes
    shopt -s nullglob globstar
    dawn=("${XDG_CACHE_HOME:-$HOME/.cache}"/mesa-wink/dawn/src-*/)
    texts=(LICENSE-MIT LICENSE-APACHE web/build/fonts/OFL.txt third_party/SDL/LICENSE.txt third_party/mesa-wink/docs/license.rst
        "${dawn[0]}"{LICENSE,third_party/{abseil-cpp,spirv-headers/src,spirv-tools/src}/LICENSE}
        {{emscripten}}/LICENSE {{emscripten}}/system/lib/**/{LICENSE*,COPYRIGHT})
    for crate in $(cargo tree --locked -p fw -p runtime -e normal --target wasm32-wasip1-threads --prefix none -f '{p}' \
        | awk 'NF == 2 {print $1 "-" substr($2, 2)}' | sort -u); do
        texts+=("${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/"$crate"/{LICENSE,COPYING,UNLICENSE}*)
    done
    {
        for text in "${texts[@]}"; do name=${text#*/registry/src/*/}; printf '\n%s\n\n' "${name#*/mesa-wink/dawn/}"; cat "$text"; done
        curl -fsSL https://raw.githubusercontent.com/WebAssembly/wasi-libc/wasi-sdk-27/{LICENSE,LICENSE-MIT,libc-bottom-half/cloudlibc/LICENSE}
        sed 's/<[^>]*>//g' "$(rustc --print sysroot)/share/doc/rust/COPYRIGHT-library.html"
    } > build/page/build/licenses.txt

# Assemble the site and serve it on localhost
serve build=input port="8000": (site build)
    @{{fw}} serve build/site/{{build}} --port {{port}}

[private]
relay-build:
    cargo build -q --release --locked --manifest-path third_party/epoxy-tls/Cargo.toml -p epoxy-server

# Check formatting, lint, test and verify the translation
check: emsdk
    cargo fmt --check
    {{node}} && WASM_BITS=32 "$EMSDK_NODE" --test --test-concurrency=1 web/build/worker.test.mjs crates/runtime/tests/*.mjs
    {{node}} && WASM_BITS=64 "$EMSDK_NODE" crates/runtime/tests/ui.mjs
    cargo clippy -q --locked --all-targets -- -D warnings
    cargo clippy -q --locked -p runtime --target wasm32-wasip1-threads -- -D warnings
    RUSTC_BOOTSTRAP=1 RUSTFLAGS=-Zllvm-target-feature=+atomics cargo clippy -q -Zbuild-std=core,alloc --release --locked \
        -p runtime --target wasm64-unknown-unknown -- -D warnings
    {{node}} && PATH="${EMSDK_NODE%/*}:$PATH" WASM_BITS=32 cargo test -q --locked
    {{node}} && PATH="${EMSDK_NODE%/*}:$PATH" WASM_BITS=64 cargo test -q --locked -p runtime --test diff
    if compgen -G 'build/game/factorio-{{input}}_*/' >/dev/null; then {{just}} verify; fi

# Verify the proofs, or one by module name
[positional-arguments]
[script]
prove module="": emsdk
    root=${XDG_CACHE_HOME:-"$HOME/.cache"}/factorio-web/anneal
    version=0.2.0-alpha.19
    export PATH="$root/bin:$PATH"
    if [[ $(cargo anneal --version 2>/dev/null) != "cargo-anneal $version" ]]; then
        cargo install --locked --root "$root" --version "=$version" cargo-anneal
    fi
    cargo anneal setup </dev/null
    shopt -s nullglob
    # a module's imports that are files here, each behind its own
    need() { for i in $(sed -n 's/^import //p' "$1.lean"); do if [[ -f $i.lean ]]; then need "$i"; fi; done; echo "$1"; }
    verified=0 translated=
    for proof in crates/*/proof/*/ crates/recomp/optimizations/*/*/; do
        name=$(basename "$proof")
        [[ -f ${proof}Proof.lean && ( -z $1 || $1 == "$name" ) ]] || continue
        dir=build/prove/$name src=${proof%/proof/*}/src/proof/$name.rs
        rm -rf "$dir" && mkdir -p "$dir" && cp crates/recomp/lean/*.lean "$proof"*.lean "$dir"
        if [[ -f ${proof}code ]]; then
            if [[ -z $translated ]]; then {{just}} translate; translated=1; fi
            cp {{out}}{{input}}/*.lean "$dir"
            {{fw}} lean "$({{just}} exe)" {{out}}{{input}} "${proof}code" "$dir"
            [[ -f $src ]] || src=crates/recomp/src/proof/offset.rs
        fi
        specs=$(cd "$dir" && need Spec | sort -u)
        files=()
        for m in $specs; do files+=(--spec-file "$m=$dir/$m.lean"); done
        for m in $(cd "$dir" && need Proof | sort -u | grep -vxF "$specs"); do files+=(--proof-file "$m=$dir/$m.lean"); done
        cargo anneal verify rustc "$src" --crate-name "${name//-/_}" "${files[@]}" --lean-memory-mb 7000
        rm -r "$dir"
        ((++verified))
    done
    ((verified)) || { echo "no matching optimization proofs" >&2; exit 1; }
