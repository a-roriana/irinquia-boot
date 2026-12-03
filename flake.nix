{
  description = "irinquia: bootstrapping compiler, standard library and formalization";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      # `x86_64-darwin` is unsupported by the pinned nixpkgs, so it is not
      # listed.  `nix flake check` / `nix flake show` only force the `checks`
      # of the platform they run on; the other entries stay lazy.
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
      forAllSystems = f:
        nixpkgs.lib.genAttrs systems
        (system: f (import nixpkgs { inherit system; }));

      # Lean library (and its `Irinquia/` module tree) that the check builds.
      leanLibrary = "Irinquia";

      # LLVM 21.1: inkwell is built with features ["llvm21-1"], so llvm-sys 211
      # needs the matching `llvm-config`, headers and shared library.
      mkIrq = pkgs: pkgs.rustPlatform.buildRustPackage {
        pname = "irq";
        version = "0.1.0";
        src = self;

        cargoLock.lockFile = ./Cargo.lock;
        cargoBuildFlags = [ "--features" "native" ];
        # The end-to-end tests spawn real compilers and need the whole
        # bootstrap tree; they run from `nix develop`, not inside this build.
        doCheck = false;

        nativeBuildInputs = [ pkgs.pkg-config pkgs.autoPatchelfHook ];
        buildInputs = [
          pkgs.llvmPackages_21.llvm
          pkgs.llvmPackages_21.llvm.lib
          pkgs.libffi
          pkgs.libxml2
          pkgs.zlib
          pkgs.zstd
          pkgs.stdenv.cc.cc.lib
        ];
        LLVM_SYS_211_PREFIX = "${pkgs.llvmPackages_21.llvm.dev}";

        meta = {
          description = "irq: the Stage-0 (Rust) irinquia compiler";
          mainProgram = "irq";
          platforms = systems;
        };
      };

      # The self-hosted compiler, packaged so a sibling repository can consume
      # it as a path flake input and write `(import std/box)` instead of a
      # fragile relative path into `irinquia-boot/std/`.
      mkStage2 = pkgs: let
        llvm = pkgs.llvmPackages_21.llvm;
        stage0 = self.packages.${pkgs.stdenv.hostPlatform.system}.irq;
      in pkgs.stdenv.mkDerivation {
        pname = "irq-stage2";
        version = "0.1.0";
        src = self;

        nativeBuildInputs = [
          pkgs.pkg-config
          pkgs.makeWrapper
          pkgs.autoPatchelfHook
          llvm.dev
          stage0
        ];
        buildInputs = [
          llvm
          llvm.lib
          pkgs.libffi
          pkgs.libxml2
          pkgs.zlib
          pkgs.zstd
          pkgs.ncurses
          pkgs.stdenv.cc.cc.lib
        ];
        LLVM_SYS_211_PREFIX = "${llvm.dev}";

        buildPhase = ''
          runHook preBuild
          mkdir -p build
          # The prebuilt runtime and LLVM-C shim shipped in share/irq.
          cc -O2 -fno-strict-aliasing -c runtime/irq_runtime.c -o build/irq_runtime.o
          cc -O2 -fno-strict-aliasing -c runtime/irq_llvm.c -o build/irq_llvm.o \
            $(llvm-config --cflags)
          LLVM_LINK="$(llvm-config --ldflags --libs --system-libs | tr '\n' ' ')"

          # Stage 0 (`irq`) -> stage 1 -> stage 2.  The entry is `compiler.irq`,
          # the assembled compiler (selfhost driver + `std/elab` sugar modules);
          # `selfhost/main.irq` is the bare core-only variant.
          irq compiler.irq -o build/stage1
          IRQ_RUNTIME_O="$PWD/build/irq_runtime.o" \
          IRQ_LD_EXTRA="$PWD/build/irq_llvm.o $LLVM_LINK" \
            build/stage1 compiler.irq --build -o build/stage2

          # Smoke test: stage 2 has to compile and run a real program, and
          # resolve `std:` imports through the packaged `std/`.
          IRQ_STD_DIR="$PWD/std" IRQ_RUNTIME_O="$PWD/build/irq_runtime.o" \
            build/stage2 tests/programs/hello.irq --build -o build/hello
          build/hello | grep -q 'hello'
          runHook postBuild
        '';

        installPhase = ''
          runHook preInstall
          mkdir -p $out/bin $out/share/irq/std $out/share/irq/selfhost
          cp build/stage2 $out/bin/irq-stage2
          cp build/irq_runtime.o build/irq_llvm.o $out/share/irq/
          # The whole `std/` tree (including `std/elab/`) plus the `Elab`
          # signature unit `std/elab.irq` imports through `../selfhost/`.
          cp -r std/. $out/share/irq/std/
          cp selfhost/elab_hook.irq $out/share/irq/selfhost/
          # `irq` is the self-hosted compiler with the packaged standard
          # library and runtime objects wired in, so it works from any
          # directory: `(import std/box)` resolves through `IRQ_STD_DIR`, and
          # `--build` finds `irq_runtime.o` through `IRQ_RUNTIME_DIR`.
          makeWrapper $out/bin/irq-stage2 $out/bin/irq \
            --set-default IRQ_STD_DIR $out/share/irq/std \
            --set-default IRQ_RUNTIME_DIR $out/share/irq
          runHook postInstall
        '';

        meta = {
          description = "irq: the self-hosted irinquia compiler with bundled std/ and runtime objects";
          mainProgram = "irq";
          platforms = systems;
        };
      };
      # Lean 4 wrapped so every `lake` / `lean` invocation runs inside a hard
      # cgroup memory cap via `systemd-run --user --scope` (`MemoryMax=${mem}M`,
      # `MemorySwapMax=0`; default 1024 MiB, `LEAN_MAX_MEMORY` overrides, `0` or
      # empty disables) with `LEAN_NUM_THREADS` defaulting to 2.  When a user
      # systemd bus is unavailable (e.g. Darwin / CI), `lean` falls back to `-M`.
      mkLeanCapped = pkgs: let
        lean4 = pkgs.leanPackages.lean4;
      in pkgs.symlinkJoin {
        name = "${lean4.name}-capped";
        paths = [ lean4 ];
        postBuild = ''
          rm "$out/bin/lean" "$out/bin/lake"
          # Keep the real `lake` binary inside `$out/bin/` so `/proc/self/exe`'s
          # parent directory stays `$out/bin` and `lake` resolves `$out` as its
          # sysroot (`$out/bin/lean`, `$out/lib/lean`).
          install -m 755 "${lean4}/bin/lake" "$out/bin/.lake-unwrapped"

          cat > "$out/bin/lake" <<'EOF'
          #!${pkgs.runtimeShell}
          set -eu
          export LEAN_NUM_THREADS="''${LEAN_NUM_THREADS:-2}"
          mem="''${LEAN_MAX_MEMORY-1024}"
          self_dir="$(dirname "$0")"
          if [ -z "''${IRQ_LEAN_SCOPED-}" ] && [ -n "$mem" ] && [ "$mem" != "0" ] \
             && command -v systemd-run >/dev/null 2>&1 \
             && [ -n "''${XDG_RUNTIME_DIR-}" ] && [ -S "''${XDG_RUNTIME_DIR}/bus" ]; then
            export IRQ_LEAN_SCOPED=1
            exec systemd-run --user --quiet --scope \
              -p "MemoryMax=''${mem}M" -p MemorySwapMax=0 \
              -- "$self_dir/.lake-unwrapped" "$@"
          fi
          exec "$self_dir/.lake-unwrapped" "$@"
          EOF
          chmod +x "$out/bin/lake"

          cat > "$out/bin/lean" <<'EOF'
          #!${pkgs.runtimeShell}
          set -eu
          export LEAN_NUM_THREADS="''${LEAN_NUM_THREADS:-2}"
          mem="''${LEAN_MAX_MEMORY-1024}"
          if [ -z "''${IRQ_LEAN_SCOPED-}" ] && [ -n "$mem" ] && [ "$mem" != "0" ]; then
            if command -v systemd-run >/dev/null 2>&1 \
               && [ -n "''${XDG_RUNTIME_DIR-}" ] && [ -S "''${XDG_RUNTIME_DIR}/bus" ]; then
              export IRQ_LEAN_SCOPED=1
              exec systemd-run --user --quiet --scope \
                -p "MemoryMax=''${mem}M" -p MemorySwapMax=0 \
                -- "${lean4}/bin/lean" "$@"
            fi
            has_mem=0
            for arg in "$@"; do
              case "$arg" in
                --|--run) break ;;
                -M|--memory|--memory=*|-M[0-9]*) has_mem=1; break ;;
              esac
            done
            if [ "$has_mem" = 0 ]; then
              exec "${lean4}/bin/lean" -M "$mem" "$@"
            fi
          fi
          exec "${lean4}/bin/lean" "$@"
          EOF
          chmod +x "$out/bin/lean"
        '';
        meta = lean4.meta // {
          description = "${lean4.meta.description or "Lean 4"} (systemd-run cgroup memory-capped wrapper)";
        };
      };

    in {
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          # Lean 4 comes straight from nixpkgs (wrapped with a 1024 MiB default
          # memory cap): no elan, no network, nothing written to $HOME.
          packages = [
            (mkLeanCapped pkgs)
            # inkwell is built with features ["llvm21-1"], so llvm-sys 211 needs
            # LLVM 21.1 (llvm-config lives in the .dev output) plus libffi/libxml2.
            pkgs.llvmPackages_21.llvm.dev
            pkgs.libffi
            pkgs.libxml2
          ];
          shellHook = ''
            export LEAN_NUM_THREADS="''${LEAN_NUM_THREADS:-2}"
            export LLVM_SYS_211_PREFIX="${pkgs.llvmPackages_21.llvm.dev}"
            export LIBRARY_PATH="${pkgs.lib.makeLibraryPath [ pkgs.libffi pkgs.libxml2 ]}''${LIBRARY_PATH:+:$LIBRARY_PATH}"
          '';
        };
      });

      checks = forAllSystems (pkgs: {
        lean = pkgs.runCommand "irinquia-lean" {
          src = self;
          nativeBuildInputs = [ pkgs.leanPackages.lean4 pkgs.gitMinimal ];
        } ''
          cp -r "$src" source
          chmod -R u+w source
          cd source/prf

          if [ ! -f "${leanLibrary}.lean" ]; then
            echo "irinquia-lean: missing Lean entry point: prf/${leanLibrary}.lean" >&2
            exit 1
          fi

          # Everything comes from nixpkgs: no toolchain or reservoir fetching.
          export HOME="$TMPDIR/home"
          mkdir -p "$HOME"
          export LAKE_NO_CACHE=1
          export RESERVOIR_API_URL=""
          export LEAN_NUM_THREADS="$NIX_BUILD_CORES"
          export LEAN_CC="${pkgs.stdenv.cc}/bin/cc"
          lake build --no-ansi

          # Stand-in for Agda's --safe: no admitted goals anywhere in the tree.
          if grep -rn --include='*.lean' --exclude-dir=.lake \
              -E '\b(sorry|admit)\b' .; then
            echo "irinquia-lean: sorry/admit found" >&2
            exit 1
          fi
          touch $out
        '';
        docs = pkgs.runCommand "irinquia-docs" {
          src = self;
          nativeBuildInputs = [ pkgs.pandoc pkgs.typst pkgs.python3 ];
        } ''
          cp -r "$src" source
          chmod -R u+w source
          cd source
          # formal.typ is hand-written Typst: an odd number of `$` means an
          # unclosed math span, which swallows the rest of the document.  Fail
          # with a line-free but unambiguous message rather than a parse error
          # thousands of lines in.
          python3 - docs/formal.typ <<'PY'
          import sys
          src = open(sys.argv[1]).read()
          n = src.count("$")
          if n % 2:
              print(f"{sys.argv[1]}: odd number of $ ({n})")
              sys.exit(1)
          PY
          # lang.md is the hand-written introduction only.  Its math (if any)
          # is already Typst syntax, so the filter passes $...$ through instead
          # of running texmath over it.
          pandoc docs/lang.md -f markdown -t typst --lua-filter docs/typst-math.lua \
            -o lang.typ
          typst compile --font-path ${pkgs.dejavu_fonts}/share/fonts \
            lang.typ lang.pdf
          typst compile --font-path ${pkgs.dejavu_fonts}/share/fonts \
            docs/formal.typ formal.pdf
          touch $out
        '';
      });

      packages = forAllSystems (pkgs: {
        irq = mkIrq pkgs;
        stage2 = mkStage2 pkgs;
        # The default is the self-hosted compiler, not the Stage-0 Rust
        # driver: consumers get `std/` and the prebuilt runtime objects
        # bundled, so nothing about a Stage-0 build leaks into their tree.
        # `packages.irq` stays available for bootstrapping.
        default = self.packages.${pkgs.stdenv.hostPlatform.system}.stage2;
      });

      # Helpers for sibling repositories in the workspace:
      #
      #   inputs.irinquia.url = "path:../irinquia-boot";
      #   packages.default = irinquia.lib.${system}.mkIrqApp {
      #     name = "my-tool";
      #     src = ./.;
      #   };
      #
      # `mkIrqApp` builds with the packaged self-hosted compiler (which
      # carries `std/` and the runtime objects), in one of two modes:
      #
      # * *manifest* — when `manifest` is given, or `<src>/build.irq` exists,
      #   that `(project ...)` manifest is compiled with `irq --build`, then
      #   run with `IRQ` / `IRQ_STD_DIR` / `IRQ_RUNTIME_DIR` pointing at the
      #   packaged compiler; `output` (default `target/bin/<name>`) is
      #   installed as `$out/bin/<name>`;
      # * *single file* — otherwise `main` (default `main.irq`) is compiled
      #   with `irq <main> --build -o app` and installed.  `--build` is not
      #   optional: without it the self-hosted driver runs the *parse* mode,
      #   prints the arena and never writes `app` at all (stage 0 accepts
      #   `--build` as a no-op, so one command line fits both drivers).
      lib = forAllSystems (pkgs: let
        system = pkgs.stdenv.hostPlatform.system;
        inherit (self.packages.${system}) irq stage2;
      in {
        inherit irq stage2;

        mkIrqApp = {
          name,
          src,
          main ? "main.irq",
          # An explicit manifest path; `null` looks for `<src>/build.irq`.
          manifest ? null,
          # Where the built binary lives; `null` is `target/bin/<name>`.
          output ? null,
          extraFlags ? [ ],
          ...
        }:
          let
            manifestFile =
              if manifest != null
              then manifest
              else if builtins.pathExists "${src}/build.irq"
              then "build.irq"
              else null;
            artifact =
              if output != null
              then output
              else "target/bin/${name}";
          in pkgs.stdenv.mkDerivation {
            inherit name src;
            # `stage2` is the compiler; `llvm.dev` puts `llvm-config` on
            # `PATH` for the `$(llvm-config ...)` a manifest may carry in
            # `#:cflags` / `#:link-flags` (the same prefix `llvm-sys` builds
            # against).
            nativeBuildInputs = [ stage2 pkgs.llvmPackages_21.llvm.dev ];
            buildPhase = ''
              runHook preBuild
              # The packaged compiler, wired the way `packages.stage2`'s
              # `irq` wrapper wires it: `std:` imports resolve through
              # `IRQ_STD_DIR`, `--build` finds `irq_runtime.o` through
              # `IRQ_RUNTIME_DIR`, and the manifest's own driver runs `$IRQ`.
              export IRQ="${stage2}/bin/irq"
              export IRQ_STD_DIR="${stage2}/share/irq/std"
              export IRQ_RUNTIME_DIR="${stage2}/share/irq"
              ${if manifestFile != null then ''
                irq ${pkgs.lib.escapeShellArg manifestFile} --build -o manifest-builder ${pkgs.lib.escapeShellArgs extraFlags}
                ./manifest-builder
              '' else ''
                irq ${pkgs.lib.escapeShellArg main} --build -o app ${pkgs.lib.escapeShellArgs extraFlags}
              ''}
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p $out/bin
              cp ${if manifestFile != null then pkgs.lib.escapeShellArg artifact else "app"} $out/bin/${name}
              runHook postInstall
            '';
            meta = {
              description = "irinquia application ${name}";
              mainProgram = name;
            };
          };
      });
    };
}
