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

          # Stage 0 (`irq`) -> stage 1 -> stage 2.
          irq selfhost/main.irq -o build/stage1
          IRQ_RUNTIME_O="$PWD/build/irq_runtime.o" \
          IRQ_LD_EXTRA="$PWD/build/irq_llvm.o $LLVM_LINK" \
            build/stage1 selfhost/main.irq --build -o build/stage2

          # Smoke test: stage 2 has to compile and run a real program, and
          # resolve `std:` imports through the packaged `std/`.
          IRQ_STD_DIR="$PWD/std" IRQ_RUNTIME_O="$PWD/build/irq_runtime.o" \
            build/stage2 tests/programs/hello.irq --build -o build/hello
          build/hello | grep -q 'hello'
          runHook postBuild
        '';

        installPhase = ''
          runHook preInstall
          mkdir -p $out/bin $out/share/irq/std
          cp build/stage2 $out/bin/irq-stage2
          cp build/irq_runtime.o build/irq_llvm.o $out/share/irq/
          cp std/*.irq $out/share/irq/std/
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
    in {
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          # Lean 4 comes straight from nixpkgs: no elan, no network, nothing
          # written to $HOME and no .lake directory (there is no lakefile).
          packages = [
            pkgs.leanPackages.lean4
            # inkwell is built with features ["llvm21-1"], so llvm-sys 211 needs
            # LLVM 21.1 (llvm-config lives in the .dev output) plus libffi/libxml2.
            pkgs.llvmPackages_21.llvm.dev
            pkgs.libffi
            pkgs.libxml2
          ];
          shellHook = ''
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
        default = self.packages.${pkgs.stdenv.hostPlatform.system}.irq;
      });

      # Helpers for sibling repositories in the workspace:
      #
      #   inputs.irinquia.url = "path:../irinquia-boot";
      #   packages.default = irinquia.lib.${system}.mkIrqApp {
      #     name = "my-tool";
      #     src = ./.;
      #   };
      #
      # `mkIrqApp` compiles `<src>/main.irq` with the packaged self-hosted
      # compiler (which carries `std/` and the runtime objects), and installs
      # the resulting binary plus the sources it needs.
      lib = forAllSystems (pkgs: {
        inherit (self.packages.${pkgs.stdenv.hostPlatform.system}) irq stage2;

        mkIrqApp = {
          name,
          src,
          main ? "main.irq",
          extraFlags ? [ ],
          ...
        }:
          pkgs.stdenv.mkDerivation {
            inherit name src;
            nativeBuildInputs = [
              self.packages.${pkgs.stdenv.hostPlatform.system}.stage2
            ];
            buildPhase = ''
              runHook preBuild
              irq ${pkgs.lib.escapeShellArg main} -o app ${pkgs.lib.escapeShellArgs extraFlags}
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p $out/bin
              cp app $out/bin/${name}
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
