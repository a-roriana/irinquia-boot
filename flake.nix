{
  description = "irinquia formalization";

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
          # lang.org is the hand-written introduction only.  Its math (if any)
          # is already Typst syntax, so the filter passes $...$ through instead
          # of running texmath over it.
          pandoc docs/lang.org -f org -t typst --lua-filter docs/typst-math.lua \
            -o lang.typ
          typst compile --font-path ${pkgs.dejavu_fonts}/share/fonts \
            lang.typ lang.pdf
          typst compile --font-path ${pkgs.dejavu_fonts}/share/fonts \
            docs/formal.typ formal.pdf
          touch $out
        '';
      });

      packages = forAllSystems (pkgs: {
        default = self.checks.${pkgs.stdenv.hostPlatform.system}.lean;
      });
    };
}
