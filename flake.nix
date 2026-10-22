{
  description = "irinquia formalization";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f:
        nixpkgs.lib.genAttrs systems
        (system: f (import nixpkgs { inherit system; }));
    in {
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [
            pkgs.agda
            pkgs.agdaPackages.standard-library
            # inkwell is built with features ["llvm21-1"], so llvm-sys 211 needs
            # LLVM 21.1 (llvm-config lives in the .dev output).
            pkgs.llvmPackages_21.llvm.dev
          ];
          shellHook = ''
            export AGDA_DIR="$(mktemp -d)"
            printf '%s\n' "${pkgs.agdaPackages.standard-library}/standard-library.agda-lib" > "$AGDA_DIR/libraries"
            printf '%s\n' "standard-library" > "$AGDA_DIR/defaults"
            export LLVM_SYS_211_PREFIX="${pkgs.llvmPackages_21.llvm.dev}"
          '';
        };
      });

      checks = forAllSystems (pkgs: {
        agda = pkgs.runCommand "irinquia-agda" {
          src = self;
          nativeBuildInputs = [
            pkgs.agda
            pkgs.agdaPackages.standard-library
          ];
        } ''
          export LC_ALL=C.UTF-8
          export AGDA_DIR="$TMPDIR/agda"
          mkdir -p "$AGDA_DIR"
          printf '%s\n' "${pkgs.agdaPackages.standard-library}/standard-library.agda-lib" > "$AGDA_DIR/libraries"
          printf '%s\n' "standard-library" > "$AGDA_DIR/defaults"
          cp -r "$src" source
          chmod -R u+w source
          cd source
          agda --safe -i agda agda/Syntax.agda
          agda --safe -i agda agda/Check.agda
          agda --safe -i agda agda/Machine.agda
          agda --safe -i agda agda/Test.agda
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
        default = self.checks.${pkgs.stdenv.hostPlatform.system}.agda;
      });
    };
}
