#!/bin/bash
# Re-run the Lean layer of this package (Lean 4.36.0, Mathlib v4.36.0). Logs go to ../logs/.
# Dependencies: lean/m4-qcd-gap-su4/.lake/packages may be a symlink to an existing built
# Mathlib v4.36.0 package directory (default: the source project's), see README.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
PKG="$HERE/m4-qcd-gap-su4"
LOGS="$HERE/../logs"
SRC="${SRC:-/srv/work/pc-main/ym-m4-m5/m4-qcd-gap-su4}"
mkdir -p "$LOGS"
cd "$PKG"
if [ ! -e .lake/packages ]; then mkdir -p .lake && ln -s "$SRC/.lake/packages" .lake/packages; fi
# 1. fresh build of the project libraries (project build directory removed first)
rm -rf .lake/build
lake env lean --version | tee "$LOGS/lean_version.log"
( time lake build ) > "$LOGS/lake_build.log" 2>&1
echo "lake build EXIT=0" >> "$LOGS/lake_build.log"
if grep -E '^(warning|⚠)' "$LOGS/lake_build.log"; then echo "build produced warnings"; exit 1; fi
# 2. regenerate Audit.lean with the shipped audit.py and compare with the shipped copy
cp Audit.lean "$LOGS/Audit.shipped.lean"
python3 audit.py > "$LOGS/audit_py.out"
cmp Audit.lean "$LOGS/Audit.shipped.lean"
echo "regenerated Audit.lean identical to shipped Audit.lean" >> "$LOGS/audit_py.out"
# 3. axiom audit
lake env lean Audit.lean > "$LOGS/axioms.log"
echo "lake env lean Audit.lean EXIT=0" > "$LOGS/axioms_summary.log"
NP=$(grep -c '^#print axioms' Audit.lean); NL=$(wc -l < "$LOGS/axioms.log")
echo "print commands: $NP, output lines: $NL" >> "$LOGS/axioms_summary.log"
test "$NP" -eq "$NL"
BAD=$(grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$LOGS/axioms.log" \
      | grep -vF "does not depend on any axioms" || true)
if [ -n "$BAD" ]; then echo "non-standard axiom lines:"; echo "$BAD"; exit 1; fi
echo "standard three-axiom lines: $(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$LOGS/axioms.log")" >> "$LOGS/axioms_summary.log"
echo "axiom-free lines: $(grep -cF 'does not depend on any axioms' "$LOGS/axioms.log")" >> "$LOGS/axioms_summary.log"
cmp "$LOGS/axioms.log" axioms.orig.log && echo "axioms.log byte-identical to source axioms_final.log" >> "$LOGS/axioms_summary.log"
# 4. forbidden tokens (comments and doc strings stripped)
python3 - "$PKG" > "$LOGS/forbidden_tokens.log" <<'PY'
import re, sys, pathlib
bad = []
files = sorted(p for p in pathlib.Path(sys.argv[1]).rglob('*.lean') if '.lake' not in p.parts)
for p in files:
    src = re.sub(r'/-.*?-/', ' ', p.read_text(), flags=re.S)
    src = re.sub(r'--[^\n]*', ' ', src)
    for tok in ('sorry', 'admit', 'native_decide', 'ofReduceBool', 'trustCompiler'):
        if re.search(r'\b%s\b' % tok, src): bad.append((str(p), tok))
    if re.search(r'^\s*axiom\s', src, flags=re.M): bad.append((str(p), 'axiom'))
print(f"scanned {len(files)} .lean files (comments stripped)")
print("forbidden tokens (sorry/admit/native_decide/ofReduceBool/trustCompiler/axiom decl):", bad if bad else "none")
sys.exit(1 if bad else 0)
PY
# 5. byte-exact comparison with the source project
python3 - "$PKG" "$SRC" > "$LOGS/source_sha256_match.log" <<'PY'
import hashlib, sys, pathlib
pkg, src = map(pathlib.Path, sys.argv[1:3])
names = ['Sun.lean','Audit.lean','audit.py','lakefile.toml','lake-manifest.json','lean-toolchain']
names += sorted(str(p.relative_to(pkg)) for d in ('Sun','ThreeCube') for p in (pkg/d).glob('*.lean'))
ok = True
for n in names:
    a = hashlib.sha256((pkg/n).read_bytes()).hexdigest(); b = hashlib.sha256((src/n).read_bytes()).hexdigest()
    ok &= a == b
    print(("MATCH" if a == b else "DIFF "), a, n)
srcset = sorted(str(p.relative_to(src)) for d in ('Sun','ThreeCube') for p in (src/d).glob('*.lean'))
pkgset = sorted(str(p.relative_to(pkg)) for d in ('Sun','ThreeCube') for p in (pkg/d).glob('*.lean'))
ok &= srcset == pkgset
print("file sets identical:", srcset == pkgset, "| files compared:", len(names))
sys.exit(0 if ok else 1)
PY
echo "ALL LEAN CHECKS PASSED"
