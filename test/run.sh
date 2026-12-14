#!/usr/bin/env bash
# End-to-end test of the extractor on a two-version fixture.
#
# Builds test/fixture (version A), extracts it twice (the dataset must be identical both times),
# overlays test/fixture-b (version B), extracts again, and runs test/check.py on the two datasets:
# it checks the nodes, kinds, edges, facets, and how each hash of the declaration key moves
# between A and B. Last, extracts B again as if `Fixture.Uses` did not build: that module and the
# root, which imports it, must be listed as unavailable, and nothing else may change. Along the way,
# extracting in parts must give the same dataset whether the parts run in one extraction or one by
# one (--only-part) and are merged (--merge-parts).
#
# Usage: test/run.sh [KEEP_DIR]   (after `lake build` of the extractor)
#   With KEEP_DIR, the datasets are copied to KEEP_DIR/fixture-a, KEEP_DIR/fixture-b,
#   KEEP_DIR/fixture-b-partial, KEEP_DIR/fixture-b-closure, KEEP_DIR/fixture-bridges,
#   KEEP_DIR/fixture-restored, KEEP_DIR/fixture-a2 and KEEP_DIR/fixture-restored-structure.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
bin="$root/.lake/build/bin/trust-extract"
[ -x "$bin" ] || { echo "build the extractor first: lake build" >&2; exit 1; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cp -r "$here/fixture" "$work/a"
# The fixture is built with the extractor's toolchain and its revision of the annotations package,
# whatever its own files say: the extractor can only read what its own Lean wrote.
cp "$root/lean-toolchain" "$work/a/lean-toolchain"
rev=$(python3 -c "import json, sys; print(next(p['rev'] for p in json.load(open(sys.argv[1]))['packages'] if p['name'] == 'TrustAnnotations'))" "$root/lake-manifest.json")
sed -i "s/^rev = .*/rev = \"$rev\"/" "$work/a/lakefile.toml"
(cd "$work/a" && lake build -q >/dev/null)
(cd "$work/a" && lake env "$bin" extract --root Fixture --out "$work/out-a" --commit A --repo test/fixture) \
  2> >(tee "$work/a.err" >&2)
(cd "$work/a" && lake env "$bin" extract --root Fixture --out "$work/out-a2" --commit A --repo test/fixture)
if ! diff -r "$work/out-a" "$work/out-a2" >/dev/null; then
  echo "FAIL: two extractions of the same commit differ" >&2
  diff -r "$work/out-a" "$work/out-a2" | head -20 >&2
  exit 1
fi
echo "ok: extraction is deterministic"
(cd "$work/a" && lake env "$bin" extract --root Fixture --out "$work/out-a3" --commit A --repo test/fixture --parts 3 --jobs 2)
# meta.json records the number of parts run (--parts 3 on four modules runs two); nothing else may
# differ.
cp -r "$work/out-a" "$work/cmp-1"
cp -r "$work/out-a3" "$work/cmp-3"
python3 - "$work/cmp-1/meta.json" "$work/cmp-3/meta.json" <<'EOF'
import json, sys
one, several = (json.load(open(p)) for p in sys.argv[1:])
assert one["producer"].pop("parts") == 1 and several["producer"].pop("parts") > 1, "producer.parts"
for p, m in zip(sys.argv[1:], (one, several)):
    json.dump(m, open(p, "w"), indent=1)
EOF
if ! diff -r "$work/cmp-1" "$work/cmp-3" >/dev/null; then
  echo "FAIL: extracting in 3 parts gives a different dataset" >&2
  diff -r "$work/cmp-1" "$work/cmp-3" | head -20 >&2
  exit 1
fi
echo "ok: extracting in parts, in parallel, gives the same dataset"

# One part per machine: each of those parts run alone (--only-part), into a directory of its own as a
# workflow's artifacts would be, then merged (--merge-parts) in a copy of the sources, without the
# build and not under `lake env`. The dataset must be out-a3's, byte for byte, meta.json included.
only_a3() { (cd "$work/a" && lake env "$bin" extract --root Fixture --out "$work/out-a3-split" --commit A --repo test/fixture "$@"); }
mkdir "$work/a-sources"
(cd "$work/a" && cp -r Fixture Fixture.lean lakefile.toml lake-manifest.json lean-toolchain "$work/a-sources/")
merge_a3() { (cd "$work/a-sources" && "$bin" extract --root Fixture --commit A --repo test/fixture "$@"); }
for i in 0 1; do
  only_a3 --parts 3 --only-part $i --parts-out "$work/parts-a3/$i" 2>/dev/null
done
if [ -e "$work/out-a3-split" ] || [ -e "$work/out-a3-split.parts" ]; then
  echo "FAIL: --only-part leaves more than its parts behind" >&2; exit 1
fi
merge_a3 --out "$work/out-a3-split" --parts 3 --merge-parts "$work/parts-a3" 2>/dev/null
if ! diff -r "$work/out-a3" "$work/out-a3-split" >/dev/null; then
  echo "FAIL: the parts run one by one and merged give another dataset" >&2
  diff -r "$work/out-a3" "$work/out-a3-split" | head -20 >&2
  exit 1
fi
# What would not give that dataset fails, with a message, and writes nothing: a part past the last, a
# part missing, parts cut by another --parts, or extracted with other options.
fails() {  # fails PATTERN COMMAND...: COMMAND exits non-zero and its error says PATTERN
  local pattern=$1; shift
  if "$@" >/dev/null 2>"$work/fails.err"; then echo "FAIL: this succeeded: $*" >&2; exit 1; fi
  grep -qF -- "$pattern" "$work/fails.err" || {
    echo "FAIL: the error of $* does not say \"$pattern\":" >&2; cat "$work/fails.err" >&2; exit 1; }
}
fails "make 2 parts, numbered from 0" only_a3 --parts 3 --only-part 2 --parts-out "$work/parts-a3-past"
cp -r "$work/parts-a3" "$work/parts-a3-missing"
rm "$work/parts-a3-missing/1/part-1.json"
fails "no part file holds the modules of part(s) 1 of 2" \
  merge_a3 --out "$work/out-a3-bad" --parts 3 --merge-parts "$work/parts-a3-missing"
fails "does not hold the modules of part 0" merge_a3 --out "$work/out-a3-bad" --parts 4 --merge-parts "$work/parts-a3"
fails "merge with the release and the options that extracted the parts" \
  merge_a3 --out "$work/out-a3-bad" --parts 3 --no-term --merge-parts "$work/parts-a3"
if [ -e "$work/out-a3-bad" ] || [ -e "$work/parts-a3-past/part-2.json" ]; then
  echo "FAIL: a failed --only-part or --merge-parts wrote something" >&2; exit 1
fi
# A part halved because it could not import its modules: the halves of part 0 of --parts 3 are parts
# 0 and 1 of --parts 4. Under the labels 0a and 0b, with part 1, they merge into 3 parts; under
# another label they do not.
for i in 0 1; do
  only_a3 --parts 4 --only-part $i --parts-out "$work/parts-a4" 2>/dev/null
done
mkdir "$work/parts-a3-halved"
cp "$work/parts-a4/part-0.json" "$work/parts-a3-halved/part-0a.json"
cp "$work/parts-a4/part-1.json" "$work/parts-a3-halved/part-0b.json"
cp "$work/parts-a3/1/part-1.json" "$work/parts-a3-halved/"
merge_a3 --out "$work/out-a3-halved" --parts 3 --merge-parts "$work/parts-a3-halved" 2>/dev/null
python3 -c 'import json, sys; assert json.load(open(sys.argv[1]))["producer"]["parts"] == 3' "$work/out-a3-halved/meta.json"
mv "$work/parts-a3-halved/part-0b.json" "$work/parts-a3-halved/part-1b.json"
fails "does not hold the modules of part 1b" \
  merge_a3 --out "$work/out-a3-bad" --parts 3 --merge-parts "$work/parts-a3-halved"
echo "ok: the parts run one by one and merged give the same dataset, and a part missing is caught"

# A dependency linked in from elsewhere is still that dependency: with TrustAnnotations moved out of
# the packages directory and linked back, nothing changes, its package label included.
mv "$work/a/.lake/packages/TrustAnnotations" "$work/TrustAnnotations-elsewhere"
ln -s "$work/TrustAnnotations-elsewhere" "$work/a/.lake/packages/TrustAnnotations"
(cd "$work/a" && lake env "$bin" extract --root Fixture --out "$work/out-a-link" --commit A --repo test/fixture >/dev/null)
unlink "$work/a/.lake/packages/TrustAnnotations"
mv "$work/TrustAnnotations-elsewhere" "$work/a/.lake/packages/TrustAnnotations"
if ! diff -r "$work/out-a" "$work/out-a-link" >/dev/null; then
  echo "FAIL: a dependency linked in from elsewhere changes the dataset" >&2
  diff -r "$work/out-a" "$work/out-a-link" | head -20 >&2
  exit 1
fi
python3 - "$work/out-a/meta.json" <<'EOF'
import json, sys
m = json.load(open(sys.argv[1]))
names = {p["name"] for p in m["packages"]}
assert m["library"]["package"] == "Fixture", m["library"]["package"]
assert {"Fixture", "TrustAnnotations", "lean4"} <= names, names
EOF
echo "ok: a dependency linked in from elsewhere keeps its package"

cp -r "$work/a" "$work/b"
cp -r "$here/fixture-b/." "$work/b/"
(cd "$work/b" && lake build -q >/dev/null)
(cd "$work/b" && lake env "$bin" extract --root Fixture --out "$work/out-b" --commit B --repo test/fixture) \
  2> >(tee "$work/b.err" >&2)
# A panic is a failure even when the dataset comes out right: 0.13.3 asked every node for its structure's
# parents, and Lean panicked on each that was not a structure, hundreds of thousands of times on Mathlib.
sleep 1  # the tee processes finish writing
if grep -h "PANIC" "$work/a.err" "$work/b.err" >&2; then
  echo "FAIL: the extractor panicked" >&2
  exit 1
fi

python3 "$here/check.py" "$work/out-a" "$work/out-b"

# Check 2: the kernel checks every closure, along both notions, and catches a dropped edge.
(cd "$work/b" && lake env "$bin" check --root Fixture --dataset "$work/out-b" --no-write --strict >/dev/null 2>&1) || {
  echo "FAIL: the kernel check fails on version B" >&2
  (cd "$work/b" && lake env "$bin" check --root Fixture --dataset "$work/out-b" --no-write) >&2; exit 1; }
(cd "$work/b" && lake env "$bin" check --root Fixture --dataset "$work/out-b" --notion term --no-write --strict >/dev/null 2>&1) || {
  echo "FAIL: the kernel check along term fails on version B" >&2; exit 1; }
if (cd "$work/b" && lake env "$bin" check --root Fixture --dataset "$work/out-b" --strict \
      --drop-edge Fixture.double_zero Fixture.double >/dev/null 2>&1); then
  echo "FAIL: the kernel check did not catch a dropped edge" >&2; exit 1
fi
if (cd "$work/b" && lake env "$bin" check --root Fixture --dataset "$work/out-b" --notion term --strict \
      --drop-edge Fixture.one "Fixture.one_pos'" >/dev/null 2>&1); then
  echo "FAIL: the kernel check along term did not catch a dropped proof edge" >&2; exit 1
fi
echo "ok: the kernel checks every closure, and catches a dropped edge"

# Well-definedness: the fixture declares no domain, so the claim and the specification theorem are
# analyzed with no obligation; the facet and its entry in meta.json are written all the same.
cp -r "$work/out-b" "$work/out-b-wd"
(cd "$work/b" && lake env "$bin" welldefined --dataset "$work/out-b-wd" --decl Fixture.double_zero \
  --decl Nat.add_comm >/dev/null)
python3 - "$work/out-b-wd" <<'EOF'
import json, sys
from pathlib import Path
d = Path(sys.argv[1])
rows = [json.loads(l) for l in (d / "facets/welldefined.jsonl").read_text().splitlines()]
names = [r["decl"] for r in rows]
assert "Fixture.double_zero" in names, names
# S2's order: rows about nodes in node order, then the others (Nat.add_comm, not a node) by name
ids = {json.loads(l)["name"]: json.loads(l)["id"] for l in (d / "decls.jsonl").read_text().splitlines()}
nodes = [n for n in names if n in ids]
assert names == nodes + sorted(n for n in names if n not in ids), names
assert nodes == sorted(nodes, key=ids.get) and "Nat.add_comm" in names, names
assert all(r.get("obligations") == [] for r in rows), rows
[entry] = [f for f in json.loads((d / "meta.json").read_text())["facets"] if f["name"] == "welldefined"]
assert entry["schema"] == "welldefined/1" and entry["count"] == len(rows) and "omega" in entry["dischargers"], entry
EOF
echo "ok: the well-definedness facet"

# The attributes facet, from the sources: `@[specifies …, specifies …]` and `@[claim "…"]` as written.
cp -r "$work/out-b" "$work/out-b-attributes"
python3 "$root/scripts/attributes.py" --dataset "$work/out-b-attributes" --source "$work/b" > /dev/null
python3 - "$work/out-b-attributes" <<'EOF4'
import json, sys
from pathlib import Path
d = Path(sys.argv[1])
rows = {json.loads(l)["decl"]: json.loads(l)["attributes"] for l in (d / "facets" / "attributes.jsonl").read_text().splitlines()}
assert rows["Fixture.double_triple"] == [{"name": "specifies", "args": 'double "relates it to `triple`"'},
                                         {"name": "specifies", "args": "triple"}], rows["Fixture.double_triple"]
assert rows["Fixture.triple_pos"] == [{"name": "claim", "args": '"Fixture, Theorem 1"'}], rows["Fixture.triple_pos"]
assert any(f["name"] == "attributes" and f["schema"] == "attributes/1" for f in json.loads((d / "meta.json").read_text())["facets"])
EOF4
echo "ok: the attributes facet reads the fixture's attributes"

(cd "$work/b" && lake env "$bin" extract --root Fixture --out "$work/out-b-partial" --commit B --repo test/fixture --skip-module Fixture.Uses)
python3 "$here/check_partial.py" "$work/out-b" "$work/out-b-partial"

# Past the project: the closure along `term`, in one part and in three.
(cd "$work/b" && lake env "$bin" extract --root Fixture --out "$work/out-b-closure" --commit B --repo test/fixture --upstream-closure term)
(cd "$work/b" && lake env "$bin" extract --root Fixture --out "$work/out-b-closure3" --commit B --repo test/fixture --upstream-closure term --parts 3 --jobs 2)
# The same, run part by part into one directory and merged, is the same dataset, byte for byte.
for i in 0 1; do
  (cd "$work/b" && lake env "$bin" extract --root Fixture --out "$work/out-b-closure3-split" --commit B --repo test/fixture --upstream-closure term --parts 3 \
    --only-part $i --parts-out "$work/parts-b-closure3" 2>/dev/null)
done
(cd "$work/b" && "$bin" extract --root Fixture --out "$work/out-b-closure3-split" --commit B --repo test/fixture --upstream-closure term --parts 3 \
  --merge-parts "$work/parts-b-closure3" 2>/dev/null)
if ! diff -r "$work/out-b-closure3" "$work/out-b-closure3-split" >/dev/null; then
  echo "FAIL: the closure run part by part and merged differs" >&2
  diff -r "$work/out-b-closure3" "$work/out-b-closure3-split" | head -20 >&2
  exit 1
fi
python3 "$here/check_closure.py" "$work/out-b" "$work/out-b-closure"
python3 - "$work/out-b-closure/meta.json" "$work/out-b-closure3/meta.json" <<'EOF2'
import json, sys
for p in sys.argv[1:]:
    m = json.load(open(p)); m["producer"].pop("parts"); json.dump(m, open(p, "w"), indent=1)
EOF2
if ! diff -r "$work/out-b-closure" "$work/out-b-closure3" >/dev/null; then
  echo "FAIL: the closure extracted in 3 parts differs" >&2
  diff -r "$work/out-b-closure" "$work/out-b-closure3" | head -20 >&2
  exit 1
fi
echo "ok: the closure does not depend on the parts, nor on running them one by one"

# Several roots: the fixture and its dependency TrustAnnotations as one project. TrustAnnotations'
# declarations are then project nodes of their own package, its sources found without --src-dir,
# and the fixture's declarations keep their hashes.
(cd "$work/b" && lake env "$bin" extract --root Fixture --root TrustAnnotations --out "$work/out-b-roots" --commit B --repo test/fixture >/dev/null)
python3 - "$work/out-b" "$work/out-b-roots" <<'EOF5'
import json, sys
from pathlib import Path
one, two = (Path(p) for p in sys.argv[1:])
def decls(d): return {r["name"]: r for r in map(json.loads, (d / "decls.jsonl").read_text().splitlines())}
a, b = decls(one), decls(two)
ta = [r for r in b.values() if r["package"] == "TrustAnnotations"]
assert ta and all(r["scope"] == "project" for r in ta), ta[:3]
for n, r in a.items():
    if r["scope"] == "project":
        assert b[n]["scope"] == "project" and b[n]["hashes"] == r["hashes"], (n, r["hashes"], b[n]["hashes"])
m = json.loads((two / "meta.json").read_text())
pk = {p["name"]: p for p in m["packages"]}
assert pk["Fixture"].get("project") and pk["Fixture"]["roots"] == ["Fixture"], pk["Fixture"]
assert pk["TrustAnnotations"].get("project") and pk["TrustAnnotations"]["roots"] == ["TrustAnnotations"], pk["TrustAnnotations"]
assert pk["TrustAnnotations"]["url"].endswith("annotations") and pk["TrustAnnotations"]["rev"], pk["TrustAnnotations"]
assert not pk["lean4"].get("project") and m["library"]["root"] == "Fixture", m["library"]
# Every source row of the single root is still there, and a dependency's paths are its repository's.
def src(d): return {r["decl"]: r["path"] for r in map(json.loads, (d / "facets/source.jsonl").read_text().splitlines())}
s1, s2 = src(one), src(two)
assert all(s2.get(n) == p for n, p in s1.items()), [(n, p, s2.get(n)) for n, p in s1.items() if s2.get(n) != p][:3]
ta_paths = [s2[r["name"]] for r in ta if r["name"] in s2]
assert ta_paths and all(p.startswith("TrustAnnotations/") for p in ta_paths), ta_paths[:3]
EOF5
(cd "$work/b" && lake env "$bin" check --root Fixture --root TrustAnnotations --dataset "$work/out-b-roots" --no-write --strict >/dev/null 2>&1) || {
  echo "FAIL: the kernel check fails with two roots" >&2; exit 1; }
echo "ok: several roots, one of them a dependency's"

# Bridges: A's `double` (n + n) rebuilt in B, where it is 2 * n, with a goal and its bridge. The
# dataset records the goal with A's hash, the bridge, and the old copy, whose hash must be A's.
echo '["Fixture.double"]' > "$work/double.json"
(cd "$work/a" && lake env "$bin" bridge-export --import Fixture --names "$work/double.json" --goals "$work/double.json" \
  --namespace Fixture.Bridges.FromA --from-library fixture --from-commit A --out "$work/bridge-cone.json" >/dev/null)
cp -r "$work/b" "$work/c"
cp "$work/bridge-cone.json" "$work/c/bridge-cone.json"
cat > "$work/c/Fixture/Bridges.lean" <<'EOF6'
import Fixture.Basic
import TrustAnnotations

bridge_import "bridge-cone.json"

@[bridge] theorem Fixture.Bridges.FromA.bridge.Fixture.double : _root_.Fixture.Bridges.FromA.goal.Fixture.double := by
  intro n; unfold _root_.Fixture.Bridges.FromA.OLD.Fixture.double _root_.Fixture.double; omega
EOF6
(cd "$work/c" && lake build -q Fixture.Bridges >/dev/null)
(cd "$work/c" && lake env "$bin" extract --root Fixture.Bridges --out "$work/out-bridges" --commit C --repo test/fixture >/dev/null)
python3 - "$work/out-a" "$work/out-bridges" <<'EOF7'
import json, sys
from pathlib import Path
a, c = (Path(p) for p in sys.argv[1:])
def decls(d): return {r["name"]: r for r in map(json.loads, (d / "decls.jsonl").read_text().splitlines())}
def facet(d, f): return {r["decl"]: r for r in map(json.loads, (d / f"facets/{f}.jsonl").read_text().splitlines())}
da, dc = decls(a), decls(c)
ns = "Fixture.Bridges.FromA."
old = da["Fixture.double"]["hashes"]["meaning"]
assert dc[ns + "OLD.Fixture.double"]["hashes"]["meaning"] == old, (dc[ns + "OLD.Fixture.double"]["hashes"], old)
assert dc["Fixture.double"]["hashes"]["meaning"] != old
[goal] = facet(c, "annotation.bridge_goal")[ns + "goal.Fixture.double"]["entries"]
goal = json.loads(goal) if isinstance(goal, str) else goal
assert goal["oldHash"] == old and goal["of"] == "Fixture.double" and goal["old"] == ns + "OLD.Fixture.double", goal
assert goal["from"] == {"library": "fixture", "commit": "A", "toolchain": goal["from"]["toolchain"]}, goal
[b] = facet(c, "annotation.bridge")[ns + "bridge.Fixture.double"]["entries"]
b = json.loads(b) if isinstance(b, str) else b
assert b == {"goal": ns + "goal.Fixture.double"}, b
ax = facet(c, "axioms")[ns + "bridge.Fixture.double"]
assert not ax["sorry"] and set(ax["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, ax
EOF7
echo "ok: a bridge from A's double to B's, its old copy with A's hash"

# bridge-export of a large cone takes time linear in its expression nodes. The cone is one of core
# Lean's own constants (the definitions and theorems under a few of its entry points: some 13,000
# constants, 500,000 expression nodes), exported at once: a few seconds when linear, far more than the
# time limit when quadratic. Every node must refer to earlier nodes only, as `bridge_import` reads
# them, and each constant to nodes that exist.
python3 - "$bin" "$work" <<'EOF13'
import json, subprocess, sys, time
from pathlib import Path
binary, work = sys.argv[1], Path(sys.argv[2])
LIMIT = 120  # seconds
def run(sub, *args, timeout=None):
    return subprocess.run(["lake", "env", binary, sub, "--import", "Lean", *args], cwd=work / "a", check=True,
                          stdout=subprocess.PIPE, text=True, timeout=timeout).stdout
entry = ["Lean.Elab.Term.elabTerm", "Lean.Elab.Command.elabCommand", "Lean.Elab.Tactic.evalTactic", "Lean.Meta.whnf",
         "Lean.Meta.simp", "Lean.Meta.Grind.main", "Lean.Elab.Tactic.Omega.omega", "Lean.Elab.Term.Do.elabDo",
         "Lean.IR.compile", "Lean.Server.FileWorker.workerMain", "Lean.Elab.Deriving.mkInstanceCmds",
         "Std.HashMap.insert", "Std.DHashMap.Const.get_insert", "Array.qsort", "List.perm_iff_count",
         "Int.emod_emod_of_dvd", "BitVec.mul_comm"]
(work / "big-entry.json").write_text(json.dumps(entry))
run("bridge-hashes", "--names", str(work / "big-entry.json"), "--out", str(work / "big-here.json"))
(work / "big-roots.json").write_text(json.dumps(sorted(json.loads((work / "big-here.json").read_text()))))  # those this Lean has
run("bridge-closure", "--names", str(work / "big-roots.json"), "--out", str(work / "big-closure.json"))
names = sorted(n for n, r in json.loads((work / "big-closure.json").read_text()).items() if r["kind"] in ("defn", "thm"))
(work / "big-names.json").write_text(json.dumps(names))
start = time.monotonic()
try:
    run("bridge-export", "--names", str(work / "big-names.json"), "--namespace", "Big", "--from-library", "lean4",
        "--from-commit", "A", "--out", str(work / "big-cone.json"), timeout=LIMIT)
except subprocess.TimeoutExpired:
    sys.exit(f"FAIL: bridge-export of {len(names)} constants did not end in {LIMIT} s: is it linear in the nodes?")
took = time.monotonic() - start
cone = json.loads((work / "big-cone.json").read_text())
levels, exprs, consts = cone["levels"], cone["exprs"], cone["consts"]
assert len(consts) == len(names) and len(exprs) >= 200_000, \
    f"{len(consts)} constants, {len(exprs)} nodes: too small a cone to tell; choose other entry points"
LEVEL_KIDS = {"succ": (1,), "max": (1, 2), "imax": (1, 2)}
EXPR_KIDS = {"app": (1, 2), "lam": (3, 4), "pi": (3, 4), "let": (2, 3, 4), "alias": (1,), "proj": (3,)}
for i, n in enumerate(levels):
    assert all(n[k] < i for k in LEVEL_KIDS.get(n[0], ())), ("level", i, n)
for i, n in enumerate(exprs):
    assert all(n[k] < i for k in EXPR_KIDS.get(n[0], ())), ("expr", i, n)
    assert all(l < len(levels) for l in ([n[1]] if n[0] == "sort" else n[2] if n[0] == "const" else [])), ("expr", i, n)
assert all(c[k] < len(exprs) for c in consts for k in ("type", "value") if k in c)
print(f"ok: bridge-export of a large cone ({len(consts)} constants, {len(exprs)} expression nodes) in {took:.1f} s")
EOF13

# Above `double`: `double_triple` and `double_zero`, stale underneath in B, and `quad` and the
# structure `DoubleBig`, added to both versions here. With `double`'s bridge in B's environment, their
# meaning hashes with `double` keeping its old hash (the bridge.restored facet) are A's.
cp -r "$work/a" "$work/a2"
cat > "$work/a2/Fixture/Quad.lean" <<'EOF8'
import Fixture.Basic

def Fixture.quad (n : Nat) : Nat := Fixture.double n + Fixture.double n

structure Fixture.DoubleBig (n : Nat) : Prop where
  big : 10 ≤ Fixture.double n
EOF8
(cd "$work/a2" && lake build -q Fixture.Quad >/dev/null)
echo '["Fixture.quad", "Fixture.DoubleBig", "Fixture.double_triple", "Fixture.double_zero"]' > "$work/above.json"
(cd "$work/a2" && lake env "$bin" bridge-hashes --import Fixture.Quad --import Fixture.Uses \
  --names "$work/above.json" --out "$work/above-a.json" >/dev/null)
cp "$work/a2/Fixture/Quad.lean" "$work/c/Fixture/Quad.lean"
(cd "$work/c" && lake build -q Fixture.Quad Fixture.Bridges >/dev/null)
(cd "$work/c" && lake env "$bin" extract --root Fixture --restored Fixture.Bridges --out "$work/out-restored" --commit C --repo test/fixture >/dev/null)
python3 - "$work/above-a.json" "$work/out-restored" <<'EOF11'
import json, sys
from pathlib import Path
h = json.load(open(sys.argv[1]))
c = Path(sys.argv[2])
decls = {r["name"]: r for r in map(json.loads, (c / "decls.jsonl").read_text().splitlines())}
rows = {r["decl"]: r for r in map(json.loads, (c / "facets/bridge.restored.jsonl").read_text().splitlines())}
assert len(h) == 4, h
for n in h:
    r = rows[n]
    assert r["hash"] == h[n]["hash"] != decls[n]["hashes"]["meaning"], (n, r, h[n])
    [b] = r["bridges"]
    assert (b["theorem"], b["of"], b["relation"], r["relation"]) == \
        ("Fixture.Bridges.FromA.bridge.Fixture.double", "Fixture.double", "eq", "eq"), r
assert "Fixture.triple" not in rows and "Fixture.IsDouble" not in rows
EOF11
echo "ok: hashes with double's old hash restored are A's"

# A structure: A's class `Doubler` states its law as a field, C's repackages it in a class
# `DoublesTo`, its data unchanged. Its cone, exported from A, rebuilt in C: the old copy has A's hash,
# and its goal (`up-to`: the same data, equivalent `Prop` fields) is proved by `bridge_structure`.
# With it in C's environment, what rests on `Doubler` (through its type, its projection, its
# constructor) has A's hash again; a match on it binds the `Prop` field, and is not restored.
cat > "$work/a2/Fixture/Doubler.lean" <<'EOF13'
import Fixture.Basic

class Fixture.Doubler (α : Type) [Add α] where
  dbl : α → α
  dbl_eq : ∀ a, dbl a = a + a

def Fixture.dblTwice {α : Type} [Add α] [Fixture.Doubler α] (a : α) : α :=
  Fixture.Doubler.dbl (Fixture.Doubler.dbl a)

theorem Fixture.dblTwice_eq {α : Type} [Add α] [Fixture.Doubler α] (a : α) :
    Fixture.dblTwice a = (a + a) + (a + a) := by
  unfold Fixture.dblTwice; rw [Fixture.Doubler.dbl_eq, Fixture.Doubler.dbl_eq]

instance Fixture.natDoubler : Fixture.Doubler Nat := ⟨fun n => n + n, fun _ => rfl⟩

def Fixture.dblOf {α : Type} [Add α] : Fixture.Doubler α → α → α
  | ⟨f, _⟩ => f
EOF13
cat > "$work/c-doubler.lean" <<'EOF14'
import Fixture.Basic

class Fixture.DoublesTo {α : Type} [Add α] (f : α → α) : Prop where
  eq : ∀ a, f a = a + a

class Fixture.Doubler (α : Type) [Add α] where
  dbl : α → α
  dbl_eq : Fixture.DoublesTo dbl

def Fixture.dblTwice {α : Type} [Add α] [Fixture.Doubler α] (a : α) : α :=
  Fixture.Doubler.dbl (Fixture.Doubler.dbl a)

theorem Fixture.dblTwice_eq {α : Type} [Add α] [Fixture.Doubler α] (a : α) :
    Fixture.dblTwice a = (a + a) + (a + a) := by
  unfold Fixture.dblTwice; rw [(Fixture.Doubler.dbl_eq (α := α)).eq, (Fixture.Doubler.dbl_eq (α := α)).eq]

instance Fixture.natDoubler : Fixture.Doubler Nat := ⟨fun n => n + n, ⟨fun _ => rfl⟩⟩

def Fixture.dblOf {α : Type} [Add α] : Fixture.Doubler α → α → α
  | ⟨f, _⟩ => f
EOF14
(cd "$work/a2" && lake build -q Fixture.Doubler >/dev/null)
(cd "$work/a2" && lake env "$bin" extract --root Fixture --out "$work/out-a-structure" --commit A2 --repo test/fixture >/dev/null)
echo '["Fixture.Doubler"]' > "$work/doubler-root.json"
(cd "$work/a2" && lake env "$bin" bridge-closure --import Fixture.Doubler --names "$work/doubler-root.json" --out "$work/doubler-closure.json" >/dev/null)
echo '["Fixture.Doubler", "Fixture.Doubler.mk"]' > "$work/doubler-cone.json"
(cd "$work/a2" && lake env "$bin" bridge-export --import Fixture.Doubler --names "$work/doubler-cone.json" \
  --goals "$work/doubler-root.json" --namespace Fixture.Bridges.FromA2 --from-library fixture --from-commit A \
  --out "$work/c/doubler-cone.json" >/dev/null)
cp "$work/c-doubler.lean" "$work/c/Fixture/Doubler.lean"
cat > "$work/c/Fixture/DoublerBridges.lean" <<'EOF15'
import Fixture.Doubler
import TrustAnnotations

bridge_import "doubler-cone.json"

@[bridge] theorem Fixture.Bridges.FromA2.bridge.Fixture.Doubler : _root_.Fixture.Bridges.FromA2.goal.Fixture.Doubler := by
  bridge_structure
EOF15
(cd "$work/c" && lake build -q Fixture.DoublerBridges >/dev/null)
(cd "$work/c" && lake env "$bin" extract --root Fixture --restored Fixture.DoublerBridges --out "$work/out-restored-doubler" \
  --commit C --repo test/fixture >/dev/null)
python3 - "$work/out-a-structure" "$work/doubler-closure.json" "$work/out-restored-doubler" <<'EOF16'
import json, sys
from pathlib import Path
closure = json.load(open(sys.argv[2]))
h = {r["name"]: {"hash": r["hashes"]["meaning"]} for r in map(json.loads, (Path(sys.argv[1]) / "decls.jsonl").read_text().splitlines())}
c = Path(sys.argv[3])
assert closure["Fixture.Doubler"]["kind"] == "induct" and closure["Fixture.Doubler"]["structure"], closure["Fixture.Doubler"]
assert closure["Fixture.Doubler.mk"]["induct"] == "Fixture.Doubler", closure["Fixture.Doubler.mk"]
decls = {r["name"]: r for r in map(json.loads, (c / "decls.jsonl").read_text().splitlines())}
def facet(f): return {r["decl"]: r for r in map(json.loads, (c / f"facets/{f}.jsonl").read_text().splitlines())}
ns = "Fixture.Bridges.FromA2."
assert decls[ns + "OLD.Fixture.Doubler"]["hashes"]["meaning"] == h["Fixture.Doubler"]["hash"] != decls["Fixture.Doubler"]["hashes"]["meaning"]
[goal] = facet("annotation.bridge_goal")[ns + "goal.Fixture.Doubler"]["entries"]
goal = json.loads(goal) if isinstance(goal, str) else goal
assert (goal["relation"], goal["oldHash"]) == ("up-to", h["Fixture.Doubler"]["hash"]), goal
rows = facet("bridge.restored")
for n in ["Fixture.dblTwice", "Fixture.dblTwice_eq", "Fixture.natDoubler"]:
    r = rows[n]
    assert r["hash"] == h[n]["hash"] != decls[n]["hashes"]["meaning"], (n, r, h[n])
    [b] = r["bridges"]
    assert (b["theorem"], b["of"], b["relation"], r["relation"]) == \
        (ns + "bridge.Fixture.Doubler", "Fixture.Doubler", "up-to", "up-to"), r
assert rows["Fixture.dblOf"]["hash"] != h["Fixture.dblOf"]["hash"], rows["Fixture.dblOf"]
EOF16
echo "ok: a structure's bridge (up-to), and hashes with its old hash restored are A's"

# Module docstrings. A Markdown one is recorded as written. A Verso one (`set_option doc.verso true`)
# is not where Lean keeps Markdown ones, and before 0.19.1 the module had no docstring at all: each
# is rendered to Markdown, its sections at their level in the module (`#` the title, `##` a section).
cp -r "$work/b" "$work/v"
cp -r "$here/fixture-verso/." "$work/v/"
(cd "$work/v" && lake build -q Fixture.VersoDocs >/dev/null)
(cd "$work/v" && lake env "$bin" extract --root Fixture.VersoDocs --out "$work/out-verso" --commit V --repo test/fixture >/dev/null)
python3 - "$work/out-a" "$work/out-verso" <<'EOF12'
import json, sys
from pathlib import Path
a, v = (Path(p) for p in sys.argv[1:])
def docs(d): return {r["name"]: r["doc"] for r in map(json.loads, (d / "modules.jsonl").read_text().splitlines())}
markdown = docs(a)
assert markdown["Fixture.Basic"] == ["# Fixture for the extractor\n\nVersion A. `test/fixture-b` overlays some of these files with a version B, and `test/check.py`\nchecks how every hash of the declaration key moves between the two."], markdown["Fixture.Basic"]
assert markdown["Fixture"] == [], markdown["Fixture"]
verso = docs(v)["Fixture.VersoDocs"]
assert verso == [
    "# Verso module docstrings, with $x^2$\n\n"
    "A summary with *emphasis*, **bold** and maths $x^2 + 1$.\n\n"
    "## Main definitions\n\n"
    "* `Fixture.double`: a definition of another module.\n\n"
    "* `Fixture.triple 1` : a term.\n\n"
    "### A subsection\n\n"
    "Its text, with `a literal`.",
    "## Main results\n\n"
    "* `Fixture.quadruple_zero`, `quadruple`: named once they are declared.",
], verso
EOF12
echo "ok: module docstrings, Markdown as written and Verso rendered to Markdown"

if [ $# -ge 1 ]; then
  mkdir -p "$1"
  rm -rf "$1/fixture-a" "$1/fixture-b" "$1/fixture-b-partial" "$1/fixture-b-closure" "$1/fixture-bridges" "$1/fixture-restored" \
    "$1/fixture-a2" "$1/fixture-restored-structure"
  cp -r "$work/out-a" "$1/fixture-a"
  cp -r "$work/out-b" "$1/fixture-b"
  cp -r "$work/out-b-partial" "$1/fixture-b-partial"
  cp -r "$work/out-b-closure" "$1/fixture-b-closure"
  cp -r "$work/out-bridges" "$1/fixture-bridges"
  cp -r "$work/out-restored" "$1/fixture-restored"
  cp -r "$work/out-a-structure" "$1/fixture-a2"
  cp -r "$work/out-restored-doubler" "$1/fixture-restored-structure"
  echo "kept the datasets in $1"
fi
