#!/usr/bin/env bash
# End-to-end test of the extractor on a two-version fixture.
#
# Builds test/fixture (version A), extracts it twice (the dataset must be identical both times),
# overlays test/fixture-b (version B), extracts again, and runs test/check.py on the two datasets:
# it checks the nodes, kinds, edges, facets, and how each hash of the declaration key moves
# between A and B. Last, extracts B again as if `Fixture.Uses` did not build: that module and the
# root, which imports it, must be listed as unavailable, and nothing else may change.
#
# Usage: test/run.sh [KEEP_DIR]   (after `lake build` of the extractor)
#   With KEEP_DIR, the datasets are copied to KEEP_DIR/fixture-a, KEEP_DIR/fixture-b,
#   KEEP_DIR/fixture-b-partial, KEEP_DIR/fixture-b-closure and KEEP_DIR/fixture-bridges.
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
(cd "$work/a" && lake env "$bin" extract --root Fixture --out "$work/out-a" --commit A --repo test/fixture)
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
(cd "$work/b" && lake env "$bin" extract --root Fixture --out "$work/out-b" --commit B --repo test/fixture)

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
echo "ok: the closure does not depend on the parts"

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

# Above `double`: `double_triple`, stale underneath in B, and `quad` and the structure `DoubleBig`,
# added to both versions here. bridge_rebuild rebuilds their old versions by substitution, with no old source; the
# dataset must give each old copy A's meaning hash (the theorem's copy comes from its bridge).
cp -r "$work/a" "$work/a2"
cat > "$work/a2/Fixture/Quad.lean" <<'EOF8'
import Fixture.Basic

def Fixture.quad (n : Nat) : Nat := Fixture.double n + Fixture.double n

structure Fixture.DoubleBig (n : Nat) : Prop where
  big : 10 ≤ Fixture.double n
EOF8
(cd "$work/a2" && lake build -q Fixture.Quad >/dev/null)
echo '["Fixture.quad", "Fixture.double_triple", "Fixture.DoubleBig"]' > "$work/above.json"
(cd "$work/a2" && lake env "$bin" bridge-hashes --import Fixture.Quad --import Fixture.Uses \
  --names "$work/above.json" --out "$work/above-a.json" >/dev/null)
cp "$work/a2/Fixture/Quad.lean" "$work/c/Fixture/Quad.lean"
python3 - "$work/above-a.json" "$work/c/bridge-rebuild.json" <<'EOF9'
import json, sys
h = json.load(open(sys.argv[1]))
json.dump({"spec": "ltb-bridge-rebuild/1", "namespace": "Fixture.Bridges.UpA", "uses": ["Fixture.Bridges.FromA"],
           "from": {"library": "fixture", "commit": "A", "toolchain": "test"},
           "goals": [{"name": n, "oldHash": h[n]["hash"]} for n in h]},
          open(sys.argv[2], "w"))
EOF9
cat > "$work/c/Fixture/BridgesUp.lean" <<'EOF10'
import Fixture.Bridges
import Fixture.Uses
import Fixture.Quad

bridge_rebuild "bridge-rebuild.json"

@[bridge] theorem Fixture.Bridges.UpA.bridge.Fixture.quad : _root_.Fixture.Bridges.UpA.goal.Fixture.quad := by
  intro n
  unfold _root_.Fixture.Bridges.UpA.OLD.Fixture.quad _root_.Fixture.quad
  rw [_root_.Fixture.Bridges.FromA.bridge.Fixture.double]

@[bridge] theorem Fixture.Bridges.UpA.bridge.Fixture.double_triple :
    _root_.Fixture.Bridges.UpA.goal.Fixture.double_triple := by
  delta _root_.Fixture.Bridges.UpA.goal.Fixture.double_triple
  have h := _root_.Fixture.Bridges.FromA.bridge.Fixture.double
  unfold _root_.Fixture.Bridges.FromA.goal.Fixture.double at h
  simp only [h]

@[bridge] theorem Fixture.Bridges.UpA.bridge.Fixture.DoubleBig : _root_.Fixture.Bridges.UpA.goal.Fixture.DoubleBig := by
  intro n
  have h := _root_.Fixture.Bridges.FromA.bridge.Fixture.double
  unfold _root_.Fixture.Bridges.FromA.goal.Fixture.double at h
  apply propext
  constructor <;> intro hb <;> cases hb <;> constructor <;> simp only [h] at * <;> assumption

bridge_complete Fixture.Bridges.UpA
EOF10
(cd "$work/c" && lake build -q Fixture.BridgesUp >/dev/null)
(cd "$work/c" && lake env "$bin" extract --root Fixture.BridgesUp --out "$work/out-bridges-up" --commit C --repo test/fixture >/dev/null)
python3 - "$work/above-a.json" "$work/out-bridges-up" <<'EOF11'
import json, sys
from pathlib import Path
h = json.load(open(sys.argv[1]))
c = Path(sys.argv[2])
decls = {r["name"]: r for r in map(json.loads, (c / "decls.jsonl").read_text().splitlines())}
goals = {r["decl"]: r for r in map(json.loads, (c / "facets/annotation.bridge_goal.jsonl").read_text().splitlines())}
assert set(h) == {"Fixture.quad", "Fixture.double_triple", "Fixture.DoubleBig"}, h
for n in h:
    old = decls["Fixture.Bridges.UpA.OLD." + n]["hashes"]["meaning"]
    assert old == h[n]["hash"], (n, old, h[n]["hash"])
    [g] = goals["Fixture.Bridges.UpA.goal." + n]["entries"]
    g = json.loads(g) if isinstance(g, str) else g
    assert g["oldHash"] == h[n]["hash"] and g["of"] == n, g
    assert decls[n]["hashes"]["meaning"] != old, n
EOF11
echo "ok: old versions rebuilt by substitution above double, with A's hashes"

if [ $# -ge 1 ]; then
  mkdir -p "$1"
  rm -rf "$1/fixture-a" "$1/fixture-b" "$1/fixture-b-partial" "$1/fixture-b-closure" "$1/fixture-bridges"
  cp -r "$work/out-a" "$1/fixture-a"
  cp -r "$work/out-b" "$1/fixture-b"
  cp -r "$work/out-b-partial" "$1/fixture-b-partial"
  cp -r "$work/out-b-closure" "$1/fixture-b-closure"
  cp -r "$work/out-bridges" "$1/fixture-bridges"
  echo "kept the datasets in $1"
fi
