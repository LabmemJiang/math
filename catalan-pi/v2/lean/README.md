# Lean proof of Theorem 1.1

[Paper](../main.pdf) · [Final theorems](CatalanIndependent.lean) · [Independent statements](CatalanSpec.lean) · [Replay driver](ReplayCatalan.lean) · [Source hashes](SHA256SUMS)

The three theorems use the actual real series $G=\sum_{n\geq 0}(-1)^n/(2n+1)^2$. They have no parameters or outstanding hypotheses. The independent definitions import only Mathlib. The proof modules do not import those definitions or the replay driver.

| Theorem in `Cyclotomic15` | Definition in `CatalanSpec` | Statement |
| --- | --- | --- |
| `pi_catalan_series` | `complexPair` | Algebraic independence of π and G in ℂ over the algebraic numbers |
| `pi_catalan_real` | `realPair` | Algebraic independence of π and G in ℝ over ℚ |
| `catalan_real_transcendental` | `realTranscendence` | Transcendence of G over ℚ |

## Dependencies

Use [openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) with its toolchain and lockfile. The recorded build used [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) on x86-64 Linux and [Mathlib at d13f23b723b8](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). All 704 upstream OAI modules used in the build were compiled from source.

The upstream [HoffmanBasis module](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean) proves `DQual.assembled` and `PiOddIndependent.assembled`. We use the former for transport of polynomial relations and the latter only for the transcendence of π.

## Reproduce the checks

Set `C15` to the absolute path of this directory. Use Bash, Git, GNU coreutils and Elan. Run the following in a shell with network access and space for a fresh upstream checkout and build. All copies and build products go into a new temporary directory outside the paper repository. The hashes cover the original bytes, including line endings.

~~~bash
set -euo pipefail
: "${C15:?Set C15 to the absolute path of v2/lean}"
work=$(mktemp -d)
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
git init -q "$work/math"
git -C "$work/math" remote add origin https://github.com/openai/math.git
git -C "$work/math" fetch --depth=1 origin "$rev"
git -C "$work/math" -c core.autocrlf=false checkout --detach FETCH_HEAD
cd "$work/math/lean"
test "$(git rev-parse HEAD)" = "$rev"
export MATHLIB_CACHE_DIR="$work/cache"
export TMPDIR="$work/tmp"
mkdir -p "$TMPDIR" "$MATHLIB_CACHE_DIR"
files=(CatalanSpec Catalan15 Dilog15 Kummer15 Cover15 Winding15 Readout15
       Gauge15 Operators15 Tri15 Motion15 Poly15 CatalanIndependent)
for m in "${files[@]}" ReplayCatalan; do
  cp "$C15/$m.lean" .
done
sha256sum -c "$C15/SHA256SUMS"
lake exe cache get
mapfile -t upstream < <(awk '$1=="import" && $2 ~ /^OAI[.]/ {print $2}' \
  "${files[@]/%/.lean}" | tr -d '\r' | sort -u)
lake build "${upstream[@]}"
lake env bash -eu -c '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in "$@"; do
    lean -j3 -DautoImplicit=false -o "$m.olean" "$m.lean"
  done
  lean -j3 -DautoImplicit=false --run ReplayCatalan.lean
' bash "${files[@]}"
~~~

## Kernel replay

The original build and replay recorded the following output, with other checks omitted here for brevity.

~~~text
Final theorem closure 134506 declarations
Replaying 134516 declarations from 8 targets
Replay completed.
~~~

The driver checks definitional equality of the three theorem types with the independent statements before and after replay. It checks for 13 named dependencies in the combined closure of the three theorems. It rejects unsafe or partial declarations in the closure and allows only `propext`, `Classical.choice` and `Quot.sound` as axioms. The additional five targets are the three independent statements, `Cyclotomic15.dimension` and `Cyclotomic15.Nine.nine`.

The recorded run exited with status 0. The driver uses [Lean's replay interface](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Replay.lean) to rebuild declarations in an empty environment and compare the types of all eight targets and thirteen specified dependencies. Its `unsafe main` is confined to the checker.

## Proof modules

| Paper | Modules |
| --- | --- |
| Section 2 and the orbit criterion | [Catalan15](Catalan15.lean) |
| Section 3 | [Dilog15](Dilog15.lean), [Gauge15](Gauge15.lean) |
| Section 4 | [Kummer15](Kummer15.lean) |
| Section 5 | [Cover15](Cover15.lean), [Winding15](Winding15.lean), [Readout15](Readout15.lean) |
| Section 6 | [Operators15](Operators15.lean), [Tri15](Tri15.lean), [Motion15](Motion15.lean), [Poly15](Poly15.lean), [CatalanIndependent](CatalanIndependent.lean) |
