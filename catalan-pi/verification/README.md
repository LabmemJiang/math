# Verification for the nine-sheeted cover

The [manuscript](../main.tex) uses [the fixed-prime specialization of DQual](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Qual.lean#L18-L29). The table pairs the computational checks with the corresponding arguments in the paper.

| File | What it checks | Geometric and algebraic arguments |
| --- | --- | --- |
| [Catalan15.lean](Catalan15.lean) | A path basis exists, there are 15 words, the comparison and Galois matrices act on path columns, polynomial zeros are transported, and four orbit conditions suffice to exclude every nonzero relation. | Matching the concrete meridians and integrals to the formal coordinates, evaluating the two linear forms, constructing the Galois element and verifying the four hypotheses for these values. |
| [Replay15.lean](Replay15.lean) | Replays the dependencies of 11 named targets in a fresh Lean kernel environment and compares all 11 types. | Identification of the path matrices and the orbit coordinates. |
| [Magnus15.lean](Magnus15.lean) | Proves the recurrence for all signed words and the consequence of the final increments by induction. | The geometric identification of increments and extension to profinite paths. |
| [check.py](check.py) | Computes the two Frobenius exponent rows and enumerates the joint image of the permutations and all 15 truncated word coefficients modulo three. | Existence and compatibility of the Frobenius elements and the calculation of the two meridians on the fiber. |

## Finite check

From this directory, with Python 3.9 or later, run

```sh
python -B -I check.py
```

The script uses the standard library, works without network access and writes no files. Expected output is

```text
Joint states, permutations, target states: 2187 81 27
Every target state has (Y, YX, YXX) = (0, 0, 1) modulo 3.
```

The two primes send the pair (i, ζ) to (5, 3) and (8, 3) in the field of 13 elements. The rows of exponents for the three radicals are (2, 0, 0) and (2, 1, 2). Their difference is (0, 2, 1). Relabeling by the sheet index gives (0, 1, 2).

The program applies path permutations in chronological order. It starts with the identity permutation and the constant series 1 and closes this set of pairs under both generators and their inverses. A word coefficient in a product is computed by summing over all splits of that word.

## Lean check

Use the [pinned source revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) of `openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. Its [toolchain](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain) specifies Lean 4.34.1. Its [Lake configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L90-L92) pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`.

The following is a Lake recipe for a separate Linux checkout. Start in the checkout's `lean` directory, with the locked packages available. Copy the three Lean files here from this verification folder. Use an external checkout to keep generated files out of the manuscript directory. The official Mathlib cache can shorten the build.

```bash
set -eu
export TMPDIR="$PWD/.tmp"
export MATHLIB_CACHE_DIR="$PWD/.cache/mathlib"
mkdir -p "$TMPDIR" "$MATHLIB_CACHE_DIR"
lake exe cache get
lake build OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis \
  OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations \
  OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials \
  OAI.NumberTheory.Transcendence.Curves.Integrals.Line \
  OAI.NumberTheory.Transcendence.Curves.Integrals.Systems \
  OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise \
  OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual \
  OAI.NumberTheory.Transcendence.Shared.DenseNF
lake env lean -DautoImplicit=false -o Catalan15.olean Catalan15.lean
lake env lean -DautoImplicit=false -o Magnus15.olean Magnus15.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean --run Replay15.lean'
```

The recorded run used direct Lean invocations with the object and Mathlib paths on `LEAN_PATH`. It reused 704 previously compiled upstream objects, checked the corresponding source blobs against the pinned Git tree, and compiled both local theorem files afresh. In a separate working directory containing the files, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DautoImplicit=false -o Catalan15.olean Catalan15.lean
lean -DautoImplicit=false -o Magnus15.olean Magnus15.lean
lean --run Replay15.lean
```

The sources print the axiom dependencies and the types of `transport` and `orbitCriterion`. The replay reported 126,159 declarations from 11 targets, one `Checked` line for each target, and `Replay completed.` The only axiom names encountered were `propext`, `Classical.choice` and `Quot.sound`. The separate check of `Cyclotomic15.ModThree.witness` reported only `propext`. The standalone driver uses an unsafe entry point to call the [Lean kernel replay interface](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Replay.lean). Neither theorem file imports the driver.

### Source hashes

The hashes below are SHA-256 over the exact bytes of the local theorem files and driver. Line endings affect these values.

```text
534d7f79f58e12f5b5ad91e7580dd89bd6f7a5eb57c8f853ea6888795533efbc  Catalan15.lean
5ce56c1ed317b9e572f4fbc33c5714479118a74cf5ce6e66c583e0c4c335aab1  Magnus15.lean
9d533fa0594945e06497ebffdf9b33abf0666941302c695c6e3223cc93aeb079  Replay15.lean
```

### Applying the orbit criterion

The last four mathematical hypotheses of `orbitCriterion` are transcendence of the first coordinate, constancy of that coordinate along the orbit, polynomial dependence of the second coordinate on the exponent, and different values at exponents zero and one. Sections 3–6 of the first version verify these hypotheses for the two chosen coordinates.
