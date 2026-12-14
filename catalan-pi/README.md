# A nine-sheeted cover and the algebraic independence of Catalan's constant and π

**Kenan Jiang** · Preprint · Version 2 · 13 December 2026

[Read the paper](v2/main.pdf) · [LaTeX](v2/main.tex) · [Lean proof and replay guide](v2/lean/README.md) · [Theorem statements](v2/lean/CatalanSpec.lean) · [Standalone repository](https://github.com/LabmemJiang/catalan-pi)

The paper proves that π and Catalan's constant $G=\sum_{n\geq 0}(-1)^n/(2n+1)^2$ are algebraically independent over the algebraic numbers. Two linear forms on a period matrix recover π and a multiple of the dilogarithm at $i$. A nine-sheeted cover detects a Galois action that fixes the first coordinate and moves the second.

## Version 2

The revised argument follows the [Lean proof](v2/lean/CatalanIndependent.lean) of Theorem 1.1. It uses [a fixed revision of openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) for the comparison machinery, transport of polynomial relations and the transcendence of π. Corollary 1.2 follows by taking the sum and difference of the two Hurwitz zeta values.

The recorded Lean 4.34.1 run matched all three final statements before and after replaying 134,516 declarations in an empty environment. The [guide](v2/lean/README.md) gives source hashes, dependencies and replay commands.

## Version 1

[Original paper](main.pdf) · [LaTeX](main.tex) · [Original checks](verification/README.md)

The first version uses a different construction and includes Lean checks for transport, the orbit criterion and the word recurrence.

## Build the revised paper

From the directory containing this README, run the following command twice with TeX Live. Replace `OUTPUT_DIRECTORY` with an existing directory outside the repository.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=OUTPUT_DIRECTORY v2/main.tex
~~~
