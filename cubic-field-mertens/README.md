# Large Mertens sums over Q(∛2)

**Kenan Jiang** · Preprint

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Verification code](code/verify.py)

For $K=\mathbb{Q}(\sqrt[3]{2})$, let $M_K(t)$ be the sum of the ideal Möbius function over nonzero integral ideals of norm at most $t$. The paper proves the unconditional bound

$$
\limsup_{t\to\infty}\frac{|M_K(t)|}{\sqrt{t}}>1.053.
$$

The argument uses the limit-point theorem of Hu, Kaneko, Martin and Schildkraut. Between $42958.5$ and $86921.5$ the sum increases by $530$. Taking the difference of the two corrected sums cancels the constant from the residue at zero. Its logarithmic term increases, and an explicit contour bound controls the remaining residues. [Hu et al., Proposition 3.3](https://doi.org/10.1017/S0305004124000306)

## Reproduce the finite calculation

Run from this paper's directory with Python 3.8 or later. The script uses only the standard library.

```sh
python -B code/verify.py
```

The script compares the coefficients of the reciprocal Dedekind zeta function through norm 86921 by two independent calculations. The first uses prime ideal splitting. The second expands the eta product $\eta(6z)\eta(18z)$ and applies Dirichlet inversion. It then checks the rational inequalities in the final proof.

```text
M_K(42957) = -244
M_K(42958) = -247
M_K(86920) = 280
M_K(86921) = 283
All 86921 coefficients verified.
Certified lower bound > 1.053
```

## Build the paper

The file [main.tex](main.tex) uses the AMS article class and contains the bibliography and both algorithms. With TeX Live, run the following command twice from this paper's directory, replacing OUTPUT_DIRECTORY with an existing directory outside the repository.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=OUTPUT_DIRECTORY main.tex
```

## Citation

Kenan Jiang. *Large Mertens sums over Q(∛2)*. Preprint, 2026. [Citation metadata](CITATION.cff)
