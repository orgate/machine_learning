# Complementary minors and low-degree identities on Boolean quadratic varieties

**Alfred Ajay Aureate Rajakumar** · Independent Researcher · [aar653@nyu.edu](mailto:aar653@nyu.edu)

This paper studies polynomial observations of binary vectors satisfying $x_i((Cx)_i+\ell_i)=0$. It asks how many rows and columns must be deleted to express every observation of a given degree using matrix minors, and when local graph equations generate all low-degree identities.

For a degree bound $d$, a common coefficient family works for both principal-system sums and nonsingular selectors. The upper bound of $2d$ is sharp for linear combinations of inverse minors. On once-subdivided graphs, every vanishing cubic has a certificate using multipliers of degree at most two. A ten-vertex Möbius ladder shows that this conclusion can fail on general graphs. Local complementation preserves the dimension of the quotient of cubic identities by the static certificates.

## Read the paper and proofs

- [Manuscript source](main.tex)
- [Theorem coverage and limitations](THEOREM_COVERAGE.md)
- [Proof guide and detailed reproduction instructions](anc/README.md)
- [Citation metadata](CITATION.cff) and [suggested arXiv metadata](ARXIV_METADATA.md)

## Reproduce the checks

Run these commands from the directory containing this README. Use Python 3.10 or later and Lean 4.19.0. The first Lean suite requires only the standard library.

```bash
shasum -a 256 -c SHA256SUMS
bash anc/run.sh
```

For the second suite, set the path to an existing built Lake project with Mathlib checked out at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The project can live anywhere. The script reads its dependency paths and builds the submitted modules separately.

```bash
MATHLIB_PROJECT="/absolute/path/to/your/lake/project"
bash anc/run_mathlib.sh "$MATHLIB_PROJECT"
```

The expected pass lines are

```text
Strict import audit passed: 59 distinct theorems
Strict Mathlib audit passed: 132 theorems in 27 modules
```

Eight qualified declaration names occur in both inventories. The combined count is 183 distinct names. These counts include intermediate lemmas. The manuscript explains which arguments remain outside the formalization.

## Build the PDF

With pdfLaTeX and the packages imported by the manuscript installed, run the following in this directory.

```bash
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || break
done
```

The output is `main.pdf`. See the [project on GitHub](https://github.com/orgate/machine_learning/tree/main/boolean_quadratic_minors). The reference commit for the original verification code is `0f0cbea`.
