# Deepest holes and repair matroids of graphic and low-symplectic-rank binary sumsets

A selection takes at most one edge from each star. Which vertices can we allow to change so that every prescribed parity pattern is attainable? The paper characterizes these universal sets by matroid spanning and constructs the deepest patterns in polynomial time. It also treats binary pairs whose alternating form has rank at most two.

This package accompanies Section 14. It includes the Lean sources, finite checks, pinned Lake configuration, integrity manifest and verification evidence. Start in the directory that contains replay.py. The paper and LaTeX source are in paper/.

## Python checks

Use Python 3.10 or later without optimization. No third-party Python packages are required.

```bash
python3 replay.py --python
```

## Lean audit

The runner uses the existing sibling project `../01_complementary_minor_PIT` when no local `lean-env/lakefile.toml` is present. It reads the prepared mathlib checkout without updating it. From the directory containing replay.py, run

```bash
unset LEAN_ANCHOR PNP_LEAN_ANCHOR
python3 replay.py
```

Set JOBS=1 for lower memory use. A clean project build produces a fresh run-* directory and writes PASS.txt after all seven audits pass. The expected total is 27 source modules and 120 axiom reports across separate imports. The 120 reports include two overlapping legacy names. The Lean toolchain is 4.19.0 and the mathlib revision is c44e0c8ee63ca166450922a373c7409c5d26b00b.

If an existing Lake project already has the matching Git checkout and cached mathlib, set LEAN_ANCHOR to its absolute path and run python3 replay.py. The older variable PNP_LEAN_ANCHOR remains supported. The --prepared option is reserved for testing with a preassembled Linux mathlib tree and an explicit search path.

## Reading the results

LeanCoverage.md maps the article to its formal results. See evidence/lean/AuditPairs.log and evidence/lean/AuditMetric.log for the exact theorem signatures, and evidence/python/ for finite regression results. In the arXiv archive the log files have an additional .txt extension. Recorded paths have been shortened for portability. Run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux to check the distributed files. The top-level runner checks all formalized results listed in LeanCoverage.md. The algorithmic complexity arguments remain in the paper. The graphic/verify_clean.py helper covers only the original graphic development.

Keep local run directories and downloaded dependencies out of uploads. Raw compiler diagnostics may show local paths. In the project archive, compile the paper by running pdflatex twice on BinarySumsets.tex from paper/.

## Standalone setup

If the sibling project is unavailable, install elan and Git, then create an isolated Lake project outside this repository. Run this block in the project folder, using the same terminal for the replay.

```bash
export LEAN_ANCHOR="$(mktemp -d)"
printf '%s\n' 'leanprover/lean4:v4.19.0' > "$LEAN_ANCHOR/lean-toolchain"
cat > "$LEAN_ANCHOR/lakefile.toml" <<'TOML'
name = "binary_sumsets_anchor"
version = "0.1.0"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
TOML
(cd "$LEAN_ANCHOR" && lake update && lake exe cache get) && python3 replay.py
```

The separate arXiv submission includes these two configuration files in anc/lean-env/. Its README describes the self-contained setup.
