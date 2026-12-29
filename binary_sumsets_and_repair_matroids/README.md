# Deepest holes and repair matroids of graphic and low-symplectic-rank binary sumsets

Alfred Ajay Aureate Rajakumar • Independent Researcher • 30 December 2026

This project includes the paper in paper/ and the electronic supplement described in Section 14. The separate submission ZIP contains only the supplement. Both use the same verification sources. LeanCoverage.md maps the formal statements to the article. See evidence/lean/AuditPairs.log for the universal binary-pair theorem and evidence/lean/AuditMetric.log for the Hamming distance statements.

## Local installation

Extract BinarySumsets-Project.zip into machine_learning alongside the existing 01_complementary_minor_PIT Lake project. No dependency update is required when that project already has the matching cached revision. Keep the old FlagshipI folder separate. The runner resolves its own path and looks for this sibling project unless PNP_LEAN_ANCHOR is set.

```bash
cd "$HOME/Documents/Alfred/Personal/Github/machine_learning/binary_sumsets_and_repair_matroids"
unset PNP_LEAN_ANCHOR
python3 replay.py --python
python3 replay.py
```

Each run creates a fresh run-* folder. The final two success messages are documented in evidence/python/summary.txt and evidence/lean/summary.txt. The Lean run produces PASS.txt only after all audits. For limited memory, use JOBS=1 python3 replay.py. The Python suite requires Python 3.10 or newer and assertions enabled. It uses only the standard library. Neither check requires building the PDF.

## Independent reproduction

Use Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The Linux verification used the matching mathlib release sources, manifest and compiled cache, with a preassembled LEAN_PATH. The internal --prepared option is for that setup. For a standard Lake project, the default runner checks the manifest and the tracked mathlib checkout, takes the dependency path from Lake and compiles the paper's modules into a new directory. The Mac path lookup is supplied for local replay. No claim is made that this revision was run on the author's computer.

A reader with elan, git and no matching project may create a separate empty directory outside this repository with these two files. In lean-toolchain put the line `leanprover/lean4:v4.19.0`. In lakefile.toml put

```toml
name = "binary_sumsets_anchor"
version = "0.1.0"
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
```

Run lake update then lake exe cache get in that new directory only. Export its absolute path as PNP_LEAN_ANCHOR before calling replay.py. The existing author project requires no update.

Build the PDF by running pdflatex twice on BinarySumsets.tex from paper/. Bibliography entries are embedded. On macOS the integrity check is `shasum -a 256 -c SHA256SUMS` from the project root. The archived evidence is separate from new runs. The graphic/verify_clean.py runner checks only the frozen graphic layer and retains historical messaging. Use the top-level replay.py for the paper.

Absolute directory prefixes in historical compiler logs are abbreviated as <run-directory>. The status line retains the original project nickname. This has no effect on compilation.
