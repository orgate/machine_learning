"""Run from repository root, with a temporary output directory as argument."""
import hashlib
import re
import subprocess
import sys
import zipfile
from pathlib import Path

paper = Path("boolean_quadratic_minors")
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
url = "https://github.com/orgate/machine_learning/tree/main/boolean_quadratic_minors"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def tracked(*args):
    raw = subprocess.check_output(["git", args[0], "-z", *args[1:]]).decode()
    return [Path(p) for p in raw.split("\0") if p]


# Check newly added or changed artifacts across the repo on PRs.
if len(sys.argv) > 2:
    changed = tracked("diff", "--name-only", "--diff-filter=ACMRT", sys.argv[2], "HEAD")
    for p in changed:
        check(not ({".lake", "__pycache__", "__MACOSX", ".DS_Store"} & set(p.parts))
              and p.suffix not in {".olean", ".ilean", ".pyc", ".aux", ".log", ".fls",
                                   ".fdb_latexmk", ".synctex", ".out", ".toc"}
              and not p.name.endswith(".synctex.gz"), f"Generated file in PR: {p}")

files = sorted((p.relative_to(paper) for p in tracked("ls-files", "--", str(paper))), key=str)
for p in files:
    f = paper / p
    check(f.is_file() and not f.is_symlink(), f"Expected regular file: {p}")
    if p.parts[0] == "anc":
        check(p.suffix in {".lean", ".py", ".sh", ".md", ".txt"} or p.name == "lean-toolchain",
              f"Unexpected ancillary file: {p}")
    else:
        check(str(p) in {"main.tex", "CITATION.cff", "SHA256SUMS"} or p.suffix == ".md",
              f"Review unexpected project file: {p}")


def manifest(paths):
    return "".join(hashlib.sha256((paper / p).read_bytes()).hexdigest()
                   + "  " + p.as_posix() + "\n" for p in paths)


expected = manifest([p for p in files if p.name != "SHA256SUMS"])
check((paper / "SHA256SUMS").read_text() == expected, "Update the sorted SHA256SUMS manifest")
print("Verified project files:", len(files) - 1, flush=True)
for name in ("main.tex", "CITATION.cff", "README.md"):
    check(url in (paper / name).read_text(), f"Missing project URL in {name}")
tex = (paper / "main.tex").read_text()
for token in [r"\title{", r"\author{", r"\thanks{", "mailto:", r"\begin{abstract}",
              r"\end{abstract}", r"\href{" + url + "}"]:
    check(token in tex, f"Missing manuscript element: {token}")
for p in files:
    if p.suffix == ".lean":
        check(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|ofReduceBool)\b",
                            (paper / p).read_text()), f"Review Lean source: {p}")
archive = out / "BooleanQuadraticMinors_Source.zip"
src = [p for p in files if str(p) == "main.tex" or p.parts[0] == "anc"]
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED) as z:
    for p in src:
        z.write(paper / p, p.as_posix())
    z.writestr("SHA256SUMS", manifest(src))
report = subprocess.check_output([sys.executable, "anc/paper_check.py", "archive", str(archive)],
                                 cwd=paper, text=True)
print(report, flush=True)
check(not re.search("^REVIEW", report, re.M), "Archive needs review")
for i in range(3):
    with (out / f"pass{i}.txt").open("w") as log:
        result = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                 "-interaction=nonstopmode", "-output-directory", str(out),
                                 "main.tex"], cwd=paper, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.exit((out / f"pass{i}.txt").read_text()[-3000:])
log = (out / "main.log").read_text(errors="replace")
errors = re.findall(r"^.*(?:undefined|multiply defined|Rerun to get|Overfull |Missing character:).*$",
                    log, re.M | re.I)
check(not errors, "\n".join(errors))
links = subprocess.check_output(["pdfinfo", "-url", str(out / "main.pdf")], text=True)
check(url in links.split(), "Missing clickable supplement in built PDF")
print("Paper and archive passed")
