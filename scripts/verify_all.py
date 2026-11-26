"""Run all standalone Python verifiers and (if available) Lean 4 checks under results/."""

from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"


def find_lean():
    exe = shutil.which("lean")
    if exe:
        return exe
    for candidate in sorted(
        (Path.home() / ".elan" / "toolchains").glob("leanprover--lean4---*/bin/lean*"),
        reverse=True,
    ):
        if candidate.is_file() and candidate.name in ("lean", "lean.exe"):
            return str(candidate)
    return None


def main():
    py_files = sorted(RESULTS.glob("*/verify*.py"))
    lean_files = sorted(RESULTS.glob("*/*.lean"))
    lean_exe = find_lean()

    failed = []
    for pf in py_files:
        print(f"[PY] {pf.relative_to(ROOT)}")
        res = subprocess.run([sys.executable, "-B", str(pf)], cwd=pf.parent)
        if res.returncode != 0:
            failed.append(str(pf))

    if lean_exe:
        for lf in lean_files:
            print(f"[LEAN] {lf.relative_to(ROOT)} ({lean_exe})")
            res = subprocess.run([lean_exe, str(lf.name)], cwd=lf.parent)
            if res.returncode != 0:
                failed.append(str(lf))
    else:
        print("[LEAN] Skipped (lean executable not found on PATH or ~/.elan/toolchains)")

    if failed:
        print(f"\nFAILED: {failed}")
        sys.exit(1)
    print(f"\nALL CHECKS PASSED ({len(py_files)} Python, {len(lean_files) if lean_exe else 0} Lean).")


if __name__ == "__main__":
    main()
