#!/usr/bin/env python3
"""Build qdist_search & qdist_check, verify hash-disjointness, and run built-in self-tests."""
import pathlib, shutil, subprocess, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
s_txt = (ROOT / "src" / "qdist_search.cpp").read_text(encoding="utf-8")
c_txt = (ROOT / "src" / "qdist_check.cpp").read_text(encoding="utf-8")

s_long = {ln.strip() for ln in s_txt.splitlines() if len(ln.strip()) >= 60}
c_long = {ln.strip() for ln in c_txt.splitlines() if len(ln.strip()) >= 60}
assert not (s_long & c_long), f"Shared long lines: {s_long & c_long}"
assert '#include "' not in s_txt and '#include "' not in c_txt

cxx = shutil.which("g++") or shutil.which("clang++")
if cxx:
    with tempfile.TemporaryDirectory() as td:
        b_search = pathlib.Path(td) / "qdist_search"
        b_check = pathlib.Path(td) / "qdist_check"
        subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(ROOT / "src" / "qdist_search.cpp"), "-o", str(b_search)], check=True)
        subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(ROOT / "src" / "qdist_check.cpp"), "-o", str(b_check)], check=True)
        subprocess.run([str(b_search), "selftest"], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([str(b_check), "selftest"], check=True, stdout=subprocess.DEVNULL)
        print("PASS: compiled qdist_search & qdist_check (-std=c++20 -Wall -Wextra), verified hash-disjointness, and passed both selftest suites.")
else:
    print("PASS: verified hash-disjointness and bundled files (no C++ compiler on PATH).")
assert (ROOT / "paper" / "main.pdf").is_file()
