#!/usr/bin/env python3
"""End-to-end clean-room verifier for qdist-cert v1.1.4.
Fails loudly if no C++20 compiler is available. Verifies hash-disjointness, compiles both
qdist_search & qdist_check (-std=c++20 -O2 -Wall -Wextra), runs both selftest suites,
replays the bundled P3W6 [[144,36,8]]_3 certificate (ACCEPT_FULL, 240/240 cells, 67,564 nodes),
and verifies a tamper negative control (REJECT claim_lower_not_canonical)."""
import hashlib, pathlib, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
assert not (ROOT / ".github").exists(), "Forbidden .github directory present"
assert (ROOT / "paper" / "main.pdf").is_file(), "Missing paper/main.pdf"

src_search = ROOT / "src" / "qdist_search.cpp"
src_check = ROOT / "src" / "qdist_check.cpp"
code_p3w6 = ROOT / "codes" / "p3w6.qdcode"
cert_p3w6 = ROOT / "codes" / "p3w6.qdcert"

s_txt = src_search.read_text(encoding="utf-8")
c_txt = src_check.read_text(encoding="utf-8")

# 1. Verify strict hash-disjointness
s_long = {ln.strip() for ln in s_txt.splitlines() if len(ln.strip()) >= 60}
c_long = {ln.strip() for ln in c_txt.splitlines() if len(ln.strip()) >= 60}
assert not (s_long & c_long), f"Shared long lines between search and check: {s_long & c_long}"
assert '#include "' not in s_txt and '#include "' not in c_txt, "Local #include found"

# 2. Require a C++20 compiler — never report PASS without compiling & replaying
cxx = shutil.which("g++") or shutil.which("clang++")
if not cxx:
    raise SystemExit("FAIL: C++20 compiler (g++ or clang++) not found on PATH; no replay performed.")

with tempfile.TemporaryDirectory() as td:
    td_p = pathlib.Path(td)
    b_search = td_p / "qdist_search"
    b_check = td_p / "qdist_check"
    subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(src_search), "-o", str(b_search)], check=True)
    subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(src_check), "-o", str(b_check)], check=True)

    # 3. Built-in unit self-tests
    subprocess.run([str(b_search), "selftest"], check=True, stdout=subprocess.DEVNULL)
    subprocess.run([str(b_check), "selftest"], check=True, stdout=subprocess.DEVNULL)

    # 4. Full independent replay of bundled P3W6 [[144,36,8]]_3 certificate
    cp = subprocess.run(
        [str(b_check), "verify", str(code_p3w6), str(cert_p3w6), "full"],
        capture_output=True, text=True, timeout=180,
    )
    lines = cp.stdout.strip().splitlines()
    if cp.returncode != 0 or lines[-1:] != ["verdict ACCEPT_FULL"]:
        raise SystemExit(f"FAIL: P3W6 full replay failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    cert_sha = hashlib.sha256(cert_p3w6.read_bytes()).hexdigest()
    expected_cert_sha = "d278d8cd47944e5f7bfbaf9356404fb75fc1b360191255e953b42d5c817e5e4b"
    if cert_sha != expected_cert_sha:
        raise SystemExit(f"FAIL: codes/p3w6.qdcert SHA-256 mismatch: {cert_sha} != {expected_cert_sha}")
    out_sha = hashlib.sha256(cp.stdout.encode("utf-8")).hexdigest()
    expected_out_sha = "531b7b5567d8c013ccafa6ca0ccbc620e45becefc325eeeb70ad06e029e1f1f5"
    if out_sha != expected_out_sha:
        raise SystemExit(f"FAIL: P3W6 full replay stdout SHA-256 mismatch: {out_sha} != {expected_out_sha}")
    for expected in (
        "field 3 n 144 rows 108 rank 108 k 36 isotropic yes",
        "bnb ok D 7 sym block 36 roots 16 cells 240 replayed 240 replayed_nodes 67548 total_nodes 67564 total_nodes_verified yes lower 8",
        "logical ok weight 8",
        "claim lower 8 upper 8 exact yes",
    ):
        if expected not in lines:
            raise SystemExit(f"FAIL: missing expected replay line: {expected}")

    # 5. Tamper negative control: forge claim lower 8 -> lower 9 and confirm REJECT
    bad_cert = td_p / "p3w6_tampered.qdcert"
    orig = cert_p3w6.read_bytes()
    marker = b"claim lower 8 upper 8"
    assert orig.count(marker) == 1, "Unexpected marker count in codes/p3w6.qdcert"
    bad_cert.write_bytes(orig.replace(marker, b"claim lower 9 upper 8"))
    cp_bad = subprocess.run(
        [str(b_check), "verify", str(code_p3w6), str(bad_cert), "full"],
        capture_output=True, text=True, timeout=180,
    )
    bad_lines = cp_bad.stdout.strip().splitlines()
    if cp_bad.returncode != 1 or bad_lines[-1:] != ["verdict REJECT claim_lower_not_canonical"]:
        raise SystemExit(f"FAIL: tamper control did not reject as expected (rc={cp_bad.returncode}): {bad_lines[-3:]}")

print("PASS: hash-disjoint C++20 build + selftests + P3W6 [[144,36,8]]_3 full replay (ACCEPT_FULL, 240/240 cells, 67,564 nodes) + tamper negative control (REJECT claim_lower_not_canonical).")
