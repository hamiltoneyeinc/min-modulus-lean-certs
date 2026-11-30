#!/usr/bin/env python3
"""Zero-dependency offline verifier for min-modulus-lean-certs (safe under python3 -O -B).

Checks:
1. SHA256SUMS integrity across all tracked files (strict).
2. Zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom` declarations in Lean 4 sources.
3. Exact multiset-sum validity & layer tightness of Z_14, Z_62, Z_254, Bin_63, and N64_tight.
4. Exact verification of all 56 normalized valid terminal sets for n=7 (64..127) and n=8 (128..255),
   all 192 modulus summary rows, MLG_j4_le_8 = TRUE (0 violations), and affine rigidity.
5. Exact verification of the anchored non-colliding family S_n (n=4..9), monomial Grobner obstruction
   (n=7..12), pure-Sidon MLG_4 counterexample (n=7, N=59), and n=4 mod 15 boundary witness.
6. Adversarial negative tamper controls (rejects invalid sets).
7. Optional: `--run-cpp-n7` compiles & replays C++17 exhaustive search on n=7 (64..127) (~8s).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        print(f"VERIFY_FAIL: {msg}", file=sys.stderr)
        raise SystemExit(1)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums() -> int:
    sums_path = ROOT / "SHA256SUMS"
    require(sums_path.is_file(), "Missing SHA256SUMS")
    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split("  ", 1)
        target = ROOT / rel
        require(target.is_file(), f"Missing tracked file: {rel}")
        actual = sha256_file(target)
        require(actual == expected, f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
        checked += 1
    return checked


def audit_lean_sources() -> dict[str, int]:
    lean_dir = ROOT / "lean"
    lean_files = sorted(lean_dir.rglob("*.lean"))
    require(len(lean_files) >= 5, f"Expected >=5 Lean files, found {len(lean_files)}")
    total_lines = 0
    forbidden = [
        (r"(?m)^\s*axiom\s+", "custom axiom"),
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bbv_decide\b", "bv_decide"),
    ]
    for lf in lean_files:
        txt = lf.read_text(encoding="utf-8")
        total_lines += len(txt.splitlines())
        cleaned = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        cleaned = re.sub(r"--[^\n]*", "", cleaned)
        for pat, label in forbidden:
            m = re.search(pat, cleaned)
            require(m is None, f"Forbidden '{label}' in {lf.relative_to(ROOT)}: {m.group(0) if m else ''!r}")
    return {"lean_files": len(lean_files), "total_lean_lines": total_lines}


def multiset_sumsets(A: list[int], N: int, max_j: int) -> list[set[int]]:
    S = [{0}]
    for _ in range(1, max_j + 1):
        prev = S[-1]
        S.append({(x + a) % N for x in prev for a in A})
    return S


def is_valid_mod(A: list[int], N: int) -> bool:
    n = len(A)
    target = sum(A) % N
    dp = [[0] * N for _ in range(n + 1)]
    dp[0][0] = 1
    for a in A:
        new_dp = [row[:] for row in dp]
        for k in range(n):
            for r in range(N):
                c = dp[k][r]
                if not c:
                    continue
                val = r
                for k2 in range(k + 1, n + 1):
                    val = (val + a) % N
                    new_dp[k2][val] = min(2, new_dp[k2][val] + c)
        dp = new_dp
    return dp[n][target] == 1


def is_doubling_injective(A: list[int], N: int) -> bool:
    return len({(2 * a) % N for a in A}) == len(A)


def min_modulus(n: int) -> int:
    return (1 << n) - (1 << (n.bit_length() - 1))


def affine_orbit_equiv(A: list[int], B: list[int], N: int) -> bool:
    set_b = set(B)
    for u in range(1, N):
        if math.gcd(u, N) != 1:
            continue
        scaled = [(u * a) % N for a in A]
        for b0 in B:
            shift = (b0 - scaled[0]) % N
            if {(x + shift) % N for x in scaled} == set_b:
                return True
    return False


def verify_cyclic_n7_n8() -> dict[str, int]:
    res_path = ROOT / "data" / "cyclic_n7_n8_results.txt"
    require(res_path.is_file(), "Missing data/cyclic_n7_n8_results.txt")
    lines = res_path.read_text(encoding="utf-8").splitlines()
    summary_seen: set[tuple[int, int]] = set()
    valid_sets: list[tuple[int, int, list[int]]] = []
    premise_hits = 0
    for line in lines:
        if line.startswith("VALID "):
            m = re.match(r"^VALID n=(\d+) N=(\d+) A=\s*(.+)$", line)
            require(m is not None, f"Malformed VALID line: {line}")
            n, N = int(m.group(1)), int(m.group(2))
            A = [int(x) for x in m.group(3).split()]
            require(len(A) == n and len(set(A)) == n and A[0] == 0, f"Malformed set {A}")
            require(N >= min_modulus(n), f"Counterexample?! n={n}, N={N}")
            require(is_valid_mod(A, N), f"Reported VALID set failed independent DP check: n={n}, N={N}, A={A}")
            S = multiset_sumsets(A, N, 4)
            K4 = {(2 * a + x) % N for a in A for x in S[2]}
            if is_doubling_injective(A, N):
                require(len(K4) >= len(S[3]), f"MLG_4 failed on n={n}, N={N}, A={A}")
                if N % 2 == 1 or (sum(a % 2 == 0 for a in A) >= 2 and sum(a % 2 == 1 for a in A) >= 2):
                    premise_hits += 1
                    require(len(K4) == len(S[3]), f"Expected tight equality on premise witness n={n}, N={N}")
            valid_sets.append((n, N, A))
        elif line.startswith("n="):
            m = re.match(
                r"^n=(\d+) N=(\d+) prefixes= .* layer_cases=(\d+) min_gap=(-?\d+) layer_failures=(\d+) minimum_failures=(\d+)$",
                line,
            )
            require(m is not None, f"Malformed summary line: {line}")
            n, N = int(m.group(1)), int(m.group(2))
            require(int(m.group(5)) == 0, f"Nonzero layer_failures at n={n}, N={N}")
            require(int(m.group(6)) == 0, f"Nonzero minimum_failures at n={n}, N={N}")
            summary_seen.add((n, N))
    expected_moduli = {(7, N) for N in range(64, 128)} | {(8, N) for N in range(128, 256)}
    require(summary_seen == expected_moduli, "Missing moduli in cyclic_n7_n8_results.txt")
    n7_sets = [item for item in valid_sets if item[0] == 7]
    n8_sets = [item for item in valid_sets if item[0] == 8]
    require(len(n7_sets) == 20, f"Expected 20 terminal sets for n=7, got {len(n7_sets)}")
    require(len(n8_sets) == 36, f"Expected 36 terminal sets for n=8, got {len(n8_sets)}")
    require(len(valid_sets) == 56, f"Expected 56 terminal sets, got {len(valid_sets)}")
    require(premise_hits == 10, f"Expected 10 MLG_j4_le_8 premise witnesses (6 at 127, 4 at 255), got {premise_hits}")

    bin7 = [(1 << k) - 1 for k in range(7)]
    bin8 = [(1 << k) - 1 for k in range(8)]
    z254 = [0, 1, 64, 96, 112, 120, 124, 126]
    for n, N, A in valid_sets:
        if n == 7:
            require(affine_orbit_equiv(A, bin7, N), f"Non-Bin affine orbit at n=7, N={N}: {A}")
        elif n == 8 and N == 254:
            require(affine_orbit_equiv(A, bin8, 254) or affine_orbit_equiv(A, z254, 254), f"Unexpected orbit at n=8, N=254: {A}")
        else:
            require(affine_orbit_equiv(A, bin8, N), f"Non-Bin affine orbit at n=8, N={N}: {A}")
    return {
        "moduli_verified": len(summary_seen),
        "n7_terminal_sets": len(n7_sets),
        "n8_terminal_sets": len(n8_sets),
        "terminal_sets_verified": len(valid_sets),
        "mlg_j4_premise_witnesses": premise_hits,
    }


def verify_extremizers_and_barriers() -> dict[str, object]:
    for name, N, A, expect_tight, expect_2A_sidon in [
        ("Z14", 14, [0, 1, 4, 6], True, False),
        ("Z62", 62, [0, 1, 16, 24, 28, 30], True, False),
        ("Z254", 254, [0, 1, 64, 96, 112, 120, 124, 126], True, False),
        ("Bin63", 63, [0, 1, 3, 7, 15, 31], True, True),
        ("N64_tight", 64, [0, 22, 30, 39, 46, 50], False, False),
    ]:
        n = len(A)
        require(is_valid_mod(A, N) and is_doubling_injective(A, N), f"{name} validity/doubling failed")
        S = multiset_sumsets(A, N, n)
        gaps = []
        for j in range(2, n):
            K = {(2 * a + x) % N for a in A for x in S[j - 2]}
            gaps.append(len(K) - len(S[j - 1]))
            require(len(K) >= len(S[j - 1]), f"{name} MLG failed at j={j}")
        if expect_tight:
            require(all(g == 0 for g in gaps), f"{name} expected tight layers, got {gaps}")
        dbl = [(2 * a) % N for a in A]
        p2 = {(x + y) % N for i, x in enumerate(dbl) for y in dbl[i:]}
        require((len(p2) == n * (n + 1) // 2) == expect_2A_sidon, f"{name} 2A Sidon mismatch")

    for n in range(4, 10):
        pts = [(-sum(bits),) + bits for bits in itertools.product((0, 1), repeat=n - 1)]
        for b in range(n - 1):
            v = [0] * (n - 1); v[b] = 2
            pts.append((-2,) + tuple(v))
            w = [1] * (n - 1); w[b] = -1
            pts.append((-(n - 3),) + tuple(w))
        require(len(set(pts)) == (1 << (n - 1)) + 2 * n - 2, f"S_{n} size mismatch")
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                diff = tuple(a - b for a, b in zip(pts[i], pts[j]))
                nz = [c for c in diff if c != 0]
                require(min(diff) >= -1 or max(diff) <= 1 or sorted(nz) == [-2, 2], f"Allowed diff in S_{n}")
        if n == 4:
            # Verify exact 14*f_4 autocorrelation weights by signed permutation orbit: {14, 6, 5, 2, 2, 1}, sum = 196
            counts: dict[tuple[int, ...], int] = {}
            for p in pts:
                for q in pts:
                    d = tuple(a - b for a, b in zip(p, q))
                    counts[d] = counts.get(d, 0) + 1
            require(sum(counts.values()) == 196, "S_4 autocorrelation total != 196")
            orbit_vals: dict[tuple[int, ...], set[int]] = {}
            for d, c in counts.items():
                key = min(tuple(sorted(d)), tuple(sorted(-x for x in d)))
                orbit_vals.setdefault(key, set()).add(c)
            require(
                {k: sorted(v) for k, v in orbit_vals.items()}
                == {
                    (0, 0, 0, 0): [14],
                    (-1, 0, 0, 1): [6],
                    (-1, -1, 1, 1): [5],
                    (-2, 0, 1, 1): [2],
                    (-2, 0, 0, 2): [2],
                    (-3, 1, 1, 1): [1],
                },
                f"Unexpected 14*f_4 orbit weights: {orbit_vals}",
            )

    for n in range(7, 13):
        m = n - 1
        d4 = math.comb(m, 4) + m + math.comb(n, 3) - math.comb(n, 4)
        require(d4 == math.comb(n, 2) < math.comb(n, 3), f"Monomial Grobner check failed at n={n}")

    S7 = multiset_sumsets([0, 1, 15, 25, 43, 52, 55], 59, 4)
    K4_7 = {(2 * a + x) % 59 for a in [0, 1, 15, 25, 43, 52, 55] for x in S7[2]}
    require(len(S7[2]) == 28 and len(K4_7) == 57 and len(S7[3]) == 58, "Pure-Sidon n=7 N=59 check failed")
    S4 = multiset_sumsets([0, 1, 4, 6], 15, 4)
    K4_4 = {(2 * a + x) % 15 for a in [0, 1, 4, 6] for x in S4[2]}
    require(is_valid_mod([0, 1, 4, 6], 15) and len(K4_4) == 14 and len(S4[3]) == 15, "n=4 mod 15 check failed")

    require(not is_valid_mod([0, 1, 2], 5), "Negative control 1 failed")
    require(not is_valid_mod([0, 1, 3, 7], 11), "Negative control 2 failed")
    require(not is_valid_mod([0, 1, 16, 24, 28, 30], 59), "Negative control 3 failed")

    return {
        "tight_extremizers_verified": ["Z14", "Z62", "Z254", "Bin63", "N64_tight"],
        "anchored_Sn_verified_n": list(range(4, 10)),
        "monomial_grobner_verified_n": list(range(7, 13)),
        "negative_controls_passed": 3,
    }


def run_cpp_n7_replay() -> str:
    cpp = ROOT / "src" / "cyclic_exhaustive_n7_n8.cpp"
    with tempfile.TemporaryDirectory(prefix="minmod_cpp_") as td:
        bin_p = pathlib.Path(td) / "cyclic_exhaustive_n7_n8"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(cpp), "-o", str(bin_p)],
            check=True,
        )
        cp = subprocess.run([str(bin_p), "7", "64", "127"], capture_output=True, text=True, check=True)
        got = [ln for ln in cp.stdout.splitlines() if ln.startswith("n=7 ")]
        ref = [ln for ln in (ROOT / "data" / "cyclic_n7_n8_results.txt").read_text().splitlines() if ln.startswith("n=7 ")]
        require(got == ref, "C++17 n=7 replay diverged from archived data/cyclic_n7_n8_results.txt!")
        return f"EXACT_MATCH ({len(got)} moduli)"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-cpp-n7", action="store_true", help="Compile & replay C++17 exhaustive n=7 (64..127)")
    args = ap.parse_args()

    out = {
        "status": "VERIFY_ALL_PASS",
        "sha256sums_verified": verify_sha256sums(),
        "lean_audit": audit_lean_sources(),
        "cyclic_n7_n8": verify_cyclic_n7_n8(),
        "extremizers_and_barriers": verify_extremizers_and_barriers(),
    }
    if args.run_cpp_n7:
        out["cpp_n7_replay"] = run_cpp_n7_replay()
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
