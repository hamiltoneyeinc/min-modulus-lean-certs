# Verification & Audit Ledger — `min-modulus-lean-certs`

## 1. Lean 4 Kernel Audit (`v4.33.1`, Mathlib `v4.33.1`)
- Built cleanly via standalone `lake build` against pinned Mathlib `v4.33.1` (`rev 0df444a360eaa60ab8c11dca51a86af692955474`).
- `0` errors, `0` warnings, `0` occurrences of `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom` declarations.
- `lake env lean AxiomAudit.lean` verified that all 15 exported theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- Exact statement correspondence: `Arxiv.«2607.08366».IsValidMod` and `Arxiv.«2607.08366».minModulus` match Google DeepMind's `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` verbatim.

## 2. Exhaustive Cyclic Certification Audit ($n \in \{7, 8\}$)
- Clean-room C++17 solver (`src/cyclic_exhaustive_n7_n8.cpp`, compiled with `g++ -std=c++17 -O3 -Wall -Wextra -Werror`) independently reproduced every prefix count, terminal set, and layer gap across all 64 moduli for $n = 7$ ($64 \le N \le 127$) and all 128 moduli for $n = 8$ ($128 \le N \le 255$).
- Independent Python multiset-sum DP checker (`verify_all.py`) re-verified all 56 normalized terminal valid sets (`N = 124: 10, 126: 4, 127: 6` for $n=7$; `N = 248: 12, 252: 6, 254: 14, 255: 4` for $n=8$), all 10 `MLG_j4_le_8` premise witnesses (6 at $N=127$, 4 at $N=255$, all attaining exact equality $|K_4| = |S_3|$), and exact affine-orbit collapse.
- Negative tamper controls confirm `verify_all.py` rejects invalid sets (`{0,1,2} mod 5`, `{0,1,3,7} mod 11`, `Z62 mod 60`).

## 3. Explicit Non-Claims
- Fonollosa's Conjecture 1 remains **open** for $n \ge 9$.
- Exhaustive verification for $n \in \{7, 8\}$ is a C++17 + Python computation paired with Lean's `min_modulus_le_8_of_j4`, distinct from the pure Lean 4 kernel proof of `min_modulus_uncond_le_6` ($n \le 6$).
- Structural theorems in Sections 5–6 of `paper/main.pdf` (cubic defect identity, unit-orbit rigidity, set-pairs overlap bound, two-layer surplus closure, and structural barriers) are proved in prose and checked on finite fixtures rather than formalized in Lean 4, except for `lower_bound_two_pow_add_linear`, `valid_Z14`, and `valid_Z62` which are kernel-checked in Lean 4.
