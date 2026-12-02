# `min-modulus-lean-certs`

**Machine-Checked Lean 4 Reduction, Unconditional Resolution (`n <= 6`), Exhaustive Cyclic Certification (`n <= 8`), Tight Extremizers (`Z_14, Z_62, Z_254`), and Structural Barriers for Fonollosa's Conjecture 1**

- **Author:** Christopher Hamilton (`christopherhamiltonresearch@gmail.com`), Independent Researcher
- **Target Problem:** Fonollosa's Unique Multiset-Sum Minimum-Modulus Conjecture (`arXiv:2607.08366`, Conjecture 1; Google DeepMind `FormalConjectures` `Arxiv.«2607.08366».min_modulus`)
- **Manuscript PDF:** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex))
- **Overview & Portfolio:** https://hamiltoneyeinc.github.io/

---

## Abstract

Fonollosa's unique multiset-sum minimum-modulus conjecture (`arXiv:2607.08366`, Conjecture 1) asserts that if an $n$-element subset $A \subset \mathbb{Z}/N\mathbb{Z}$ ($n \ge 2$) admits no nontrivial $n$-element multiset drawn from $A$ with sum congruent to $\sum_{a \in A} a \pmod N$, then $N \ge 2^n - 2^{\lfloor \log_2 n \rfloor}$. General $n \ge 9$ remains **open**. This `v1.1.0` archive provides a **9,255-line** standalone Lean 4 (`v4.33.1`, Mathlib) library (133 audited declarations including 31 primary theorems, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) resolving Conjecture 1 unconditionally for $n \le 6$ (no finite enumeration at $n=6$), proving top-layer growth $|K_{n-1}| \ge |S_{n-2}|$ for all $n \ge 3$ via elementary Sidon–Vosper, proving the doubling-injective bound $N \ge 2^{n-1} + 2n - 2$ for all $n \ge 4$, reducing 100% of Conjecture 1 to small-modulus middle layers ($n \ge 7$, $4 \le j \le n-2$, $N \le 2^n - 1$) and to $j = 4$ alone for $n \le 8$, **and** kernel-certifying all three tight extremizers ($Z_{14}, Z_{62}, Z_{254}$ — validity, non-translate doubling, and exact layer tightness $|K_j| = |S_{j-1}|$), `Bin63`, `N64_tight`, upper-bound witnesses at $(7, 124)$ and $(8, 248)$, and both barrier fixtures directly in Lean 4. Paired with clean-room C++17 exhaustive verification across all 192 cyclic moduli for $n \in [7, 8]$ (bit-for-bit verified for both $n=7$ and $n=8$: 20 + 36 = 56 normalized terminal sets, $N_{\min}(7) = 124$, $N_{\min}(8) = 248$, affine rigidity), this closes Conjecture 1 through $n \le 8$.

---

## Scope & Exact Verification Tiers (Honesty Boundary)

Fonollosa's Conjecture 1 for general $n \ge 9$ remains **open**. Every contribution is separated by exact verification tier:

| Result | Scope | Proof / Verification Tier | Exact Lean / Verifier Artifact |
|---|---|---|---|
| **Unconditional Conjecture 1 (`n <= 6`)** | All `2 <= n <= 6`, `0 < N < minModulus n` | **Pure Lean 4 (`v4.33.1`) kernel proof** (zero finite enumeration at `n = 6`) | `Lane1.RootOfMLG.min_modulus_uncond_le_6` |
| **Unconditional Top-Layer Growth (`j = n - 1`)** | All `n >= 3`, doubling-injective valid `A` (`0 in A`): `|K_{n-1}| >= |S_{n-2}|` | **Pure Lean 4 kernel proof** (self-contained Sidon–Vosper + missing-residue case) | `Lane1.RootOfMLG.mlg_last` |
| **Unconditional All-`n` Lower Bound (`n >= 4`)** | All `n >= 4`, doubling-injective valid `A` (`0 in A`): `N >= 2^(n-1) + 2n - 2` (sharp at `n = 4`: 14) | **Pure Lean 4 kernel proof** | `MinModulusCerts.Extra.lower_bound_two_pow_add_linear` |
| **Complete Reduction of Conjecture 1** | Reduces 100% of Conjecture 1 to small-modulus middle layers (`n >= 7`, `4 <= j <= n - 2`, `N <= 2^n - 1`); odd & balanced-even cases to lower half `4 <= j <= ceil(n/2)`; all `n <= 8` to `j = 4` alone | **Pure Lean 4 kernel proof** | `root_of_MLG_small_middle`, `odd_of_MLG_half_small`, `bal_no_anti_of_MLG_half_small`, `min_modulus_le_8_of_j4` |
| **Odd-Doubling Lift & Subset-Sum Cardinality** | Odd `M`: valid `X` (`0 in X`) lifts to valid `(#X + 1)`-set mod `2M`; `|Sigma(A \ {0})| = 2^(n-1)` | **Pure Lean 4 kernel proof** | `isValidMod_oddDouble`, `card_SigmaB`, `valid_Z14`, `valid_Z62` |
| **Resolution of `n = 7, 8` & Affine Rigidity** | All 192 cyclic moduli (`n = 7`: `64..127`, 20 terminal sets; `n = 8`: `128..255`, 36 terminal sets); confirms `MLG_j4_le_8` (0 violations), `N_min(7) = 124`, `N_min(8) = 248`, and affine rigidity across all 56 sets | **Lean 4 reduction (`min_modulus_le_8_of_j4`) + clean-room C++17 exhaustive search (100% bit-for-bit matched on all 192 moduli) + independent Python DP verifier** | `src/cyclic_exhaustive_n7_n8.cpp`, `data/cyclic_n7_n8_results.txt`, `verify_all.py` |
| **Tight Non-Sidon-`2A` Extremizers (`Z_14, Z_62, Z_254`) & Upper Bounds (`n=7,8`)** | Exact validity (`isValidMod_of_checkValidMod`), non-translate doubling (`2A ≠ A + t`), exact layer tightness `|K_j| = |S_{j-1}|` for `Z_14, Z_62, Z_254`; `Bin63`, `N64_tight`, and constructive `N_min(7) ≤ 124`, `N_min(8) ≤ 248` | **Pure Lean 4 kernel proof (`v1.1.0`)** | `MinModulusCerts.ExtremizersAndBarriers` (`valid_Z254`, `Z*_layer_tightness`, `exists_isValidMod_124_n7`, `exists_isValidMod_248_n8`) |
| **Structural Theorems & Four Barriers** | Complement-defect identity, `j = n - 2` small-complement theorem, two-layer surplus bridge, and four structural barriers (Barrier 1 Erdős–Moser witness & Barrier 4 anchored `|S_n|` cards now kernel-proved in Lean 4; support-limited cutting-plane LP values disclosed as numerical observations) | **Pure Lean 4 kernel proof (`v1.1.0`) + manuscript & Python fixtures** | `barrier1_erdos_moser_non_monotone`, `barrier4_anchored_Sn_cards`, `paper/main.pdf`, `verify_all.py` |

All Lean 4 proofs (9,255 lines total across 7 Lean files) compile cleanly under Lean `v4.33.1` + Mathlib `v4.33.1` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`/`bv_decide`**, **zero warnings**, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

---

## Quick Verification

### 1. Zero-Dependency Offline Audit (~1 second, safe under `-O`)
```bash
python3 -O -B verify_all.py
```
To also recompile and live-replay the C++17 exhaustive cyclic search for `n = 7` (`64..127`, ~8 seconds):
```bash
python3 -O -B verify_all.py --run-cpp-n7
```
To independently verify `SHA256SUMS`:
```bash
sha256sum -c --strict SHA256SUMS
```

### 2. Standalone Lean 4 Kernel Build (`lean/` — Mathlib `v4.33.1`)
```bash
cd lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```
Expected `AxiomAudit.lean` output: all 133 audited declarations (31 primary theorems) depend strictly on `[propext, Classical.choice, Quot.sound]` (or a subset).

---

## Citation (BibTeX)

```bibtex
@misc{hamilton2026minmodulus,
  author       = {Hamilton, Christopher},
  title        = {Machine-Checked Reduction, Unconditional Resolution ($n \le 6$), Exhaustive Certification ($n \le 8$), and Structural Barriers for Fonollosa's Unique Multiset-Sum Conjecture},
  year         = {2026},
  version      = {1.0.0},
  howpublished = {\url{https://github.com/hamiltoneyeinc/min-modulus-lean-certs}}
}
```

---

## Licensing & Attribution

- **Code, Lean 4 proofs, and verifiers:** MIT License (`LICENSE`).
- **Manuscript, tables, and documentation:** CC-BY-4.0 (`LICENSE-DATA`).
- **Third-party problem definitions (`lean/MinModulusCerts/Defs.lean`):** Adapted verbatim from Google DeepMind's `FormalConjectures` under the Apache License 2.0 (full license text bundled in `LICENSE-APACHE-2.0`; attribution in `NOTICE`).
