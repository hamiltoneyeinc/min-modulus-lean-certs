# `min-modulus-lean-certs`

**Machine-Checked Lean 4 Reduction, Unconditional Resolution (`n <= 6`), Exhaustive Cyclic Certification (`n <= 8`), Tight Extremizers (`Z_14, Z_62, Z_254`), and Structural Barriers for Fonollosa's Conjecture 1**

- **Author:** Christopher Hamilton (`christopherhamiltonresearch@gmail.com`), Independent Researcher
- **Target Problem:** Fonollosa's Unique Multiset-Sum Minimum-Modulus Conjecture (`arXiv:2607.08366`, Conjecture 1; Google DeepMind `FormalConjectures` `Arxiv.«2607.08366».min_modulus`)
- **Manuscript PDF:** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex))
- **Overview & Portfolio:** https://hamiltoneyeinc.github.io/

---

## Abstract

Fonollosa's unique multiset-sum minimum-modulus conjecture (`arXiv:2607.08366`, Conjecture 1) asserts that if an $n$-element subset $A \subset \mathbb{Z}/N\mathbb{Z}$ ($n \ge 2$) admits no nontrivial $n$-element multiset drawn from $A$ with sum congruent to $\sum_{a \in A} a \pmod N$, then $N \ge 2^n - 2^{\lfloor \log_2 n \rfloor}$. General $n \ge 9$ remains **open**. This archive provides an 8,830-line standalone Lean 4 (`v4.33.1`, Mathlib) library (15 audited theorems, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) resolving Conjecture 1 unconditionally for $n \le 6$ (no finite enumeration at $n=6$), proving top-layer growth $|K_{n-1}| \ge |S_{n-2}|$ for all $n \ge 3$ via elementary Sidon–Vosper, proving the doubling-injective bound $N \ge 2^{n-1} + 2n - 2$ for all $n \ge 4$, and reducing 100% of Conjecture 1 to small-modulus middle layers ($n \ge 7$, $4 \le j \le n-2$, $N \le 2^n - 1$) and to $j = 4$ alone for $n \le 8$. Paired with clean-room C++17 exhaustive verification across all 192 cyclic moduli for $n \in [7, 8]$ (bit-for-bit verified for both $n=7$ and $n=8$: 20 + 36 = 56 normalized terminal sets, $N_{\min}(7) = 124$, $N_{\min}(8) = 248$, affine rigidity), this closes Conjecture 1 through $n \le 8$. We also document tight non-Sidon-$2A$ extremizers ($Z_{14}, Z_{62}, Z_{254}$), a $j = n - 2$ small-complement theorem, and four structural proof barriers.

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
| **Tight Non-Sidon-`2A` Extremizers (`Z_14, Z_62, Z_254`)** | Attain exact equality `|K_j| = |S_{j-1}|` at every layer `2 <= j <= n - 1` despite `2A` being neither a translate of `A` nor Sidon | **Lean 4 (`valid_Z14`, `valid_Z62`) + exact Python layer verifier (`Z_254`)** | `MinModulusCerts.Extra.valid_Z62`, `verify_all.py` |
| **Structural Theorems & Four Barriers** | Complement-defect identity, `j = n - 2` small-complement theorem, two-layer surplus bridge, and four structural barriers (with exact verified fixtures for `S_n`, `14*f_4`, degree-4 counting, and pure-Sidon boundary; support-limited cutting-plane LP values disclosed as numerical observations) | **Pen-and-paper proofs in manuscript + exact Python fixture checks** | `paper/main.pdf`, `verify_all.py` |

All Lean 4 proofs (8,830 lines total) compile cleanly under Lean `v4.33.1` + Mathlib `v4.33.1` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`/`bv_decide`**, **zero warnings**, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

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
Expected `AxiomAudit.lean` output: all 15 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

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
