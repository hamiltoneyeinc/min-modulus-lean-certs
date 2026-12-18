# Machine-Checked Reduction, Unconditional Resolution for $n \le 6$, Exhaustive Certification for $n \le 8$, and Structural Barriers for Fonollosa's Unique Multiset-Sum Conjecture

**Author:** Christopher Hamilton (Independent Researcher, ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Target Problem:** Fonollosa's Unique Multiset-Sum Minimum-Modulus Conjecture (`arXiv:2607.08366`, Conjecture 1; Google DeepMind `FormalConjectures` `Arxiv.«2607.08366».min_modulus`)  
**Zenodo DOI (`v1.2.0`):** [`10.5281/zenodo.25334626`](https://doi.org/10.5281/zenodo.25334626) (Concept DOI: [`10.5281/zenodo.24685637`](https://doi.org/10.5281/zenodo.24685637); previous `v1.1.0`: [`10.5281/zenodo.24755018`](https://doi.org/10.5281/zenodo.24755018))  
**Preprint PDF (20 pages, v1.2.0):** [`paper/main.pdf`](paper/main.pdf) (SHA-256 `37ef1b3dc95d1d9389f1282158d7c609038aad6a44d211baea0a48b4e6d449e7`; [LaTeX source](paper/main.tex), [bibliography](paper/references.bib), [figure script](paper/make_figures.py))  
**Audit Ledger:** [`AUDIT.md`](AUDIT.md)

## Abstract

Let A be a set of n >= 2 residues modulo N. Call A valid if the all-ones multiset is the only n-element multiset drawn from A whose sum is sum_{a in A} a modulo N. Fonollosa conjectured that every valid set needs N >= 2^n - 2^{floor(log_2 n)}, a bound that his recursive construction attains. The conjecture is open for n >= 9. We prove it for n <= 6 in Lean 4 without enumerating 6-element sets, and we reduce it, also in Lean, to one family of inequalities |K_j| >= |S_{j-1}| between multiset-sum layers on moduli N <= 2^n - 1. For n <= 8 the reduction needs only the layer j = 4. An exhaustive cyclic search over all 192 moduli with n in {7, 8} finds no violation of that layer and gives N_min(7) = 124 and N_min(8) = 248. Lean also proves the top-layer inequality for doubling-injective valid sets with n >= 3 and the bound N >= 2^{n-1} + 2n - 2 for doubling-injective valid sets with n >= 4. The sets Z_{14}, Z_{62} and Z_{254} attain equality at every layer although 2A is neither a translate of A nor a Sidon set, so a general proof cannot rely on Sidon structure of 2A. We add a complement-defect identity and four barriers to natural proof strategies. The Lean package has 9,255 lines and 133 audited declarations, with no sorry and only the standard axioms.

## Scope of verification

Fonollosa's Conjecture 1 for general $n \ge 9$ remains **open**. Every contribution is separated by exact verification tier:

| Result | Scope | Proof / Verification Tier | Exact Lean / Verifier Artifact |
|---|---|---|---|
| **Unconditional Conjecture 1 (`n <= 6`)** | All `2 <= n <= 6`, `0 < N < minModulus n` | **Pure Lean 4 (`v4.33.1`) kernel proof** (zero finite enumeration at `n = 6`) | `min_modulus_uncond_le_6` in [`lean/MinModulusCerts/RootOfMLG.lean`](lean/MinModulusCerts/RootOfMLG.lean) |
| **Unconditional Top-Layer Growth (`j = n - 1`)** | All `n >= 3`, doubling-injective valid `A` (`0 in A`): `\|K_{n-1}\| >= \|S_{n-2}\|` | **Pure Lean 4 kernel proof** (Sidon–Vosper + missing-residue case) | `mlg_last` in [`lean/MinModulusCerts/RootOfMLG.lean`](lean/MinModulusCerts/RootOfMLG.lean) |
| **Unconditional All-`n` Lower Bound (`n >= 4`)** | All `n >= 4`, doubling-injective valid `A` (`0 in A`): `N >= 2^(n-1) + 2n - 2` (sharp at `n = 4`: `14`) | **Pure Lean 4 kernel proof** | `MinModulusCerts.Extra.lower_bound_two_pow_add_linear` |
| **Complete Reduction of Conjecture 1** | Reduces Conjecture 1 to small-modulus middle layers (`n >= 7`, `4 <= j <= n - 2`, `N <= 2^n - 1`); odd & balanced-even cases to `4 <= j <= ceil(n/2)`; all `n <= 8` to `j = 4` alone | **Pure Lean 4 kernel proof** | `root_of_MLG_small_middle`, `odd_of_MLG_half_small`, `bal_no_anti_of_MLG_half_small`, `min_modulus_le_8_of_j4` |
| **Odd-Doubling Lift & Subset-Sum Cardinality** | Odd `M`: valid `X` (`0 in X`) lifts to valid `(\|X\| + 1)`-set mod `2M`; `\|Sigma(A \ {0})\| = 2^(n-1)` | **Pure Lean 4 kernel proof** | `isValidMod_oddDouble`, `card_SigmaB`, `valid_Z14`, `valid_Z62` |
| **Resolution of `n = 7, 8` & Affine Rigidity** | All 192 cyclic moduli (`n = 7`: `64..127`, 20 canonical sets; `n = 8`: `128..255`, 36 canonical sets); `N_min(7) = 124`, `N_min(8) = 248`, 10 tight premise witnesses | **Lean 4 reduction + clean-room C++17 search (not formally verified) + Python re-check of reported sets/rows** | `min_modulus_le_8_of_j4`, `exists_isValidMod_124_n7`, `exists_isValidMod_248_n8`, [`src/cyclic_exhaustive_n7_n8.cpp`](src/cyclic_exhaustive_n7_n8.cpp), [`data/cyclic_n7_n8_results.txt`](data/cyclic_n7_n8_results.txt), [`verify_all.py`](verify_all.py) |
| **Tight Non-Sidon-`2A` Extremizers (`Z_14, Z_62, Z_254`)** | Validity, `2A != A + t`, exact layer tightness `\|K_j\| = \|S_{j-1}\|` in Lean; doubling injectivity and non-Sidon `2A` in Python | **Lean 4 kernel proof + Python check** | `MinModulusCerts.ExtremizersAndBarriers`, [`verify_all.py`](verify_all.py), [`paper/make_figures.py`](paper/make_figures.py) |
| **Doubling-Injective Minima (`n = 3..8`)** | `N_min^dbl(3..8) = (7, 14, 31, 62, 127, 254)` (corrects v1.1.0's `30` at `n=5` and `126` at `n=7`) | **Pen-and-paper proof + census + brute force (`n <= 5`)** | Proposition 6.1, [`paper/make_figures.py`](paper/make_figures.py) |
| **Structural Theorems & Four Barriers** | Complement-defect identity, `j = n - 2` small-complement theorem, surplus bridge, four barriers (`barrier1_erdos_moser_non_monotone`, `barrier4_anchored_Sn_cards` in Lean; bounded-support LP values numerical only) | **Pen-and-paper + Lean 4 fixtures + Python fixtures** | Section 5–6, [`verify_all.py`](verify_all.py) |

The standalone Lean 4 (`v4.33.1`, Mathlib `v4.33.1`, revision `0df444a3`) package in [`lean/`](lean/) totals **9,255 lines** across seven Lean files with **133 audited declarations** (31 primary theorems) in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt), zero `sorry`/`admit`/`native_decide`/`bv_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only (`singleton_descent_ex16` uses only `[propext, Quot.sound]`).

## Independent Verification & Manuscript Build (Python `3.10+`)

```bash
# 1. Zero-dependency offline audit (~1 s) and repository checksums
python3 -B verify_all.py
sha256sum -c --strict SHA256SUMS

# 2. Recompile and live-replay the C++17 n = 7 census (64..127, ~8 s) against data/
python3 -B verify_all.py --run-cpp-n7

# 3. Full C++17 n = 8 census replay (author-reported ~75 min on 2 cores)
g++ -std=c++17 -O3 -Wall -Wextra -Werror src/cyclic_exhaustive_n7_n8.cpp -o census
./census 8 128 255 > n8.txt
grep 'n=8 ' data/cyclic_n7_n8_results.txt | diff - n8.txt

# 4. Standalone Lean 4 kernel build and axiom audit (Mathlib v4.33.1)
(cd lean && lake exe cache get && lake build && lake env lean AxiomAudit.lean)

# 5. Pure vector figures (requires matplotlib with Liberation Sans and DejaVu Sans) and deterministic PDF
python3 paper/make_figures.py
(cd paper && export SOURCE_DATE_EPOCH=1797465600 && make)
```

## Release History

- **v1.2.0** (2026-12-17, `10.5281/zenodo.25334626`): Revises the presentation of `paper/main.pdf` (20 pages, two pure vector figures via `paper/make_figures.py` validating all 56 census sets, 10 premise witnesses, Table 5 fixtures, brute-force `n <= 5` minima, and selected archived census prefix checks against Python constants matching `paper/main.tex`), adds Proposition 6.1 and Remarks 4.2 and 5.2 (correcting v1.1.0's doubling-injective minima `30 -> 31` at `n = 5` and `126 -> 127` at `n = 7`), documents all 133 audited Lean 4 declarations (31 primary theorems), and records every correction in Table 9 while preserving all v1.1.0 Lean sources, C++ code, census data, and `verify_all.py` byte-for-byte.
- **v1.1.0** (2026-11-30, `10.5281/zenodo.24755018`): Added `lean/MinModulusCerts/ExtremizersAndBarriers.lean` (16 primary theorems).
- **v1.0.0** (2026-11-30): First release with 15 audited primary theorems and the `n in {7, 8}` cyclic census.

## Licensing & Contact

- **Code, Lean 4 proofs, C++17 search, Python verifiers, and figure script:** MIT License ([`LICENSE`](LICENSE)).
- **Manuscript, figures, census tables (`data/`), and audit documentation (`AUDIT.md`):** CC-BY-4.0 ([`LICENSE-DATA`](LICENSE-DATA)).
- **Third-party problem definitions (`lean/MinModulusCerts/Defs.lean`):** Adapted verbatim from Google DeepMind's `FormalConjectures` under Apache-2.0 ([`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0); attribution in [`NOTICE`](NOTICE)); Mathlib is also distributed under Apache-2.0.
- **Contact:** Christopher Hamilton (`christopherhamiltonresearch@gmail.com`).

## Citation (BibTeX)

```bibtex
@software{hamilton2026minmodulus,
  author  = {Hamilton, Christopher},
  title   = {Machine-Checked Reduction, Unconditional Resolution for {$n \le 6$}, Exhaustive Certification for {$n \le 8$}, and Structural Barriers for {Fonollosa}'s Unique Multiset-Sum Conjecture},
  year    = {2026},
  version = {1.2.0},
  doi     = {10.5281/zenodo.25334626},
  url     = {https://github.com/hamiltoneyeinc/min-modulus-lean-certs}
}
```
