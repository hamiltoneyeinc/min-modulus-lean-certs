import MinModulusCerts.Defs

/-!
# Standalone Extra Lean 4 Theorems for Fonollosa Conjecture 1 (`Arxiv.«2607.08366»`)

1. `card_SigmaB_extra`: For any valid `A : Finset (ZMod N)` with `0 ∈ A`, the subset-sum image
   `SigmaB A = (A.erase 0).powerset.image (fun T => ∑ b ∈ T, b)` has cardinality `2 ^ (#A - 1)`.
2. `lower_bound_two_pow_add_linear`: Unconditional `∀ n ≥ 4` lower bound! For EVERY `n ≥ 4`,
   EVERY modulus `N > 0`, and EVERY doubling-injective valid `n`-set `A ⊆ ZMod N` with `0 ∈ A`,
   `2 ^ (n - 1) + 2 * n - 2 ≤ N` (sharp at `n = 4`, giving `N ≥ 14`).
   Proved via the three pairwise-disjoint subsets of `ZMod N`:
     - `SigmaB A` (size `2 ^ (n - 1)`),
     - `{2 * b | b ∈ A \ {0}}` (size `n - 1`),
     - `{(∑ b ∈ A \ {0}, b) - 2 * b | b ∈ A \ {0}}` (size `n - 1`).
3. `valid_Z14` & `valid_Z62`: Direct kernel-checked validity of `Z14 = {0, 1, 4, 6} ⊂ ZMod 14`
   and `Z62 = {0, 1, 16, 24, 28, 30} ⊂ ZMod 62` (the second exact tight extremizer family).

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace MinModulusCerts.Extra

open Finset Arxiv.«2607.08366»

/-- All subsets of `B = A.erase 0` have distinct sums in `ZMod N`. -/
lemma sum_injOn_powerset_erase_zero {N : ℕ} {A : Finset (ZMod N)}
    (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A) :
    Set.InjOn (fun T : Finset (ZMod N) => ∑ b ∈ T, b) (A.erase 0).powerset := by
  classical
  intro U hU V hV hUV
  rw [mem_coe, mem_powerset] at hU hV
  -- WLOG `#V ≤ #U`; otherwise swap.
  suffices hle : ∀ U' V' : Finset (ZMod N),
      U' ⊆ A.erase 0 → V' ⊆ A.erase 0 →
      (∑ b ∈ U', b) = (∑ b ∈ V', b) → #V' ≤ #U' → U' = V' by
    rcases le_total #V #U with h | h
    · exact hle U V hU hV hUV h
    · exact (hle V U hV hU hUV.symm h).symm
  intro U' V' hU' hV' hsum hcard
  -- Replace U' in A by V' plus (#U' - #V') copies of 0.
  let m : ZMod N → ℕ := fun a =>
    if a = 0 then 1 + (#U' - #V')
    else 1 - (if a ∈ U' then 1 else 0) + (if a ∈ V' then 1 else 0)
  have h0U' : (0 : ZMod N) ∉ U' := fun h => (mem_erase.mp (hU' h)).1 rfl
  have h0V' : (0 : ZMod N) ∉ V' := fun h => (mem_erase.mp (hV' h)).1 rfl
  have hU'A : U' ⊆ A := hU'.trans (erase_subset _ _)
  have hV'A : V' ⊆ A := hV'.trans (erase_subset _ _)
  have hmsize : ∑ a ∈ A, m a = #A := by
    have hsplit := Finset.add_sum_erase A m h0
    have hrest : ∑ a ∈ A.erase 0, m a = #(A.erase 0) - #U' + #V' := by
      have h1 : ∀ a ∈ A.erase 0,
          m a + (if a ∈ U' then 1 else 0) = 1 + (if a ∈ V' then 1 else 0) := by
        intro a ha
        have ha0 : a ≠ 0 := (mem_erase.mp ha).1
        simp only [m, ha0, ite_false]
        split_ifs <;> omega
      have hsum1 := Finset.sum_congr rfl h1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum1
      have hsumU : (∑ a ∈ A.erase 0, if a ∈ U' then (1 : ℕ) else 0) = #U' := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU']
        simp
      have hsumV : (∑ a ∈ A.erase 0, if a ∈ V' then (1 : ℕ) else 0) = #V' := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hV']
        simp
      have hsumOne : (∑ _a ∈ A.erase 0, (1 : ℕ)) = #(A.erase 0) := by simp
      rw [hsumU, hsumV, hsumOne] at hsum1
      have hUle : #U' ≤ #(A.erase 0) := card_le_card hU'
      omega
    have hm0 : m 0 = 1 + (#U' - #V') := by simp [m]
    have hcard_erase : #(A.erase 0) + 1 = #A := by
      rw [card_erase_of_mem h0]
      have : 1 ≤ #A := Finset.one_le_card.mpr ⟨0, h0⟩
      omega
    have hUle : #U' ≤ #(A.erase 0) := card_le_card hU'
    omega
  have hmsum : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    have h1 : ∀ a ∈ A, (m a : ZMod N) * a + (if a ∈ U' then a else 0) =
        a + (if a ∈ V' then a else 0) := by
      intro a ha
      by_cases ha0 : a = 0
      · subst ha0; simp [h0U', h0V']
      · simp only [m, ha0, ite_false]
        by_cases hiu : a ∈ U' <;> by_cases hiv : a ∈ V' <;> simp [hiu, hiv]
        ring
    have hsum1 := Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum1
    have hUeq : (∑ a ∈ A, if a ∈ U' then a else 0) = ∑ a ∈ U', a := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU'A]
    have hVeq : (∑ a ∈ A, if a ∈ V' then a else 0) = ∑ a ∈ V', a := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hV'A]
    rw [hUeq, hVeq, hsum] at hsum1
    exact add_right_cancel hsum1
  have hall := hA m hmsize hmsum
  ext a
  constructor
  · intro haU
    by_contra haV
    have ha0 : a ≠ 0 := fun h => h0U' (h ▸ haU)
    have hma := hall a (hU'A haU)
    simp only [m, ha0, ite_false, haU, ite_true, haV] at hma
    omega
  · intro haV
    by_contra haU
    have ha0 : a ≠ 0 := fun h => h0V' (h ▸ haV)
    have hma := hall a (hV'A haV)
    simp only [m, ha0, ite_false, haU, haV, ite_true] at hma
    omega

/-- The subset sums `SigmaB A` of `A \ {0}` have exact size `2 ^ (#A - 1)`. -/
def SigmaB {N : ℕ} (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A.erase 0).powerset.image (fun T => ∑ b ∈ T, b)

theorem card_SigmaB_extra {N : ℕ} {A : Finset (ZMod N)}
    (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A) :
    #(SigmaB A) = 2 ^ (#A - 1) := by
  unfold SigmaB
  rw [card_image_of_injOn (sum_injOn_powerset_erase_zero h0 hA), card_powerset,
    card_erase_of_mem h0]

/-- Key collision-avoidance lemma 1: for doubling-injective valid `A ∋ 0`,
no `2 * b` (`b ∈ A \ {0}`) lies in `SigmaB A`. -/
lemma two_mul_notMem_SigmaB {N : ℕ} {A : Finset (ZMod N)}
    (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A)
    (h2inj : ∀ x ∈ A, ∀ y ∈ A, (2 : ZMod N) * x = (2 : ZMod N) * y → x = y)
    {b : ZMod N} (hb : b ∈ A.erase 0) :
    (2 : ZMod N) * b ∉ SigmaB A := by
  classical
  intro hmem
  unfold SigmaB at hmem
  rcases mem_image.mp hmem with ⟨T, hTpow, hTsum⟩
  have hT : T ⊆ A.erase 0 := mem_powerset.mp hTpow
  have hTA : T ⊆ A := hT.trans (erase_subset _ _)
  have h0T : (0 : ZMod N) ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
  have hbA : b ∈ A := (mem_erase.mp hb).2
  have hb0 : b ≠ 0 := (mem_erase.mp hb).1
  -- Case split on `#T`:
  -- If `#T = 0`: `2 * b = 0 = 2 * 0`, contradicting `h2inj` since `b ≠ 0`.
  -- If `#T = 1`, `T = {c}`: replace `{0, c}` by `{b, b}` (same size 2, sum `2*b = 0 + c`).
  -- If `#T ≥ 2`: replace `T` by `{b, b}` plus `(#T - 2)` copies of `0` (same size `#T`).
  by_cases hT0 : #T = 0
  · have hTeq : T = ∅ := card_eq_zero.mp hT0
    subst hTeq
    simp only [sum_empty] at hTsum
    have := h2inj b hbA 0 h0 (by simpa using hTsum.symm)
    exact hb0 this
  · by_cases hT1 : #T = 1
    · rcases card_eq_one.mp hT1 with ⟨c, rfl⟩
      have hc : c ∈ A.erase 0 := hT (mem_singleton_self c)
      have hcA : c ∈ A := (mem_erase.mp hc).2
      have hc0 : c ≠ 0 := (mem_erase.mp hc).1
      simp only [sum_singleton] at hTsum
      -- m = all-ones + 2*e_b - e_c - e_0
      let m : ZMod N → ℕ := fun a =>
        (if a = 0 then 0 else 1) - (if a = c then 1 else 0) + (if a = b then 2 else 0)
      have hmsize : ∑ a ∈ A, m a = #A := by
        have h1 : ∀ a ∈ A, m a + (if a = 0 then 1 else 0) + (if a = c then 1 else 0) =
            1 + (if a = b then 2 else 0) := by
          intro a _
          simp only [m]
          by_cases ha0 : a = 0
          · subst ha0
            simp only [ite_true, hc0.symm, hb0.symm, ite_false]
          · simp only [ha0, ite_false]
            split_ifs <;> omega
        have hs := Finset.sum_congr rfl h1
        have hlhs : (∑ a ∈ A, (m a + (if a = 0 then 1 else 0) + (if a = c then 1 else 0))) =
            (∑ a ∈ A, m a) + 1 + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq', if_pos h0, Finset.sum_ite_eq', if_pos hcA]
        have hrhs : (∑ a ∈ A, (1 + (if a = b then 2 else 0))) = #A + 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_eq', if_pos hbA]
        rw [hlhs, hrhs] at hs
        omega
      have hmsum : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
        have h1 : ∀ a ∈ A, (m a : ZMod N) * a + (if a = c then a else 0) =
            a + (if a = b then (2 : ZMod N) * a else 0) := by
          intro a _
          by_cases ha0 : a = 0
          · subst ha0; simp [m, hc0.symm, hb0.symm]
          · by_cases hac : a = c <;> by_cases hab : a = b
            · subst hac; subst hab; simp [m, ha0]; ring
            · subst hac; simp [m, ha0, hab]
            · subst hab; simp [m, ha0, hac]; ring
            · simp [m, ha0, hac, hab]
        have hs := Finset.sum_congr rfl h1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
        simp only [Finset.sum_ite_eq', hcA, ite_true, hbA] at hs
        rw [← hTsum] at hs
        exact add_right_cancel hs
      have hm0 := hA m hmsize hmsum 0 h0
      simp [m, hc0.symm, hb0.symm] at hm0
    · have hTge2 : 2 ≤ #T := by omega
      -- Replace T by {b, b} + (#T - 2) copies of 0.
      let m : ZMod N → ℕ := fun a =>
        if a = 0 then 1 + (#T - 2)
        else 1 - (if a ∈ T then 1 else 0) + (if a = b then 2 else 0)
      have hmsize : ∑ a ∈ A, m a = #A := by
        have hsplit := Finset.add_sum_erase A m h0
        have hrest : ∑ a ∈ A.erase 0, m a = #(A.erase 0) - #T + 2 := by
          have h1 : ∀ a ∈ A.erase 0,
              m a + (if a ∈ T then 1 else 0) = 1 + (if a = b then 2 else 0) := by
            intro a ha
            have ha0 : a ≠ 0 := (mem_erase.mp ha).1
            simp only [m, ha0, ite_false]
            split_ifs <;> omega
          have hs := Finset.sum_congr rfl h1
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
          have hsumT : (∑ a ∈ A.erase 0, if a ∈ T then (1 : ℕ) else 0) = #T := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
            simp
          have hsumB : (∑ a ∈ A.erase 0, if a = b then (2 : ℕ) else 0) = 2 := by
            simp [hb]
          have hsumOne : (∑ _a ∈ A.erase 0, (1 : ℕ)) = #(A.erase 0) := by simp
          rw [hsumT, hsumB, hsumOne] at hs
          have hTle : #T ≤ #(A.erase 0) := card_le_card hT
          omega
        have hm0 : m 0 = 1 + (#T - 2) := by simp [m]
        have hcard_erase : #(A.erase 0) + 1 = #A := by
          rw [card_erase_of_mem h0]
          have : 1 ≤ #A := Finset.one_le_card.mpr ⟨0, h0⟩
          omega
        have hTle : #T ≤ #(A.erase 0) := card_le_card hT
        omega
      have hmsum : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
        have h1 : ∀ a ∈ A, (m a : ZMod N) * a + (if a ∈ T then a else 0) =
            a + (if a = b then (2 : ZMod N) * a else 0) := by
          intro a _
          by_cases ha0 : a = 0
          · subst ha0; simp [h0T, hb0.symm]
          · simp only [m, ha0, ite_false]
            by_cases hit : a ∈ T <;> by_cases hab : a = b
            · subst hab; simp [hit]; ring
            · simp [hit, hab]
            · subst hab; simp [hit]; ring
            · simp [hit, hab]
        have hs := Finset.sum_congr rfl h1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
        have hTeq : (∑ a ∈ A, if a ∈ T then a else 0) = ∑ a ∈ T, a := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTA]
        rw [hTeq, Finset.sum_ite_eq', if_pos hbA, hTsum] at hs
        exact add_right_cancel hs
      have hmb := hA m hmsize hmsum b hbA
      simp only [m, hb0, ite_false] at hmb
      split_ifs at hmb <;> omega

/-- Complement symmetry of `SigmaB A`: `p - x ∈ SigmaB A ↔ x ∈ SigmaB A` where `p = ∑ b ∈ A \ {0}, b`. -/
lemma sub_mem_SigmaB_iff {N : ℕ} {A : Finset (ZMod N)} (x : ZMod N) :
    (∑ b ∈ A.erase 0, b) - x ∈ SigmaB A ↔ x ∈ SigmaB A := by
  classical
  set B := A.erase 0
  have hcomp : ∀ T ⊆ B, (∑ b ∈ B \ T, b) = (∑ b ∈ B, b) - ∑ b ∈ T, b := by
    intro T hT
    have := Finset.sum_sdiff hT (f := fun b : ZMod N => b)
    exact eq_sub_of_add_eq this
  constructor
  · intro hx
    unfold SigmaB at hx ⊢
    rcases mem_image.mp hx with ⟨T, hTpow, hTsum⟩
    have hT : T ⊆ B := mem_powerset.mp hTpow
    refine mem_image.mpr ⟨B \ T, mem_powerset.mpr sdiff_subset, ?_⟩
    rw [hcomp T hT, hTsum]
    ring
  · intro hx
    unfold SigmaB at hx ⊢
    rcases mem_image.mp hx with ⟨T, hTpow, hTsum⟩
    have hT : T ⊆ B := mem_powerset.mp hTpow
    refine mem_image.mpr ⟨B \ T, mem_powerset.mpr sdiff_subset, ?_⟩
    rw [hcomp T hT, hTsum]

/-- Key collision-avoidance lemma 2: for `#A ≥ 4`, `2 * b₁ + 2 * b₂ ≠ ∑ a ∈ A, a` for any `b₁, b₂ ∈ A \ {0}`. -/
lemma two_mul_add_two_mul_ne_sum {N : ℕ} {A : Finset (ZMod N)}
    (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A) (hn : 4 ≤ #A)
    {b₁ b₂ : ZMod N} (hb₁ : b₁ ∈ A.erase 0) (hb₂ : b₂ ∈ A.erase 0) :
    (2 : ZMod N) * b₁ + (2 : ZMod N) * b₂ ≠ ∑ b ∈ A.erase 0, b := by
  classical
  intro heq
  have hb₁A : b₁ ∈ A := (mem_erase.mp hb₁).2
  have hb₂A : b₂ ∈ A := (mem_erase.mp hb₂).2
  have hb₁0 : b₁ ≠ 0 := (mem_erase.mp hb₁).1
  have hb₂0 : b₂ ≠ 0 := (mem_erase.mp hb₂).1
  -- Build multiset of size `#A` consisting of 2 copies of b₁, 2 copies of b₂, and `#A - 4` copies of 0!
  let m : ZMod N → ℕ := fun a =>
    (if a = 0 then #A - 4 else 0) + (if a = b₁ then 2 else 0) + (if a = b₂ then 2 else 0)
  have hmsize : ∑ a ∈ A, m a = #A := by
    simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', h0, hb₁A, hb₂A, ite_true]
    omega
  have hmsum : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    have h1 : ∀ a ∈ A, (m a : ZMod N) * a =
        (if a = b₁ then (2 : ZMod N) * a else 0) + (if a = b₂ then (2 : ZMod N) * a else 0) := by
      intro a _
      by_cases ha0 : a = 0
      · subst ha0; simp [m, hb₁0.symm, hb₂0.symm]
      · simp only [m, ha0, ite_false, zero_add]
        by_cases h1 : a = b₁ <;> by_cases h2 : a = b₂
        · subst h1; simp [h2]; ring
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hb₁A, hb₂A, ite_true]
    have hsumA : ∑ a ∈ A, a = ∑ b ∈ A.erase 0, b := by
      rw [← Finset.add_sum_erase A (fun a => a) h0, zero_add]
    rw [hsumA, heq]
  have hmb := hA m hmsize hmsum b₁ hb₁A
  simp only [m, hb₁0, ite_false, ite_true] at hmb
  split_ifs at hmb <;> omega

/-- **Unconditional `∀ n ≥ 4` Lower Bound (`lower_bound_two_pow_add_linear`):**
For every `n ≥ 4`, every positive modulus `N`, and every doubling-injective valid `n`-set
`A ⊆ ZMod N` containing `0`, we have `2 ^ (n - 1) + 2 * n - 2 ≤ N`.
(Sharp at `n = 4`, giving `14 ≤ N`, achieved by `{0, 1, 4, 6} ⊂ ZMod 14`.) -/
theorem lower_bound_two_pow_add_linear {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hn : 4 ≤ #A) (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A)
    (h2inj : ∀ x ∈ A, ∀ y ∈ A, (2 : ZMod N) * x = (2 : ZMod N) * y → x = y) :
    2 ^ (#A - 1) + 2 * #A - 2 ≤ N := by
  classical
  set B := A.erase 0
  set p : ZMod N := ∑ b ∈ B, b
  set D1 : Finset (ZMod N) := B.image (fun b => (2 : ZMod N) * b)
  set D2 : Finset (ZMod N) := B.image (fun b => p - (2 : ZMod N) * b)
  have hcardB : #B = #A - 1 := card_erase_of_mem h0
  have hcardS : #(SigmaB A) = 2 ^ (#A - 1) := card_SigmaB_extra h0 hA
  have hcardD1 : #D1 = #A - 1 := by
    rw [card_image_of_injOn, hcardB]
    intro x hx y hy hxy
    exact h2inj x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hxy
  have hcardD2 : #D2 = #A - 1 := by
    rw [card_image_of_injOn, hcardB]
    intro x hx y hy hxy
    have h2 : (2 : ZMod N) * x = (2 : ZMod N) * y := by
      have := sub_right_inj.mp hxy
      exact this
    exact h2inj x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 h2
  have hdisj_S_D1 : Disjoint (SigmaB A) D1 := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩
    exact two_mul_notMem_SigmaB h0 hA h2inj hb
  have hdisj_S_D2 : Disjoint (SigmaB A) D2 := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩
    intro hmem
    have h2b := (sub_mem_SigmaB_iff ((2 : ZMod N) * b)).mp hmem
    exact two_mul_notMem_SigmaB h0 hA h2inj hb h2b
  have hdisj_D1_D2 : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨b₁, hb₁, rfl⟩
    rcases mem_image.mp hx2 with ⟨b₂, hb₂, hEq⟩
    have hsum : (2 : ZMod N) * b₁ + (2 : ZMod N) * b₂ = p := by
      linear_combination -hEq
    exact two_mul_add_two_mul_ne_sum h0 hA hn hb₁ hb₂ hsum
  have hunion : #(SigmaB A ∪ (D1 ∪ D2)) = 2 ^ (#A - 1) + (#A - 1) + (#A - 1) := by
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_S_D1, hdisj_S_D2⟩),
      card_union_of_disjoint hdisj_D1_D2, hcardS, hcardD1, hcardD2]
    omega
  have hle : #(SigmaB A ∪ (D1 ∪ D2)) ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
  rw [ZMod.card, hunion] at hle
  omega

/-- Kernel-checked witness achieving equality in `lower_bound_two_pow_add_linear` at `n = 4`:
`Z14 = {0, 1, 4, 6} ⊂ ZMod 14` is valid and doubling-injective. -/
theorem valid_Z14 : IsValidMod ({(0 : ZMod 14), 1, 4, 6} : Finset (ZMod 14)) := by
  intro m hsize hsum
  have hne : (0 : ZMod 14) ≠ 1 ∧ (0 : ZMod 14) ≠ 4 ∧ (0 : ZMod 14) ≠ 6 ∧
      (1 : ZMod 14) ≠ 4 ∧ (1 : ZMod 14) ≠ 6 ∧ (4 : ZMod 14) ≠ 6 := by decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
    or_self, not_false_eq_true, Finset.sum_singleton, Finset.card_insert_of_notMem,
    Finset.card_singleton] at hsize hsum
  have hsz : m 0 + m 1 + m 4 + m 6 = 4 := by omega
  have hval : (m 1 + m 4 * 4 + m 6 * 6) % 14 = 11 := by
    have hcast : (((m 1 + m 4 * 4 + m 6 * 6 : ℕ) : ZMod 14)) = ((11 : ℕ) : ZMod 14) := by
      push_cast; linear_combination hsum
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1
    simpa using h1
  have hfin : ∀ a b c d : Fin 5,
      a.1 + b.1 + c.1 + d.1 = 4 → (b.1 + c.1 * 4 + d.1 * 6) % 14 = 11 →
      a.1 = 1 ∧ b.1 = 1 ∧ c.1 = 1 ∧ d.1 = 1 := by decide
  have hsol := hfin ⟨m 0, by omega⟩ ⟨m 1, by omega⟩ ⟨m 4, by omega⟩ ⟨m 6, by omega⟩ hsz hval
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hsol.1
  · exact hsol.2.1
  · exact hsol.2.2.1
  · exact hsol.2.2.2

/-- Kernel-checked validity of `Z62 = {0, 1, 16, 24, 28, 30} ⊂ ZMod 62`, the `n = 6` instance
of the second exact tight extremizer family `Z_{2^n - 2}` (`|K_j| = |S_{j-1}|` for all `2 ≤ j ≤ 5`,
even though `2 * Z62` is neither a translate of `Z62` nor Sidon). -/
theorem valid_Z62 : IsValidMod ({(0 : ZMod 62), 1, 16, 24, 28, 30} : Finset (ZMod 62)) := by
  intro m hsize hsum
  have hne :
      (0 : ZMod 62) ≠ 1 ∧ (0 : ZMod 62) ≠ 16 ∧ (0 : ZMod 62) ≠ 24 ∧ (0 : ZMod 62) ≠ 28 ∧ (0 : ZMod 62) ≠ 30 ∧
      (1 : ZMod 62) ≠ 16 ∧ (1 : ZMod 62) ≠ 24 ∧ (1 : ZMod 62) ≠ 28 ∧ (1 : ZMod 62) ≠ 30 ∧
      (16 : ZMod 62) ≠ 24 ∧ (16 : ZMod 62) ≠ 28 ∧ (16 : ZMod 62) ≠ 30 ∧
      (24 : ZMod 62) ≠ 28 ∧ (24 : ZMod 62) ≠ 30 ∧ (28 : ZMod 62) ≠ 30 := by decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
    hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    or_self, not_false_eq_true, Finset.sum_singleton, Finset.card_insert_of_notMem,
    Finset.card_singleton] at hsize hsum
  have hsz : m 0 + m 1 + m 16 + m 24 + m 28 + m 30 = 6 := by omega
  have hval : (m 1 + m 16 * 16 + m 24 * 24 + m 28 * 28 + m 30 * 30) % 62 = 37 := by
    have h99 : ((99 : ℕ) : ZMod 62) = ((37 : ℕ) : ZMod 62) := by decide
    have hcast : (((m 1 + m 16 * 16 + m 24 * 24 + m 28 * 28 + m 30 * 30 : ℕ) : ZMod 62)) =
        ((37 : ℕ) : ZMod 62) := by
      rw [← h99]
      push_cast
      linear_combination hsum
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1
    simpa using h1
  -- Direct kernel decision over all 6-tuples of nonnegative integers summing to 6
  have hfin : ∀ b c d e f : Fin 7,
      b.1 + c.1 + d.1 + e.1 + f.1 ≤ 6 →
      (b.1 + c.1 * 16 + d.1 * 24 + e.1 * 28 + f.1 * 30) % 62 = 37 →
      b.1 = 1 ∧ c.1 = 1 ∧ d.1 = 1 ∧ e.1 = 1 ∧ f.1 = 1 := by decide +kernel
  have hsol := hfin ⟨m 1, by omega⟩ ⟨m 16, by omega⟩ ⟨m 24, by omega⟩ ⟨m 28, by omega⟩ ⟨m 30, by omega⟩
    (by dsimp; omega) (by dsimp; exact hval)
  dsimp at hsol
  have hm0 : m 0 = 1 := by omega
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm0
  · exact hsol.1
  · exact hsol.2.1
  · exact hsol.2.2.1
  · exact hsol.2.2.2.1
  · exact hsol.2.2.2.2

end MinModulusCerts.Extra

