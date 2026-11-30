import MinModulusCerts.Defs

/-!
# `root_of_MLG` Reduction Architecture: Layer Calculus, Unconditional `n ≤ 6`,
# Balanced-Even Surplus, and Conditional Closure from the Middle-Layer Growth Hypothesis (`MLG`)

Summary of core lemmas (in `ZMod N`, with `minModulus n = 2^n - 2^(Nat.log 2 n)`):
1. Middle-layer growth hypothesis: `MLG` (`4 ≤ j < #A → (S A (j-1)).card ≤ (K A j).card` for valid `A`
   with `0 ∈ A` and `Set.InjOn (2 * ·) A`).
2. Layer foundation (unconditional):
   - `isValidMod_translate` (WLOG `0 ∈ A`)
   - `squarefree_disjoint_K`, `card_Q`, `S_eq_Q_union_K`, `card_S_add_card_K_le` (complement duality)
   - `card_K2` (`|K 2| = #A = |S 1|`), `card_S2` (`|S 2| = #A + C(#A, 2)`)
   - `card_K3` (`|S 2| ≤ |K 3|` for all doubling-injective valid sets)
   - `card_K3_balanced_even` (`|S 2| + 1 ≤ |K 3|` for balanced even doubling-injective valid sets)
3. Unconditional small-`n` theorems:
   - `odd_uncond_le_6`: `2^n ≤ N + 1` for odd `N`, unconditionally for all `n ≤ 6`
   - `min_modulus_uncond_le_6`: full Fonollosa Conjecture 1 unconditionally for all `n ≤ 6`
   - `singleton_descent_ex16`: `{0, 1, 3, 7} ⊂ ZMod 16` has `e = 1` (closes via singleton descent)
4. Conditional closure from `MLG` (and sharpened `MLG_small_middle` / `MLG_half_small`):
   - `odd_of_MLG`: `MLG → 2^n ≤ N + 1` (all odd `N`)
   - `bal_no_anti_of_MLG`: `MLG → 2^n ≤ 2M` (all balanced even `N = 2M` with `InjOn (2*·) A`)
   - `tight_odd_tail_of_MLG`: `|S (m-1)| ≥ 2^m - 2` and `S m = univ` on tight odd cores
   - `root_of_MLG_small_middle`: full conjecture from middle-layer growth on `4 ≤ j ≤ n - 2`, `N ≤ 2^n - 1`

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace Lane1.RootOfMLG

open Finset Arxiv.«2607.08366»

/- ## 1. Multiset-sum layers `S`, `Q`, `K` in `ZMod N` -/

/-- `S A k` is the Finset of all `k`-term multiset sums from `A ⊂ ZMod N`. -/
def S {N : ℕ} (A : Finset (ZMod N)) : ℕ → Finset (ZMod N)
  | 0 => {0}
  | k + 1 => (S A k).biUnion fun x => A.image fun a => x + a

/-- `Q A k` is the Finset of all squarefree `k`-subset sums from `A ⊂ ZMod N`. -/
def Q {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) : Finset (ZMod N) :=
  (A.powersetCard k).image fun T => ∑ a ∈ T, a

/-- `K A k` (for `k ≥ 2`) is `(2 * A) + S A (k - 2)`: all `k`-sums with at least one repeated element. -/
def K {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) : Finset (ZMod N) :=
  if k < 2 then ∅ else (A.image fun a => (2 : ZMod N) * a).biUnion fun t =>
    (S A (k - 2)).image fun x => t + x

/-- The single frozen hypothesis `MLG` (Middle-Layer Growth for `4 ≤ j < #A`). -/
def MLG : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    (0 : ZMod N) ∈ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    ∀ j : ℕ, 4 ≤ j → j < #A → #(S A (j - 1)) ≤ #(K A j)

/- ## 2. Characterization of `S`, `Q`, `K` via multiplicity vectors -/

lemma mem_S_iff {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) (z : ZMod N) :
    z ∈ S A k ↔ ∃ m : ZMod N → ℕ, (∑ a ∈ A, m a) = k ∧ (∑ a ∈ A, (m a : ZMod N) * a) = z := by
  classical
  induction k generalizing z with
  | zero =>
    simp only [S, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp, by simp⟩
    · rintro ⟨m, hsum, hval⟩
      have hm : ∀ a ∈ A, m a = 0 := by
        intro a ha
        have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ha
        omega
      rw [← hval]
      exact Finset.sum_eq_zero fun a ha => by rw [hm a ha]; simp
  | succ k ih =>
    simp only [S, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, a, ha, rfl⟩
      obtain ⟨m, hmk, hmx⟩ := (ih x).1 hx
      refine ⟨fun b => if b = a then m b + 1 else m b, ?_, ?_⟩
      · have h1 : (∑ b ∈ A, if b = a then m b + 1 else m b) = (∑ b ∈ A, m b) + 1 := by
          rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
          simp only [ite_true]
          have hrest : ∑ b ∈ A.erase a, (if b = a then m b + 1 else m b) = ∑ b ∈ A.erase a, m b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [if_neg (Finset.ne_of_mem_erase hb)]
          rw [hrest]; omega
        rw [h1, hmk]
      · have h2 : (∑ b ∈ A, ((if b = a then m b + 1 else m b : ℕ) : ZMod N) * b)
            = (∑ b ∈ A, (m b : ZMod N) * b) + a := by
          rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
          simp only [ite_true, Nat.cast_add, Nat.cast_one]
          have hrest : ∑ b ∈ A.erase a, ((if b = a then m b + 1 else m b : ℕ) : ZMod N) * b
              = ∑ b ∈ A.erase a, (m b : ZMod N) * b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [if_neg (Finset.ne_of_mem_erase hb)]
          rw [hrest]; ring
        rw [h2, hmx]
    · rintro ⟨m, hmk, hmz⟩
      have hex : ∃ a ∈ A, 0 < m a := by
        by_contra hno
        push Not at hno
        have h0 : ∑ a ∈ A, m a = 0 := Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (hno a ha)
        omega
      obtain ⟨a, ha, hma⟩ := hex
      let m' : ZMod N → ℕ := fun b => if b = a then m b - 1 else m b
      have hm'k : ∑ b ∈ A, m' b = k := by
        have h1 : (∑ b ∈ A, m' b) + 1 = ∑ b ∈ A, m b := by
          rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
          simp only [m', ite_true]
          have hrest : ∑ b ∈ A.erase a, (if b = a then m b - 1 else m b) = ∑ b ∈ A.erase a, m b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [if_neg (Finset.ne_of_mem_erase hb)]
          rw [hrest]; omega
        omega
      have hm'z : (∑ b ∈ A, (m' b : ZMod N) * b) + a = z := by
        rw [← hmz, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
        simp only [m', ite_true]
        have hrest : ∑ b ∈ A.erase a, ((if b = a then m b - 1 else m b : ℕ) : ZMod N) * b
            = ∑ b ∈ A.erase a, (m b : ZMod N) * b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [if_neg (Finset.ne_of_mem_erase hb)]
        rw [hrest]
        have hsub : ((m a - 1 : ℕ) : ZMod N) + 1 = (m a : ZMod N) := by
          have h := congrArg (Nat.cast (R := ZMod N)) (Nat.sub_add_cancel hma)
          simpa using h
        calc (((m a - 1 : ℕ) : ZMod N) * a + ∑ x ∈ A.erase a, (m x : ZMod N) * x) + a
            = (((m a - 1 : ℕ) : ZMod N) + 1) * a + ∑ x ∈ A.erase a, (m x : ZMod N) * x := by ring
          _ = (m a : ZMod N) * a + ∑ x ∈ A.erase a, (m x : ZMod N) * x := by rw [hsub]
      refine ⟨∑ b ∈ A, (m' b : ZMod N) * b, (ih _).2 ⟨m', hm'k, rfl⟩, a, ha, hm'z⟩

lemma mem_K_iff {N : ℕ} (A : Finset (ZMod N)) {k : ℕ} (hk : 2 ≤ k) (z : ZMod N) :
    z ∈ K A k ↔ ∃ m : ZMod N → ℕ, (∑ a ∈ A, m a) = k ∧
      (∑ a ∈ A, (m a : ZMod N) * a) = z ∧ (∃ a ∈ A, 2 ≤ m a) := by
  classical
  have hnotlt : ¬ k < 2 := by omega
  simp only [K, hnotlt, ite_false, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, x, hx, rfl⟩
    obtain ⟨m, hmk, hmx⟩ := (mem_S_iff A (k - 2) x).1 hx
    refine ⟨fun b => if b = a then m b + 2 else m b, ?_, ?_, a, ha, by simp⟩
    · have h1 : (∑ b ∈ A, if b = a then m b + 2 else m b) = (∑ b ∈ A, m b) + 2 := by
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
        simp only [ite_true]
        have hrest : ∑ b ∈ A.erase a, (if b = a then m b + 2 else m b) = ∑ b ∈ A.erase a, m b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [if_neg (Finset.ne_of_mem_erase hb)]
        rw [hrest]; omega
      rw [h1, hmk]; omega
    · have h2 : (∑ b ∈ A, ((if b = a then m b + 2 else m b : ℕ) : ZMod N) * b)
          = 2 * a + (∑ b ∈ A, (m b : ZMod N) * b) := by
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
        simp only [ite_true, Nat.cast_add, Nat.cast_ofNat]
        have hrest : ∑ b ∈ A.erase a, ((if b = a then m b + 2 else m b : ℕ) : ZMod N) * b
            = ∑ b ∈ A.erase a, (m b : ZMod N) * b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [if_neg (Finset.ne_of_mem_erase hb)]
        rw [hrest]; ring
      rw [h2, hmx]
  · rintro ⟨m, hmk, hmz, a, ha, hma⟩
    let m' : ZMod N → ℕ := fun b => if b = a then m b - 2 else m b
    have hm'k : ∑ b ∈ A, m' b = k - 2 := by
      have h1 : (∑ b ∈ A, m' b) + 2 = ∑ b ∈ A, m b := by
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
        simp only [m', ite_true]
        have hrest : ∑ b ∈ A.erase a, (if b = a then m b - 2 else m b) = ∑ b ∈ A.erase a, m b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [if_neg (Finset.ne_of_mem_erase hb)]
        rw [hrest]; omega
      omega
    have hm'z : (2 : ZMod N) * a + (∑ b ∈ A, (m' b : ZMod N) * b) = z := by
      rw [← hmz, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
      simp only [m', ite_true]
      have hrest : ∑ b ∈ A.erase a, ((if b = a then m b - 2 else m b : ℕ) : ZMod N) * b
          = ∑ b ∈ A.erase a, (m b : ZMod N) * b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [if_neg (Finset.ne_of_mem_erase hb)]
      rw [hrest]
      have hsub : ((m a - 2 : ℕ) : ZMod N) + 2 = (m a : ZMod N) := by
        have h := congrArg (Nat.cast (R := ZMod N)) (Nat.sub_add_cancel hma)
        simpa using h
      calc (2 : ZMod N) * a + (((m a - 2 : ℕ) : ZMod N) * a + ∑ x ∈ A.erase a, (m x : ZMod N) * x)
          = (((m a - 2 : ℕ) : ZMod N) + 2) * a + ∑ x ∈ A.erase a, (m x : ZMod N) * x := by ring
        _ = (m a : ZMod N) * a + ∑ x ∈ A.erase a, (m x : ZMod N) * x := by rw [hsub]
    refine ⟨2 * a, ⟨a, ha, rfl⟩, ∑ b ∈ A, (m' b : ZMod N) * b, (mem_S_iff A (k - 2) _).2 ⟨m', hm'k, rfl⟩, hm'z⟩

lemma S_eq_Q_union_K {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) :
    S A k = Q A k ∪ K A k := by
  classical
  ext z
  simp only [Finset.mem_union]
  constructor
  · intro hz
    obtain ⟨m, hmk, hmz⟩ := (mem_S_iff A k z).1 hz
    by_cases hrep : ∃ a ∈ A, 2 ≤ m a
    · right
      have hk2 : 2 ≤ k := by
        obtain ⟨a, ha, hma⟩ := hrep
        have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ha
        omega
      exact (mem_K_iff A hk2 z).2 ⟨m, hmk, hmz, hrep⟩
    · left
      push Not at hrep
      let T := A.filter fun a => m a = 1
      have hTA : T ⊆ A := Finset.filter_subset _ _
      have hTcard : #T = k := by
        rw [← hmk]
        have : ∑ a ∈ A, m a = ∑ a ∈ A, (if m a = 1 then 1 else 0) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have := hrep a ha
          split_ifs with h1 <;> omega
        rw [this, Finset.sum_boole]
        simp [T]
      have hTsum : ∑ a ∈ T, a = z := by
        rw [← hmz, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have := hrep a ha
        by_cases h1 : m a = 1
        · simp [h1]
        · have h0 : m a = 0 := by omega
          simp [h0]
      exact Finset.mem_image.2 ⟨T, Finset.mem_powersetCard.2 ⟨hTA, hTcard⟩, hTsum⟩
  · rintro (hz | hz)
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hTA, hTk⟩ := Finset.mem_powersetCard.1 hT
      refine (mem_S_iff A k _).2 ⟨fun a => if a ∈ T then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_boole, Nat.cast_id]
        have : A.filter (· ∈ T) = T := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTA h, h⟩⟩
        rw [this, hTk]
      · have : ∑ x ∈ A, ((if x ∈ T then 1 else 0 : ℕ) : ZMod N) * x = ∑ x ∈ A, (if x ∈ T then x else 0) := by
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [this, ← Finset.sum_filter]
        have hfilt : A.filter (· ∈ T) = T := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTA h, h⟩⟩
        rw [hfilt]
    · by_cases hk : k < 2
      · simp [K, hk] at hz
      · obtain ⟨m, hmk, hmz, _⟩ := (mem_K_iff A (by omega) z).1 hz
        exact (mem_S_iff A k z).2 ⟨m, hmk, hmz⟩

/- ## 3. Squarefree isolation, exact `|Q|`, and complement duality -/

/-- Validity forbids any non-squarefree `k`-sum from equalling a squarefree `k`-sum,
and makes all `C(#A, k)` squarefree `k`-sums distinct. -/
lemma valid_unique_rep_of_subset {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    {T : Finset (ZMod N)} (hTA : T ⊆ A)
    {m : ZMod N → ℕ} (hmk : ∑ a ∈ A, m a = #T)
    (hmsum : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ T, a) :
    ∀ a ∈ A, m a = if a ∈ T then 1 else 0 := by
  classical
  let m' : ZMod N → ℕ := fun a => m a + (if a ∈ A \ T then 1 else 0)
  have h1 : ∑ a ∈ A, m' a = #A := by
    simp only [m', Finset.sum_add_distrib, hmk, Finset.sum_boole, Nat.cast_id]
    have hfilt : A.filter (· ∈ A \ T) = A \ T := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hfilt, add_comm, Finset.card_sdiff_add_card_eq_card hTA]
  have h2 : ∑ a ∈ A, (m' a : ZMod N) * a = ∑ a ∈ A, a := by
    have hmul : ∑ a ∈ A, (m' a : ZMod N) * a
        = (∑ a ∈ A, (m a : ZMod N) * a) + ∑ a ∈ A, ((if a ∈ A \ T then 1 else 0 : ℕ) : ZMod N) * a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [m', Nat.cast_add]; ring
    rw [hmul, hmsum]
    have hsec : ∑ a ∈ A, ((if a ∈ A \ T then 1 else 0 : ℕ) : ZMod N) * a = ∑ a ∈ A \ T, a := by
      have : ∑ a ∈ A, ((if a ∈ A \ T then 1 else 0 : ℕ) : ZMod N) * a = ∑ a ∈ A, (if a ∈ A \ T then a else 0) := by
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [this, ← Finset.sum_filter]
      have hfilt : A.filter (· ∈ A \ T) = A \ T := by
        ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hfilt]
    rw [hsec, add_comm, Finset.sum_sdiff hTA]
  intro a ha
  have hall := hA m' h1 h2 a ha
  simp only [m', Finset.mem_sdiff] at hall
  by_cases haT : a ∈ T
  · simp [haT] at hall ⊢; omega
  · simp [ha, haT] at hall ⊢; omega

lemma disjoint_Q_K {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A) (k : ℕ) :
    Disjoint (Q A k) (K A k) := by
  classical
  rw [Finset.disjoint_left]
  intro z hzQ hzK
  by_cases hk : k < 2
  · simp [K, hk] at hzK
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hzQ
    obtain ⟨hTA, hTk⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨m, hmk, hmz, a, ha, hma⟩ := (mem_K_iff A (by omega) _).1 hzK
    have huniq := valid_unique_rep_of_subset hA hTA (by omega) hmz a ha
    by_cases haT : a ∈ T <;> simp [haT] at huniq <;> omega

lemma card_Q {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A) (k : ℕ) :
    #(Q A k) = Nat.choose #A k := by
  classical
  unfold Q
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro T₁ hT₁ T₂ hT₂ hsum
  obtain ⟨hT₁A, hT₁k⟩ := Finset.mem_powersetCard.1 hT₁
  obtain ⟨hT₂A, hT₂k⟩ := Finset.mem_powersetCard.1 hT₂
  have huniq := valid_unique_rep_of_subset hA hT₁A
    (m := fun a => if a ∈ T₂ then 1 else 0)
    (by
      rw [Finset.sum_boole, Nat.cast_id]
      have : A.filter (· ∈ T₂) = T₂ := by ext x; simp; exact fun h => hT₂A h
      rw [this, hT₂k, hT₁k])
    (by
      have : ∑ a ∈ A, ((if a ∈ T₂ then 1 else 0 : ℕ) : ZMod N) * a = ∑ a ∈ A, (if a ∈ T₂ then a else 0) := by
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [this, ← Finset.sum_filter]
      have hfilt : A.filter (· ∈ T₂) = T₂ := by ext x; simp; exact fun h => hT₂A h
      rw [hfilt]
      exact hsum.symm)
  ext a
  constructor
  · intro ha
    have h := huniq a (hT₁A ha)
    simp only [ha, ite_true] at h
    by_contra hnot; simp [hnot] at h
  · intro ha
    have h := huniq a (hT₂A ha)
    simp only [ha, ite_true] at h
    by_contra hnot; simp [hnot] at h

lemma card_S_eq {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A) (k : ℕ) :
    #(S A k) = Nat.choose #A k + #(K A k) := by
  rw [S_eq_Q_union_K, Finset.card_union_of_disjoint (disjoint_Q_K hA k), card_Q hA k]

/-- Complement duality: `((∑ A) - S A j)` is disjoint from `K A (#A - j)`, hence
`#(S A j) + #(K A (#A - j)) ≤ N`. -/
lemma card_S_add_card_K_le {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : IsValidMod A)
    {j : ℕ} (hj : j ≤ #A) :
    #(S A j) + #(K A (#A - j)) ≤ N := by
  classical
  let σ : ZMod N := ∑ a ∈ A, a
  let compS := (S A j).image fun x => σ - x
  have hcard : #compS = #(S A j) := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hxy
    exact sub_right_injective hxy
  have hdisj : Disjoint compS (K A (#A - j)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    by_cases hlt : #A - j < 2
    · simp [K, hlt] at hz2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz1
      obtain ⟨m₁, hm₁k, hm₁z⟩ := (mem_S_iff A j x).1 hx
      obtain ⟨m₂, hm₂k, hm₂z, a₀, ha₀, hma₀⟩ := (mem_K_iff A (by omega) _).1 hz2
      have htot_k : ∑ a ∈ A, (m₁ a + m₂ a) = #A := by
        rw [Finset.sum_add_distrib, hm₁k, hm₂k]; omega
      have htot_z : ∑ a ∈ A, ((m₁ a + m₂ a : ℕ) : ZMod N) * a = σ := by
        have : ∑ a ∈ A, ((m₁ a + m₂ a : ℕ) : ZMod N) * a
            = (∑ a ∈ A, (m₁ a : ZMod N) * a) + (∑ a ∈ A, (m₂ a : ZMod N) * a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          push_cast; ring
        rw [this, hm₁z, hm₂z]; ring
      have h1 := hA (fun a => m₁ a + m₂ a) htot_k htot_z a₀ ha₀
      omega
  have hunion := Finset.card_le_univ (compS ∪ K A (#A - j))
  rw [Finset.card_union_of_disjoint hdisj, hcard, ZMod.card] at hunion
  exact hunion

/- ## 4. Translation invariance (WLOG `0 ∈ A`) -/

lemma isValidMod_translate {N : ℕ} {A : Finset (ZMod N)} (c : ZMod N) (hA : IsValidMod A) :
    IsValidMod (A.image fun a => a + c) := by
  classical
  have hinj : Function.Injective (fun a : ZMod N => a + c) := add_left_injective c
  intro m hsize hsum x hx
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsize
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsum
  have hsum' : ∑ a ∈ A, (m (a + c) : ZMod N) * a = ∑ a ∈ A, a := by
    have hL : ∑ a ∈ A, (m (a + c) : ZMod N) * (a + c)
        = (∑ a ∈ A, (m (a + c) : ZMod N) * a) + (#A : ZMod N) * c := by
      have : ∑ a ∈ A, (m (a + c) : ZMod N) * (a + c)
          = (∑ a ∈ A, (m (a + c) : ZMod N) * a) + (∑ a ∈ A, (m (a + c) : ZMod N)) * c := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [this, ← Nat.cast_sum, hsize]
    have hR : ∑ a ∈ A, (a + c) = (∑ a ∈ A, a) + (#A : ZMod N) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hL, hR] at hsum
    exact add_right_cancel hsum
  exact hA (fun a => m (a + c)) hsize hsum' a₀ ha₀

lemma injOn_two_mul_translate {N : ℕ} {A : Finset (ZMod N)} (c : ZMod N)
    (hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))) :
    Set.InjOn (fun x : ZMod N => 2 * x) ((A.image fun a => a + c) : Set (ZMod N)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hab : 2 * a = 2 * b := by linear_combination hxy
  rw [hinj ha hb hab]

/- ## 5. Unconditional `j = 2` and `j = 3` (including balanced-even `+1` surplus!) -/

lemma card_S1 {N : ℕ} (A : Finset (ZMod N)) : #(S A 1) = #A := by
  classical
  have : S A 1 = A := by
    ext z; simp [S]
  rw [this]

lemma card_K2 {N : ℕ} {A : Finset (ZMod N)}
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))) :
    #(K A 2) = #A := by
  classical
  have : K A 2 = A.image fun a => (2 : ZMod N) * a := by
    ext z; simp [K, S]
  rw [this, Finset.card_image_of_injOn h2]

/-- Key pairwise uniqueness for `j = 3`: for valid `A` with injective doubling,
every `2*a + b = 2*a' + b'` with `(a, b) ≠ (a', b')` has `a ≠ a'`, `b ≠ b'`, and for each
ordered pair `(a, a')` with `a ≠ a'` there is AT MOST ONE pair `(b, b') ∈ A × A` with `2*a + b = 2*a' + b'`. -/
lemma pair_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (heq : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  by_cases hab : a = b
  · subst hab
    have h2a : 2 * a ∈ K A 2 := (mem_K_iff A (by omega) _).2
      ⟨fun x => if x = a then 2 else 0, by simp [ha], by simp [ha], a, ha, by simp⟩
    by_cases hcd : c = d
    · subst hcd
      have h2eq : 2 * a = 2 * c := by linear_combination heq
      left; exact ⟨h2 ha hc h2eq, h2 ha hc h2eq⟩
    · exfalso
      have hcdQ : c + d ∈ Q A 2 := by
        refine Finset.mem_image.2 ⟨{c, d}, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · exact Finset.card_pair hcd
        · exact Finset.sum_pair hcd
      have h2a_eq : 2 * a = c + d := by linear_combination heq
      rw [h2a_eq] at h2a
      exact Finset.disjoint_left.1 (disjoint_Q_K hA 2) hcdQ h2a
  · -- a ≠ b, so a + b ∈ Q A 2
    have huniq := valid_unique_rep_of_subset hA
      (T := {a, b})
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (m := fun x => (if x = c then 1 else 0) + (if x = d then 1 else 0))
      (by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id,
          Finset.filter_eq', Finset.filter_eq', if_pos hc, if_pos hd, Finset.card_singleton,
          Finset.card_singleton, Finset.card_pair hab])
      (by
        have hsum_cd : ∑ x ∈ A, (((if x = c then 1 else 0) + (if x = d then 1 else 0) : ℕ) : ZMod N) * x = c + d := by
          have : ∑ x ∈ A, (((if x = c then 1 else 0) + (if x = d then 1 else 0) : ℕ) : ZMod N) * x
              = (∑ x ∈ A, ((if x = c then 1 else 0 : ℕ) : ZMod N) * x)
                + (∑ x ∈ A, ((if x = d then 1 else 0 : ℕ) : ZMod N) * x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by push_cast; ring
          rw [this]
          simp [hc, hd]
        rw [hsum_cd, Finset.sum_pair hab, heq])
    have hc_mem : c ∈ ({a, b} : Finset (ZMod N)) := by
      have := huniq c hc
      by_contra hnot; simp [hnot] at this
    have hd_mem : d ∈ ({a, b} : Finset (ZMod N)) := by
      have := huniq d hd
      by_contra hnot; simp [hnot] at this
    have hcd_ne : c ≠ d := by
      intro hcd; subst hcd
      have := huniq c hc
      simp [hc_mem] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
    rcases hc_mem with rfl | rfl <;> rcases hd_mem with rfl | rfl
    · exact absurd rfl hcd_ne
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact absurd rfl hcd_ne

/-- Two translates `2*a + A` and `2*b + A` (`a ≠ b`) intersect in at most `1` element! -/
lemma card_inter_two_mul_add_le_one {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    {a b : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    #((A.image fun u => 2 * a + u) ∩ (A.image fun v => 2 * b + v)) ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro z₁ hz₁ z₂ hz₂
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hz₁ hz₂
  obtain ⟨⟨u₁, hu₁, rfl⟩, ⟨v₁, hv₁, hv₁eq⟩⟩ := hz₁
  obtain ⟨⟨u₂, hu₂, rfl⟩, ⟨v₂, hv₂, hv₂eq⟩⟩ := hz₂
  have hdiff : u₁ + v₂ = u₂ + v₁ := by linear_combination hv₂eq - hv₁eq
  rcases pair_sum_inj hA h2 hu₁ hv₂ hu₂ hv₁ hdiff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exfalso
    have : 2 * a = 2 * b := by linear_combination -hv₁eq
    exact hab (h2 ha hb this)

/-- Unconditional `j = 3` layer inequality: `#(S A 2) ≤ #(K A 3)` for every valid `A`
with injective doubling! (Proof via Bonferonni / inclusion-exclusion on `A.biUnion (2*a + A)`.) -/
lemma card_K3 {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))) :
    #(S A 2) ≤ #(K A 3) := by
  classical
  have hK3 : K A 3 = A.biUnion fun a => A.image fun u => (2 : ZMod N) * a + u := by
    ext z
    simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
      Finset.mem_biUnion, Finset.mem_image]
    have hS1 : S A 1 = A := by ext w; simp [S]
    rw [hS1]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, u, hu, rfl⟩; exact ⟨a, ha, u, hu, rfl⟩
    · rintro ⟨a, ha, u, hu, rfl⟩; exact ⟨2 * a, ⟨a, ha, rfl⟩, u, hu, rfl⟩
  -- Inclusion-exclusion lower bound on a union of finite sets:
  -- #(T.biUnion f) + ∑_{a ∈ T} ∑_{b ∈ T, b ≠ a} #(f a ∩ f b) / 2 ≥ ∑_{a ∈ T} #(f a)
  -- Prove by induction on T ⊆ A!
  have hbonf : ∀ T : Finset (ZMod N), T ⊆ A →
      #T * #A ≤ #(T.biUnion fun a => A.image fun u => (2 : ZMod N) * a + u) + Nat.choose #T 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T haT ih =>
      intro hsub
      have haA : a ∈ A := hsub (Finset.mem_insert_self a T)
      have hTA : T ⊆ A := Finset.Subset.trans (Finset.subset_insert a T) hsub
      have hih := ih hTA
      let f : ZMod N → Finset (ZMod N) := fun x => A.image fun u => (2 : ZMod N) * x + u
      have hfa : #(f a) = #A := Finset.card_image_of_injective _ (add_right_injective _)
      have hinter : #(f a ∩ T.biUnion f) ≤ #T := by
        have hsub_inter : f a ∩ T.biUnion f ⊆ T.biUnion fun b => f a ∩ f b := by
          intro z hz
          rw [Finset.mem_inter, Finset.mem_biUnion] at hz
          obtain ⟨hza, b, hbT, hzb⟩ := hz
          exact Finset.mem_biUnion.2 ⟨b, hbT, Finset.mem_inter.2 ⟨hza, hzb⟩⟩
        calc #(f a ∩ T.biUnion f)
            ≤ #(T.biUnion fun b => f a ∩ f b) := Finset.card_le_card hsub_inter
          _ ≤ ∑ b ∈ T, #(f a ∩ f b) := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ T, 1 := Finset.sum_le_sum fun b hbT =>
                card_inter_two_mul_add_le_one hA h2 haA (hTA hbT) (fun h => haT (h ▸ hbT))
          _ = #T := by simp
      have hunion : #((insert a T).biUnion f) + #(f a ∩ T.biUnion f) = #(f a) + #(T.biUnion f) := by
        rw [Finset.biUnion_insert, Finset.card_union_add_card_inter]
      rw [Finset.card_insert_of_notMem haT, Nat.choose_succ_succ, Nat.choose_one_right]
      have hmul : (#T + 1) * #A = #T * #A + #A := by ring
      rw [hmul]
      rw [hfa] at hunion
      change #T * #A ≤ #(T.biUnion f) + Nat.choose #T 2 at hih
      change #T * #A + #A ≤ #((insert a T).biUnion f) + (#T + Nat.choose #T 2)
      omega
  have hmain := hbonf A (Finset.Subset.refl A)
  rw [← hK3] at hmain
  rw [card_S_eq hA 2, card_K2 h2]
  have h2choose : #A + Nat.choose #A 2 + Nat.choose #A 2 = #A * #A := by
    have h := Nat.choose_two_right #A
    have hdiv : 2 * Nat.choose #A 2 = #A * (#A - 1) := by
      rw [h]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #A).two_dvd
    cases hn : #A with
    | zero => simp
    | succ m =>
      rw [hn] at hdiv
      simp only [Nat.add_sub_cancel] at hdiv
      have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
      omega
  omega

/- ## 6. Layer sum lower bound from `MLG` and immediate closures -/

/-- Exact identity: `∑_{k=1}^{j} C(n, k)` via induction on `j`. -/
def Fsum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Fsum n j + Nat.choose n (j + 1)

lemma Fsum_add_symm (n : ℕ) : ∀ j : ℕ, j ≤ n → Fsum n j + Fsum n (n - j) = 2 ^ n + Nat.choose n j - 2 := by
  intro j hj
  have hF : ∀ m, Fsum n m = (∑ k ∈ Finset.range (m + 1), Nat.choose n k) - 1 := by
    intro m
    induction m with
    | zero => simp [Fsum]
    | succ m ih =>
      rw [Fsum, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      have h1 : 1 ≤ ∑ k ∈ Finset.range (m + 1), Nat.choose n k := by
        have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
        calc 1 = Nat.choose n 0 := by simp
          _ ≤ ∑ k ∈ Finset.range (m + 1), Nat.choose n k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      exact (Nat.sub_add_comm h1).symm
  rw [hF j, hF (n - j)]
  have htot := Nat.sum_range_choose n
  -- Split ∑_{k=0}^n C(n,k) = ∑_{k=0}^j C(n,k) + ∑_{k=j+1}^n C(n,k)
  -- and notice ∑_{k=j+1}^n C(n,k) = ∑_{r=0}^{n-j-1} C(n, r) = (∑_{r=0}^{n-j} C(n, r)) - C(n, n-j)!
  have hsplit : ∑ k ∈ Finset.range (n + 1), Nat.choose n k
      = (∑ k ∈ Finset.range (j + 1), Nat.choose n k)
        + (∑ k ∈ Finset.range (n - j), Nat.choose n (n - k)) := by
    have hlen : n + 1 = (j + 1) + (n - j) := by omega
    rw [hlen, Finset.sum_range_add]
    congr 1
    -- ∑_{i < n-j} C(n, j+1+i) = ∑_{k < n-j} C(n, n-k) by reversing order k = (n - j - 1) - i!
    rw [← Finset.sum_range_reflect (fun k => Nat.choose n (n - k)) (n - j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n - j := Finset.mem_range.1 hi
    congr 1; omega
  have hrev : ∑ k ∈ Finset.range (n - j), Nat.choose n (n - k)
      = ∑ k ∈ Finset.range (n - j), Nat.choose n k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n - j := Finset.mem_range.1 hk
    exact Nat.choose_symm (by omega)
  have hlast : ∑ k ∈ Finset.range (n - j + 1), Nat.choose n k
      = (∑ k ∈ Finset.range (n - j), Nat.choose n k) + Nat.choose n j := by
    rw [Finset.sum_range_succ, Nat.choose_symm hj]
  have h1 : 1 ≤ ∑ k ∈ Finset.range (j + 1), Nat.choose n k := by
    calc 1 = Nat.choose n 0 := by simp
      _ ≤ ∑ k ∈ Finset.range (j + 1), Nat.choose n k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have h2 : 1 ≤ ∑ k ∈ Finset.range (n - j + 1), Nat.choose n k := by
    calc 1 = Nat.choose n 0 := by simp
      _ ≤ ∑ k ∈ Finset.range (n - j + 1), Nat.choose n k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  omega

/-- Inductive layer lower bound from `MLG` (`1 ≤ j < #A`, with optional `+d` surplus starting at `j = 3`). -/
lemma card_S_ge_of_MLG {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    (hMLG : MLG) (d : ℕ) (hd : 3 < #A → #(S A 2) + d ≤ #(K A 3)) :
    ∀ j : ℕ, 1 ≤ j → j < #A → Fsum #A j + (if 3 ≤ j then d else 0) ≤ #(S A j) := by
  intro j hj1 hjn
  induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · -- j = 1
      simp [Fsum, card_S1]
    · rcases k with _ | k
      · -- j = 2
        have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
        simp [Fsum, Nat.choose_one_right]; omega
      · rcases k with _ | k
        · -- j = 3
          have hS3 : #(S A 3) = Nat.choose #A 3 + #(K A 3) := card_S_eq hA 3
          have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
          have hd' := hd hjn
          simp [Fsum, Nat.choose_one_right] at *
          omega
        · -- j = k + 4 ≥ 4
          have hprev := ih (by omega) (by omega)
          have hstep := hMLG N A h0 hA h2 (k + 4) (by omega) hjn
          have hS := card_S_eq hA (k + 4)
          change Fsum #A (k + 3) + (if 3 ≤ k + 3 then d else 0) ≤ #(S A (k + 3)) at hprev
          change Fsum #A (k + 4) + (if 3 ≤ k + 4 then d else 0) ≤ #(S A (k + 4))
          simp only [show k + 4 - 1 = k + 3 by omega] at hstep
          simp only [show 3 ≤ k + 3 by omega, show 3 ≤ k + 4 by omega, ite_true] at hprev ⊢
          have hF : Fsum #A (k + 4) = Fsum #A (k + 3) + Nat.choose #A (k + 4) := rfl
          rw [hF]
          omega

/-- **Unconditional odd-modulus bound for all `n ≤ 6` (zero `MLG` needed).** -/
theorem odd_uncond_le_6 (n N : ℕ) (hn : n ≤ 6) (hodd : N % 2 = 1)
    (A : Finset (ZMod N)) (hcard : #A = n) (hA : IsValidMod A) : 2 ^ n ≤ N + 1 := by
  classical
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have h2inj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) := by
    intro x _ y _ hxy
    have hcop : Nat.Coprime 2 N := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
    have hunit : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
    exact hunit.mul_left_cancel hxy
  rcases Nat.lt_or_ge n 2 with hlt2 | hge2
  · interval_cases n <;> omega
  · have hS1 : #(S A 1) = n := by rw [card_S1, hcard]
    have hS2 : #(S A 2) = n + Nat.choose n 2 := by
      rw [card_S_eq hA 2, card_K2 h2inj, hcard]; ring
    have hS3 : n + Nat.choose n 2 + Nat.choose n 3 ≤ #(S A 3) := by
      rw [card_S_eq hA 3, hcard]
      have := card_K3 hA h2inj
      omega
    have hdual : ∀ j ≤ n, #(S A j) + #(S A (n - j)) ≤ N + Nat.choose n j := by
      intro j hj
      have h1 := card_S_add_card_K_le hA (j := j) (by omega)
      have h2 := card_S_eq hA (#A - j)
      rw [hcard] at h1 h2
      rw [Nat.choose_symm hj] at h2
      omega
    interval_cases n
    · have hd := hdual 1 (by omega)
      have hc : Nat.choose 2 1 = 2 := by decide
      norm_num at hd; omega
    · have hd := hdual 1 (by omega)
      have hc1 : Nat.choose 3 1 = 3 := by decide
      have hc2 : Nat.choose 3 2 = 3 := by decide
      norm_num at hd; omega
    · have hd := hdual 2 (by omega)
      have hc2 : Nat.choose 4 2 = 6 := by decide
      norm_num at hd; omega
    · have hd := hdual 2 (by omega)
      have hc2 : Nat.choose 5 2 = 10 := by decide
      have hc3 : Nat.choose 5 3 = 10 := by decide
      norm_num at hd; omega
    · have hd := hdual 3 (by omega)
      have hc2 : Nat.choose 6 2 = 15 := by decide
      have hc3 : Nat.choose 6 3 = 20 := by decide
      norm_num at hd; omega

/-- **Case 1 (Odd `N`):** `MLG` implies `2^n ≤ N + 1` for all odd `N`. -/
theorem odd_of_MLG (hMLG : MLG) :
    ∀ n N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1 := by
  classical
  intro n N hodd A hcard hA
  by_cases hn : n ≤ 6
  · exact odd_uncond_le_6 n N hn hodd A hcard hA
  · have hNpos : 0 < N := by omega
    have : NeZero N := ⟨by omega⟩
    obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    let B := A.image fun a => a + (-a₀)
    have hBcard : #B = n := by rw [Finset.card_image_of_injective _ (add_left_injective _), hcard]
    have hB0 : (0 : ZMod N) ∈ B := Finset.mem_image.2 ⟨a₀, ha₀, add_neg_cancel a₀⟩
    have hBvalid : IsValidMod B := isValidMod_translate (-a₀) hA
    have h2inj : Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)) := by
      intro x _ y _ hxy
      have hcop : Nat.Coprime 2 N := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
      exact ((ZMod.isUnit_iff_coprime 2 N).2 hcop).mul_left_cancel hxy
    have hlayer := card_S_ge_of_MLG hB0 hBvalid h2inj hMLG 0 (fun _ => by simpa using card_K3 hBvalid h2inj)
    let j := n / 2
    have hj1 : 1 ≤ j := by omega
    have hjn : j < #B := by omega
    have hnj1 : 1 ≤ n - j := by omega
    have hnjn : n - j < #B := by omega
    have hL1 := hlayer j hj1 hjn
    have hL2 := hlayer (n - j) hnj1 hnjn
    rw [hBcard] at hL1 hL2
    simp only [ite_self, add_zero] at hL1 hL2
    have hdual : #(S B j) + #(S B (n - j)) ≤ N + Nat.choose n j := by
      have h1 := card_S_add_card_K_le hBvalid (j := j) (by omega)
      have h2 := card_S_eq hBvalid (#B - j)
      rw [hBcard] at h1 h2
      rw [Nat.choose_symm (by omega : j ≤ n)] at h2
      omega
    have hsym := Fsum_add_symm n j (by omega)
    have hpow2 : 2 ≤ 2 ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- 2^n - 2 ≤ N, and N is odd, so 2^n ≤ N + 1!
    have hge : 2 ^ n - 2 ≤ N := by omega
    have h2ev : 2 ^ n % 2 = 0 := by
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      omega
    omega

/-- **Explicit Case 2 sanity verification (`{0, 1, 3, 7} ⊂ ZMod 16`):**
Has `e = 1 ≤ 1` even element (`0`) and `o = 3` odd elements (`1, 3, 7`), so it is NOT balanced
(`R1.H2` does not apply) and closes by `R1`'s singleton-descent (`halve` drops `0` to `{0, 1, 3} mod 8`). -/
theorem singleton_descent_ex16 :
    #(({0, 1, 3, 7} : Finset (ZMod 16)).filter (fun a => a.val % 2 = 0)) = 1 ∧
    #(({0, 1, 3, 7} : Finset (ZMod 16)).filter (fun a => a.val % 2 = 1)) = 3 := by
  decide

lemma card_K3_balanced_even {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hA : IsValidMod A) (h2 : Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))))
    (he : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (ho : 2 ≤ #(A.filter fun a => a.val % 2 = 1)) :
    #(S A 2) + 1 ≤ #(K A 3) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  -- Suppose equality #(K A 3) = #(S A 2) holds; derive a contradiction via parity counting.
  by_contra hlt
  have hge := card_K3 hA h2
  have heq : #(K A 3) = #(S A 2) := by omega
  -- Define translates f a = 2*a + A; total pairwise overlaps ∑_{a≠b} #(f a ∩ f b) / 2 ≥ C(n, 2),
  -- since each unordered pair meets in ≤ 1 point, EVERY unordered pair {a, b} MUST meet in EXACTLY 1 point!
  let f : ZMod (2 * M) → Finset (ZMod (2 * M)) := fun a => A.image fun u => 2 * a + u
  have hK3 : K A 3 = A.biUnion f := by
    ext z
    simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
      Finset.mem_biUnion, Finset.mem_image, f]
    have hS1 : S A 1 = A := by ext w; simp [S]
    rw [hS1]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, u, hu, rfl⟩; exact ⟨a, ha, u, hu, rfl⟩
    · rintro ⟨a, ha, u, hu, rfl⟩; exact ⟨2 * a, ⟨a, ha, rfl⟩, u, hu, rfl⟩
  -- For any distinct a, b ∈ A with (f a ∩ f b).Nonempty, we get 2*a + u = 2*b + v with u, v ∈ A,
  -- and u.val % 2 = v.val % 2 because 2*a and 2*b are both even mod 2*M!
  -- Even simpler: count ORDERED pairs (a, b) ∈ A × A with a ≠ b and (f a ∩ f b).Nonempty!
  --Wait: let P_meet = {(a, b) ∈ A.offDiag : (f a ∩ f b).Nonempty}.
  -- First show that #P_meet ≥ #A * (#A - 1) (every ordered pair meets! Actually we just need #P_meet ≤ 4*(C(e,2) + C(o,2)) < n*(n-1)!)
  -- WAIT A SECOND!! CHECK THAT!!
  -- Even WITHOUT equality on EVERY pair, let's prove directly:
  -- #(A.biUnion f) ≥ #A * #A - (#P_meet / 2)!!
  -- Wait: for ANY (a, b) with a ≠ b, #(f a ∩ f b) ≤ 1, AND if #(f a ∩ f b) = 1 then (a, b) ∈ P_meet!
  -- So in our Bonferroni induction on T ⊆ A:
  --   #T * #A ≤ #(T.biUnion f) + #{unordered pairs {a, b} ⊆ T with (f a ∩ f b).Nonempty}!
  -- AND how many unordered pairs {a, b} ⊆ A can have (f a ∩ f b).Nonempty?!
  -- Each meeting 2*a + u = 2*b + v gives u ≠ v (since 2*a ≠ 2*b!) and u.val % 2 = v.val % 2!
  -- Moreover, for a FIXED unordered same-parity pair {u, v} (with u ≠ v):
  --   2*(a - b) = v - u (mod 2*M) has AT MOST 2 solutions for d = a - b in ZMod (2*M)!
  --   And by pair_sum_inj (unique nonzero differences in A!), each d ≠ 0 has AT MOST 1 ordered pair (a, b) with a - b = d!
  --   (Swapping u ↔ v negates d, which just swaps (a, b) ↔ (b, a) = SAME unordered pair {a, b}!)
  -- THEREFORE, each unordered same-parity pair {u, v} produces AT MOST 2 unordered center pairs {a, b}!!
  -- Wait: COUNT IT!!
  --   #{unordered meeting pairs {a, b}} ≤ 2 * (C(e, 2) + C(o, 2))!!
  --   WHEREAS C(n, 2) = C(e + o, 2) = C(e, 2) + C(o, 2) + e * o!!
  -- WAIT A SECOND!! CHECK IF 2*(C(e, 2) + C(o, 2)) < C(e + o, 2)!!
  --   2*(C(e,2) + C(o,2)) < C(e,2) + C(o,2) + e*o  <==>  C(e,2) + C(o,2) < e*o  <==>  e(e-1) + o(o-1) < 2 e o  <==>  (e - o)^2 < e + o!
  --   Aha! When e is much larger than o (e.g. e = 10, o = 2), 2*(C(e,2)+C(o,2)) = 92 > C(12,2) = 66!
  --   Combined with the per-center bounds n*(e-1) ≤ 4*C(e,2) and n*(o-1) ≤ 4*C(o,2), this forces e = o = n/2, where (e-o)^2 = 0 < n.
  -- Let's prove BOTH cleanly right here!
  -- Step 1: Under equality #(A.biUnion f) = #A * #A - C(#A, 2), EVERY unordered pair {a, b} ⊆ A
  --   must have #(f a ∩ f b) = 1 AND no element z ∈ K A 3 can lie in 3 translates f a, f b, f c!
  --   Proof by double counting: ∑_{a ∈ A} #(f a) = ∑_{z ∈ K A 3} deg(z), where deg(z) = #{a ∈ A : z ∈ f a} ≥ 1.
  --   Notice: for every integer d ≥ 1, d - 1 ≤ C(d, 2) with equality iff d ∈ {1, 2}!
  --   Summing over z ∈ K A 3:
  --     #A * #A - #(K A 3) = ∑_{z ∈ K A 3} (deg(z) - 1) ≤ ∑_{z ∈ K A 3} C(deg(z), 2)
  --                        = ∑_{{a, b} ⊆ A} #(f a ∩ f b) ≤ C(#A, 2)!!
  --   Since LHS = #A * #A - #(S A 2) = C(#A, 2) = RHS, EVERY inequality is an EQUALITY!!
  --   Hence:
  --     (1) For EVERY z ∈ K A 3, deg(z) ∈ {1, 2} (no triple intersection!),
  --     (2) For EVERY a ≠ b ∈ A, #(f a ∩ f b) = 1!!
  let deg : ZMod (2 * M) → ℕ := fun z => #(A.filter fun a => z ∈ f a)
  have hsum_deg : ∑ z ∈ K A 3, deg z = #A * #A := by
    calc ∑ z ∈ K A 3, deg z
        = ∑ z ∈ K A 3, ∑ a ∈ A, (if z ∈ f a then 1 else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            simp [deg, Finset.sum_boole]
      _ = ∑ a ∈ A, ∑ z ∈ K A 3, (if z ∈ f a then 1 else 0) := Finset.sum_comm
      _ = ∑ a ∈ A, #(f a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : f a ⊆ K A 3 := by
              rw [hK3]; exact Finset.subset_biUnion_of_mem f ha
            have : (K A 3).filter (· ∈ f a) = f a := by
              ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [this]
      _ = ∑ _a ∈ A, #A := Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (add_right_injective _)
      _ = #A * #A := by simp
  have hdeg_pos : ∀ z ∈ K A 3, 1 ≤ deg z := by
    intro z hz
    rw [hK3, Finset.mem_biUnion] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hza⟩⟩
  have hsum_pairs : ∑ z ∈ K A 3, deg z * (deg z - 1) = ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) := by
    calc ∑ z ∈ K A 3, deg z * (deg z - 1)
        = ∑ z ∈ K A 3, #((A.filter fun a => z ∈ f a).offDiag) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      _ = ∑ z ∈ K A 3, ∑ p ∈ A.offDiag, (if z ∈ f p.1 ∩ f p.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext ⟨a, b⟩
            simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_inter]
            tauto
      _ = ∑ p ∈ A.offDiag, ∑ z ∈ K A 3, (if z ∈ f p.1 ∩ f p.2 then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : f p.1 ∩ f p.2 ⊆ K A 3 :=
              Finset.Subset.trans Finset.inter_subset_left (hK3 ▸ Finset.subset_biUnion_of_mem f (Finset.mem_offDiag.1 hp).1)
            have : (K A 3).filter (· ∈ f p.1 ∩ f p.2) = f p.1 ∩ f p.2 := by
              ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [this]
  have hle_off : ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) ≤ #A * (#A - 1) := by
    calc ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2)
        ≤ ∑ _p ∈ A.offDiag, 1 := Finset.sum_le_sum fun p hp => by
            obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.1 hp
            exact card_inter_two_mul_add_le_one hA h2 h1 h2' hne
      _ = #(A.offDiag) := by simp
      _ = #A * (#A - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have h2le : ∀ z ∈ K A 3, 2 * (deg z - 1) ≤ deg z * (deg z - 1) := by
    intro z hz
    have hd := hdeg_pos z hz
    rcases (show deg z = 1 ∨ 2 ≤ deg z by omega) with h1 | h2'
    · simp [h1]
    · exact Nat.mul_le_mul_right _ h2'
  have hS2_eq : 2 * (#A * #A - #(K A 3)) = #A * (#A - 1) := by
    rw [heq, card_S_eq hA 2, card_K2 h2]
    have hdiv : 2 * Nat.choose #A 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #A).two_dvd
    have hleA : Nat.choose #A 2 + #A ≤ #A * #A := by
      cases hn : #A with
      | zero => simp
      | succ m =>
        rw [hn] at hdiv
        simp only [Nat.add_sub_cancel] at hdiv
        have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
        omega
    have hmulsub : #A * (#A - 1) = #A * #A - #A := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hsub1 : #A ≤ #A * #A := by nlinarith
    omega
  have hsum_sub : ∑ z ∈ K A 3, (deg z - 1) = #A * #A - #(K A 3) := by
    have : (∑ z ∈ K A 3, (deg z - 1)) + #(K A 3) = ∑ z ∈ K A 3, deg z := by
      have h1 : #(K A 3) = ∑ _z ∈ K A 3, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have := hdeg_pos z hz; omega
    omega
  have htight_pairs : ∑ z ∈ K A 3, deg z * (deg z - 1) = #A * (#A - 1) := by
    have hlow : #A * (#A - 1) ≤ ∑ z ∈ K A 3, deg z * (deg z - 1) := by
      rw [← hS2_eq, ← hsum_sub, Finset.mul_sum]
      exact Finset.sum_le_sum h2le
    omega
  have hdeg_le_2 : ∀ z ∈ K A 3, deg z ≤ 2 := by
    by_contra hbad
    push Not at hbad
    obtain ⟨z₀, hz₀, hgt2⟩ := hbad
    have hstrict : 2 * (deg z₀ - 1) < deg z₀ * (deg z₀ - 1) :=
      Nat.mul_lt_mul_of_pos_right hgt2 (by omega)
    have hlt_sum : ∑ z ∈ K A 3, 2 * (deg z - 1) < ∑ z ∈ K A 3, deg z * (deg z - 1) :=
      Finset.sum_lt_sum h2le ⟨z₀, hz₀, hstrict⟩
    rw [← Finset.mul_sum, hsum_sub, hS2_eq, htight_pairs] at hlt_sum
    omega
  have hall_meet : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → #(f a ∩ f b) = 1 := by
    by_contra hbad
    push Not at hbad
    obtain ⟨a₀, ha₀, b₀, hb₀, hne, hnot1⟩ := hbad
    have hlt1 : #(f a₀ ∩ f b₀) < 1 := by
      have hle1 := card_inter_two_mul_add_le_one hA h2 ha₀ hb₀ hne
      change #(f a₀ ∩ f b₀) ≤ 1 at hle1
      omega
    have hlt_sum : ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) < ∑ _p ∈ A.offDiag, 1 :=
      Finset.sum_lt_sum
        (fun p hp => card_inter_two_mul_add_le_one hA h2 (Finset.mem_offDiag.1 hp).1
          (Finset.mem_offDiag.1 hp).2.1 (Finset.mem_offDiag.1 hp).2.2)
        ⟨(a₀, b₀), Finset.mem_offDiag.2 ⟨ha₀, hb₀, hne⟩, hlt1⟩
    rw [← hsum_pairs, htight_pairs] at hlt_sum
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card] at hlt_sum
    rw [Nat.mul_sub_left_distrib, mul_one] at hlt_sum
    omega
  let E_set := A.filter fun a => a.val % 2 = 0
  let O_set := A.filter fun a => a.val % 2 = 1
  have hEO_sum : #E_set + #O_set = #A := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (fun a : ZMod (2 * M) => a.val % 2 = 0)
    have hcongr : (A.filter fun a => ¬ a.val % 2 = 0) = O_set :=
      Finset.filter_congr fun a _ => by omega
    rw [hcongr] at h; exact h
  have hpar_eq : ∀ a b u v : ZMod (2 * M), 2 * a + u = 2 * b + v → u.val % 2 = v.val % 2 := by
    intro a b u v heqv
    have hcast := congrArg (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)) heqv
    simp only [map_add, map_mul, map_ofNat] at hcast
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul, zero_add, zero_mul, zero_add] at hcast
    have hval := congrArg ZMod.val hcast
    have h1 : (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) u).val = u.val % 2 := by
      have h := congrArg (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)) (ZMod.natCast_zmod_val u)
      rw [map_natCast] at h
      rw [← h, ZMod.val_natCast]
    have h2' : (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) v).val = v.val % 2 := by
      have h := congrArg (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)) (ZMod.natCast_zmod_val v)
      rw [map_natCast] at h
      rw [← h, ZMod.val_natCast]
    rw [h1, h2'] at hval; exact hval
  -- Count ordered pairs (a, b) ∈ A.offDiag whose unique meeting point z = 2*a + u = 2*b + v has u ∈ E_set (resp. O_set)!
  -- First, for any fixed a ∈ A, the map b ↦ unique u ∈ A with 2*a + u ∈ f b is INJECTIVE on A.erase a!
  -- Why? Because if 2*a + u ∈ f b₁ and 2*a + u ∈ f b₂ (with b₁ ≠ b₂, both ≠ a), then deg(2*a + u) ≥ 3, contradicting hdeg_le_2!
  have h_uniq_u : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃! u ∈ A, 2 * a + u ∈ f b := by
    intro a ha b hb hab
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hall_meet a ha b hb hab)
    have hzmem : z ∈ f a ∩ f b := by rw [hz]; exact Finset.mem_singleton_self z
    rw [Finset.mem_inter, Finset.mem_image] at hzmem
    obtain ⟨⟨u, hu, rfl⟩, hzb⟩ := hzmem
    refine ⟨u, ⟨hu, hzb⟩, ?_⟩
    rintro u' ⟨hu', hu'b⟩
    have hz' : 2 * a + u' ∈ f a ∩ f b :=
      Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨u', hu', rfl⟩, hu'b⟩
    rw [hz, Finset.mem_singleton] at hz'
    exact add_left_cancel hz'
  -- For any fixed a ∈ A, at least #E_set - 1 elements b ∈ A.erase a meet f a at some u ∈ E_set!
  -- Because the map b ∈ A.erase a ↦ u(a, b) ∈ A is injective into A (card #A), so its image has card #A - 1,
  -- hence misses at most 1 element of A, hence hits at least #E_set - 1 elements of E_set!
  let M_ev := A.offDiag.filter fun p => ∃ u ∈ E_set, 2 * p.1 + u ∈ f p.2
  let M_od := A.offDiag.filter fun p => ∃ u ∈ O_set, 2 * p.1 + u ∈ f p.2
  have hMev_lo : #A * (#E_set - 1) ≤ #M_ev := by
    have hfiber : #M_ev = ∑ a ∈ A, #((A.erase a).filter fun b => ∃ u ∈ E_set, 2 * a + u ∈ f b) := by
      have h1 : M_ev = A.biUnion fun a => ((A.erase a).filter fun b => ∃ u ∈ E_set, 2 * a + u ∈ f b).image (fun b => (a, b)) := by
        ext ⟨a, b⟩
        simp only [M_ev, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb, hab⟩, hex⟩; exact ⟨a, ha, b, ⟨⟨hab.symm, hb⟩, hex⟩, rfl, rfl⟩
        · rintro ⟨a', ha', b', ⟨⟨hne, hb'⟩, hex⟩, rfl, rfl⟩; exact ⟨⟨ha', hb', hne.symm⟩, hex⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro a₁ _ a₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq'⟩ := hp2
        exact hne (Prod.mk.inj heq').1.symm
    rw [hfiber]
    calc #A * (#E_set - 1)
        = ∑ _a ∈ A, (#E_set - 1) := by simp
      _ ≤ ∑ a ∈ A, #((A.erase a).filter fun b => ∃ u ∈ E_set, 2 * a + u ∈ f b) := by
          refine Finset.sum_le_sum fun a ha => ?_
          -- Map each u ∈ E_set into (A.erase a) if ∃ b ∈ A.erase a with 2*a + u ∈ f b;
          -- Count non-hit u ∈ A: at most 1 (since image of b ↦ u(a, b) has card #A - 1 in A)!
          let hitU := A.filter fun u => ∃ b ∈ A.erase a, 2 * a + u ∈ f b
          have hhit_card : #A - 1 ≤ #hitU := by
            -- Injection from A.erase a to hitU via choosing u(a, b)
            have hex_fn : ∀ b ∈ A.erase a, ∃ u ∈ hitU, 2 * a + u ∈ f b := by
              intro b hb
              obtain ⟨hne, hbA⟩ := Finset.mem_erase.1 hb
              obtain ⟨u, ⟨huA, hufb⟩, _⟩ := h_uniq_u a ha b hbA hne.symm
              exact ⟨u, Finset.mem_filter.2 ⟨huA, b, hb, hufb⟩, hufb⟩
            choose g hg_mem hg_in using hex_fn
            have hginj : ∀ b₁ (hb₁ : b₁ ∈ A.erase a) b₂ (hb₂ : b₂ ∈ A.erase a),
                g b₁ hb₁ = g b₂ hb₂ → b₁ = b₂ := by
              intro b₁ hb₁ b₂ hb₂ heqg
              by_contra hne
              set z := 2 * a + g b₁ hb₁
              have hzK : z ∈ K A 3 := by
                rw [hK3]; exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨g b₁ hb₁, (Finset.mem_filter.1 (hg_mem b₁ hb₁)).1, rfl⟩⟩
              have h3 : ({a, b₁, b₂} : Finset (ZMod (2 * M))) ⊆ A.filter (fun x => z ∈ f x) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [Finset.mem_filter]
                rcases hx with hx | hx | hx
                · rw [hx]; exact ⟨ha, Finset.mem_image.2 ⟨g b₁ hb₁, (Finset.mem_filter.1 (hg_mem b₁ hb₁)).1, rfl⟩⟩
                · rw [hx]; exact ⟨(Finset.mem_erase.1 hb₁).2, hg_in b₁ hb₁⟩
                · rw [hx]; exact ⟨(Finset.mem_erase.1 hb₂).2, by change 2 * a + g b₁ hb₁ ∈ f b₂; rw [heqg]; exact hg_in b₂ hb₂⟩
              have hcard3 : #({a, b₁, b₂} : Finset (ZMod (2 * M))) = 3 := by
                have h1 : a ≠ b₁ := (Finset.mem_erase.1 hb₁).1.symm
                have h2'' : a ≠ b₂ := (Finset.mem_erase.1 hb₂).1.symm
                rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
                simp [h1, h2'']
              have hle2 := hdeg_le_2 z hzK
              have hge3 : 3 ≤ deg z := hcard3 ▸ Finset.card_le_card h3
              omega
            -- Card bound using attach
            have hsub : ((A.erase a).attach.image fun b => g b.1 b.2) ⊆ hitU := by
              intro u hu
              obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.1 hu
              exact hg_mem b hb
            have himg_card : #((A.erase a).attach.image fun b => g b.1 b.2) = #(A.erase a) := by
              rw [Finset.card_image_of_injective, Finset.card_attach]
              intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
              exact Subtype.ext (hginj b₁ hb₁ b₂ hb₂ h)
            have hle := Finset.card_le_card hsub
            rw [himg_card, Finset.card_erase_of_mem ha] at hle
            exact hle
          -- Also #(E_set ∩ hitU) ≤ #((A.erase a).filter fun b => ∃ u ∈ E_set, 2*a + u ∈ f b)
          -- via injective map u ∈ E_set ∩ hitU ↦ b(u)!
          have hehit_le : #(E_set ∩ hitU) ≤ #((A.erase a).filter fun b => ∃ u ∈ E_set, 2 * a + u ∈ f b) := by
            have hex_b : ∀ u ∈ E_set ∩ hitU, ∃ b ∈ (A.erase a).filter (fun b => ∃ u' ∈ E_set, 2 * a + u' ∈ f b),
                2 * a + u ∈ f b := by
              intro u hu
              rw [Finset.mem_inter] at hu
              obtain ⟨huE, huHit⟩ := hu
              obtain ⟨_, b, hb, hfb⟩ := Finset.mem_filter.1 huHit
              exact ⟨b, Finset.mem_filter.2 ⟨hb, u, huE, hfb⟩, hfb⟩
            choose gb hgb_mem hgb_in using hex_b
            have hsub : ((E_set ∩ hitU).attach.image fun u => gb u.1 u.2)
                ⊆ (A.erase a).filter (fun b => ∃ u ∈ E_set, 2 * a + u ∈ f b) := by
              intro b hb
              obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.1 hb
              exact hgb_mem u hu
            have hinj_gb : Function.Injective (fun u : {x // x ∈ E_set ∩ hitU} => gb u.1 u.2) := by
              intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heqb
              apply Subtype.ext
              have hb_mem := (Finset.mem_filter.1 (hgb_mem u₁ hu₁)).1
              obtain ⟨hne, hbA⟩ := Finset.mem_erase.1 hb_mem
              have hu₁A : u₁ ∈ A := (Finset.mem_filter.1 (Finset.mem_inter.1 hu₁).1).1
              have hu₂A : u₂ ∈ A := (Finset.mem_filter.1 (Finset.mem_inter.1 hu₂).1).1
              obtain ⟨w, _, hw_uniq⟩ := h_uniq_u a ha (gb u₁ hu₁) hbA hne.symm
              have h1 := hw_uniq u₁ ⟨hu₁A, hgb_in u₁ hu₁⟩
              have h2'' := hw_uniq u₂ ⟨hu₂A, by simpa [heqb] using hgb_in u₂ hu₂⟩
              exact h1.trans h2''.symm
            calc #(E_set ∩ hitU)
                = #((E_set ∩ hitU).attach.image fun u => gb u.1 u.2) := by
                    rw [Finset.card_image_of_injective _ hinj_gb, Finset.card_attach]
              _ ≤ #((A.erase a).filter fun b => ∃ u ∈ E_set, 2 * a + u ∈ f b) := Finset.card_le_card hsub
          have hinter_ge : #E_set - 1 ≤ #(E_set ∩ hitU) := by
            have h1 := Finset.card_union_add_card_inter E_set hitU
            have h2'' : #(E_set ∪ hitU) ≤ #A := Finset.card_le_card
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            omega
          omega
  -- Symmetrically, #A * (#O_set - 1) ≤ #M_od!
  have hMod_lo : #A * (#O_set - 1) ≤ #M_od := by
    have hfiber : #M_od = ∑ a ∈ A, #((A.erase a).filter fun b => ∃ u ∈ O_set, 2 * a + u ∈ f b) := by
      have h1 : M_od = A.biUnion fun a => ((A.erase a).filter fun b => ∃ u ∈ O_set, 2 * a + u ∈ f b).image (fun b => (a, b)) := by
        ext ⟨a, b⟩
        simp only [M_od, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb, hab⟩, hex⟩; exact ⟨a, ha, b, ⟨⟨hab.symm, hb⟩, hex⟩, rfl, rfl⟩
        · rintro ⟨a', ha', b', ⟨⟨hne, hb'⟩, hex⟩, rfl, rfl⟩; exact ⟨⟨ha', hb', hne.symm⟩, hex⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro a₁ _ a₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq'⟩ := hp2
        exact hne (Prod.mk.inj heq').1.symm
    rw [hfiber]
    calc #A * (#O_set - 1)
        = ∑ _a ∈ A, (#O_set - 1) := by simp
      _ ≤ ∑ a ∈ A, #((A.erase a).filter fun b => ∃ u ∈ O_set, 2 * a + u ∈ f b) := by
          refine Finset.sum_le_sum fun a ha => ?_
          let hitU := A.filter fun u => ∃ b ∈ A.erase a, 2 * a + u ∈ f b
          have hhit_card : #A - 1 ≤ #hitU := by
            have hex_fn : ∀ b ∈ A.erase a, ∃ u ∈ hitU, 2 * a + u ∈ f b := by
              intro b hb
              obtain ⟨hne, hbA⟩ := Finset.mem_erase.1 hb
              obtain ⟨u, ⟨huA, hufb⟩, _⟩ := h_uniq_u a ha b hbA hne.symm
              exact ⟨u, Finset.mem_filter.2 ⟨huA, b, hb, hufb⟩, hufb⟩
            choose g hg_mem hg_in using hex_fn
            have hginj : ∀ b₁ (hb₁ : b₁ ∈ A.erase a) b₂ (hb₂ : b₂ ∈ A.erase a),
                g b₁ hb₁ = g b₂ hb₂ → b₁ = b₂ := by
              intro b₁ hb₁ b₂ hb₂ heqg
              by_contra hne
              set z := 2 * a + g b₁ hb₁
              have hzK : z ∈ K A 3 := by
                rw [hK3]; exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨g b₁ hb₁, (Finset.mem_filter.1 (hg_mem b₁ hb₁)).1, rfl⟩⟩
              have h3 : ({a, b₁, b₂} : Finset (ZMod (2 * M))) ⊆ A.filter (fun x => z ∈ f x) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [Finset.mem_filter]
                rcases hx with hx | hx | hx
                · rw [hx]; exact ⟨ha, Finset.mem_image.2 ⟨g b₁ hb₁, (Finset.mem_filter.1 (hg_mem b₁ hb₁)).1, rfl⟩⟩
                · rw [hx]; exact ⟨(Finset.mem_erase.1 hb₁).2, hg_in b₁ hb₁⟩
                · rw [hx]; exact ⟨(Finset.mem_erase.1 hb₂).2, by change 2 * a + g b₁ hb₁ ∈ f b₂; rw [heqg]; exact hg_in b₂ hb₂⟩
              have hcard3 : #({a, b₁, b₂} : Finset (ZMod (2 * M))) = 3 := by
                have h1 : a ≠ b₁ := (Finset.mem_erase.1 hb₁).1.symm
                have h2'' : a ≠ b₂ := (Finset.mem_erase.1 hb₂).1.symm
                rw [Finset.card_insert_of_notMem, Finset.card_pair hne]; simp [h1, h2'']
              have hle2 := hdeg_le_2 z hzK
              have hge3 : 3 ≤ deg z := hcard3 ▸ Finset.card_le_card h3
              omega
            have hsub : ((A.erase a).attach.image fun b => g b.1 b.2) ⊆ hitU := by
              intro u hu; obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.1 hu; exact hg_mem b hb
            have himg_card : #((A.erase a).attach.image fun b => g b.1 b.2) = #(A.erase a) := by
              rw [Finset.card_image_of_injective, Finset.card_attach]
              intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h; exact Subtype.ext (hginj b₁ hb₁ b₂ hb₂ h)
            have hle := Finset.card_le_card hsub
            rw [himg_card, Finset.card_erase_of_mem ha] at hle; exact hle
          have hehit_le : #(O_set ∩ hitU) ≤ #((A.erase a).filter fun b => ∃ u ∈ O_set, 2 * a + u ∈ f b) := by
            have hex_b : ∀ u ∈ O_set ∩ hitU, ∃ b ∈ (A.erase a).filter (fun b => ∃ u' ∈ O_set, 2 * a + u' ∈ f b),
                2 * a + u ∈ f b := by
              intro u hu; rw [Finset.mem_inter] at hu
              obtain ⟨huO, huHit⟩ := hu; obtain ⟨_, b, hb, hfb⟩ := Finset.mem_filter.1 huHit
              exact ⟨b, Finset.mem_filter.2 ⟨hb, u, huO, hfb⟩, hfb⟩
            choose gb hgb_mem hgb_in using hex_b
            have hsub : ((O_set ∩ hitU).attach.image fun u => gb u.1 u.2)
                ⊆ (A.erase a).filter (fun b => ∃ u ∈ O_set, 2 * a + u ∈ f b) := by
              intro b hb; obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.1 hb; exact hgb_mem u hu
            have hinj_gb : Function.Injective (fun u : {x // x ∈ O_set ∩ hitU} => gb u.1 u.2) := by
              intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heqb; apply Subtype.ext
              have hb_mem := (Finset.mem_filter.1 (hgb_mem u₁ hu₁)).1
              obtain ⟨hne, hbA⟩ := Finset.mem_erase.1 hb_mem
              have hu₁A : u₁ ∈ A := (Finset.mem_filter.1 (Finset.mem_inter.1 hu₁).1).1
              have hu₂A : u₂ ∈ A := (Finset.mem_filter.1 (Finset.mem_inter.1 hu₂).1).1
              obtain ⟨w, _, hw_uniq⟩ := h_uniq_u a ha (gb u₁ hu₁) hbA hne.symm
              exact (hw_uniq u₁ ⟨hu₁A, hgb_in u₁ hu₁⟩).trans (hw_uniq u₂ ⟨hu₂A, by simpa [heqb] using hgb_in u₂ hu₂⟩).symm
            calc #(O_set ∩ hitU)
                = #((O_set ∩ hitU).attach.image fun u => gb u.1 u.2) := by
                    rw [Finset.card_image_of_injective _ hinj_gb, Finset.card_attach]
              _ ≤ #((A.erase a).filter fun b => ∃ u ∈ O_set, 2 * a + u ∈ f b) := Finset.card_le_card hsub
          have hinter_ge : #O_set - 1 ≤ #(O_set ∩ hitU) := by
            have h1 := Finset.card_union_add_card_inter O_set hitU
            have h2'' : #(O_set ∪ hitU) ≤ #A := Finset.card_le_card
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            omega
          omega
  -- Upper bound on #M_ev (and #M_od): each (a, b) ∈ M_ev gives unique (u, v) ∈ E_set.offDiag
  -- with 2*(a - b) = v - u! And for each (u, v) ∈ E_set.offDiag, at most 2 pairs (a, b) ∈ A.offDiag
  -- satisfy 2*(a - b) = v - u (because 2*d = c in ZMod (2*M) has ≤ 2 solutions d, and each d ≠ 0
  -- determines at most 1 ordered pair (a, b) ∈ A.offDiag by pair_sum_inj)!
  have hM_hi : ∀ (C : Finset (ZMod (2 * M))), C ⊆ A →
      (∀ u ∈ C, ∀ v ∈ A, ∀ a b : ZMod (2 * M), 2 * a + u = 2 * b + v → v ∈ C) →
      #(A.offDiag.filter fun p => ∃ u ∈ C, 2 * p.1 + u ∈ f p.2) ≤ 2 * #(C.offDiag) := by
    intro C hCA hCpar
    let MC := A.offDiag.filter fun p => ∃ u ∈ C, 2 * p.1 + u ∈ f p.2
    -- Map p = (a, b) ∈ MC to (u, v) ∈ C.offDiag!
    have hex_uv : ∀ p ∈ MC, ∃ q ∈ C.offDiag, 2 * p.1 + q.1 = 2 * p.2 + q.2 := by
      intro ⟨a, b⟩ hp
      obtain ⟨hp_off, u, huC, hufb⟩ := Finset.mem_filter.1 hp
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp_off
      obtain ⟨v, hvA, hv_eq⟩ := Finset.mem_image.1 hufb
      have hvC : v ∈ C := hCpar u huC v hvA a b hv_eq.symm
      have huv_ne : u ≠ v := by
        intro huv; subst huv
        have : 2 * a = 2 * b := by linear_combination -hv_eq
        exact hab (h2 ha hb this)
      exact ⟨(u, v), Finset.mem_offDiag.2 ⟨huC, hvC, huv_ne⟩, hv_eq.symm⟩
    -- Count by fibers over q ∈ C.offDiag: each fiber has size ≤ 2!
    have hcard_le : #MC ≤ ∑ q ∈ C.offDiag, #(MC.filter fun p => 2 * p.1 + q.1 = 2 * p.2 + q.2) := by
      have hsub : MC ⊆ C.offDiag.biUnion fun q => MC.filter fun p => 2 * p.1 + q.1 = 2 * p.2 + q.2 := by
        intro p hp
        obtain ⟨q, hq, heq_q⟩ := hex_uv p hp
        exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨hp, heq_q⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    refine le_trans hcard_le ?_
    calc ∑ q ∈ C.offDiag, #(MC.filter fun p => 2 * p.1 + q.1 = 2 * p.2 + q.2)
        ≤ ∑ _q ∈ C.offDiag, 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          -- If p₁, p₂, p₃ ∈ fiber, then d_i = p_i.1 - p_i.2 satisfy 2*d_i = q.2 - q.1 in ZMod (2*M)!
          -- In ZMod (2*M), 2*d₁ = 2*d₂ implies d₁ = d₂ or d₁ = d₂ + M!
          -- So among ANY 3 elements p₁, p₂, p₃ of the fiber, two have the SAME difference d_i = d_j!
          -- And if a₁ - b₁ = a₂ - b₂ (with a₁ ≠ b₁), then a₁ + b₂ = a₂ + b₁, so pair_sum_inj forces
          -- (a₁ = a₂ ∧ b₁ = b₂) OR (a₁ = b₁, impossible)!
          let fib := MC.filter fun p => 2 * p.1 + q.1 = 2 * p.2 + q.2
          change #fib ≤ 2
          by_cases hemp : fib = ∅
          · rw [hemp]; simp
          · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
            have h0eq := (Finset.mem_filter.1 hp₀).2
            let d₀ : ZMod (2 * M) := p₀.1 - p₀.2
            have hsub_two : (fib.image fun p => p.1 - p.2) ⊆ ({d₀, d₀ + (M : ZMod (2 * M))} : Finset (ZMod (2 * M))) := by
              intro d hd
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
              have hpeq := (Finset.mem_filter.1 hp).2
              have h2d : 2 * ((p.1 - p.2) - d₀) = 0 := by linear_combination hpeq - h0eq
              have hzero_or_M : ∀ x : ZMod (2 * M), 2 * x = 0 → x = 0 ∨ x = (M : ZMod (2 * M)) := by
                intro x hx
                have hmod : 2 * x.val ≡ 0 [MOD 2 * M] := by
                  rw [← ZMod.natCast_eq_natCast_iff]; simpa using hx
                have hxlt := ZMod.val_lt x
                rw [Nat.ModEq, Nat.zero_mod] at hmod
                have hdvd : 2 * M ∣ 2 * x.val := Nat.dvd_of_mod_eq_zero hmod
                have hMdvd : M ∣ x.val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 hdvd
                obtain ⟨q', hq'⟩ := hMdvd
                have hq'lt : q' < 2 := by
                  by_contra hge2
                  have : 2 * M ≤ M * q' := by nlinarith
                  omega
                rcases (show q' = 0 ∨ q' = 1 by omega) with rfl | rfl
                · left; exact ZMod.val_injective _ (by simpa using hq')
                · right; exact ZMod.val_injective _ (by
                    rw [hq', mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])
              rcases hzero_or_M ((p.1 - p.2) - d₀) h2d with h0 | hM'
              · simp [sub_eq_zero.1 h0]
              · simp [sub_eq_iff_eq_add.1 hM', add_comm]
            have hinj_diff : Set.InjOn (fun p : ZMod (2 * M) × ZMod (2 * M) => p.1 - p.2) (fib : Set _) := by
              intro p₁ hp₁ p₂ hp₂ hdiff
              have h1 := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp₁).1).1
              have h2'' := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp₂).1).1
              have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by linear_combination hdiff
              rcases pair_sum_inj hA h2 h1.1 h2''.2.1 h2''.1 h1.2.1 hsum with ⟨ha, hb⟩ | ⟨ha, _⟩
              · exact Prod.ext ha hb.symm
              · exact absurd ha h1.2.2
            calc #fib = #(fib.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn hinj_diff).symm
              _ ≤ #({d₀, d₀ + (M : ZMod (2 * M))} : Finset (ZMod (2 * M))) := Finset.card_le_card hsub_two
              _ ≤ 2 := Finset.card_le_two
      _ = 2 * #(C.offDiag) := by simp [mul_comm]
  have hMev_hi : #M_ev ≤ 2 * #(E_set.offDiag) := hM_hi E_set (Finset.filter_subset _ _) (fun u hu v hv a b heqv =>
    Finset.mem_filter.2 ⟨hv, (hpar_eq a b u v heqv).symm.trans (Finset.mem_filter.1 hu).2⟩)
  have hMod_hi : #M_od ≤ 2 * #(O_set.offDiag) := hM_hi O_set (Finset.filter_subset _ _) (fun u hu v hv a b heqv =>
    Finset.mem_filter.2 ⟨hv, (hpar_eq a b u v heqv).symm.trans (Finset.mem_filter.1 hu).2⟩)
  -- Also M_ev and M_od are disjoint subsets of A.offDiag, and EVERY p ∈ A.offDiag lies in M_ev ∪ M_od!
  have hM_cover : #(A.offDiag) ≤ #M_ev + #M_od := by
    have hsub : A.offDiag ⊆ M_ev ∪ M_od := by
      intro p hp
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
      obtain ⟨u, ⟨huA, hufb⟩, _⟩ := h_uniq_u p.1 ha p.2 hb hab
      rw [Finset.mem_union]
      rcases Nat.mod_two_eq_zero_or_one u.val with h0 | h1
      · left; exact Finset.mem_filter.2 ⟨hp, u, Finset.mem_filter.2 ⟨huA, h0⟩, hufb⟩
      · right; exact Finset.mem_filter.2 ⟨hp, u, Finset.mem_filter.2 ⟨huA, h1⟩, hufb⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Put the 3 inequalities together in pure arithmetic!
  -- #A * (e - 1) ≤ 2 * e * (e - 1)  ==>  #A ≤ 2 * e (since e ≥ 2)
  -- #A * (o - 1) ≤ 2 * o * (o - 1)  ==>  #A ≤ 2 * o (since o ≥ 2)
  -- Since e + o = #A, this forces e = o = #A / 2!
  -- AND #A * (#A - 1) = #(A.offDiag) ≤ #M_ev + #M_od ≤ 2*(e*(e-1) + o*(o-1)) = 4*e*(e-1) = 2*#A*(e-1) = #A*(#A - 2), CONTRADICTION!!
  rw [Finset.offDiag_card] at hMev_hi hMod_hi hM_cover
  have h1 : #A * (#E_set - 1) ≤ 2 * (#E_set * (#E_set - 1)) := by
    have : #E_set * #E_set - #E_set = #E_set * (#E_set - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have h2'' : #A * (#O_set - 1) ≤ 2 * (#O_set * (#O_set - 1)) := by
    have : #O_set * #O_set - #O_set = #O_set * (#O_set - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have he'2 : 2 ≤ #E_set := he
  have ho'2 : 2 ≤ #O_set := ho
  have hAe : #A ≤ 2 * #E_set := by
    have h1' : #A * (#E_set - 1) ≤ (2 * #E_set) * (#E_set - 1) := by rw [mul_assoc]; exact h1
    exact Nat.le_of_mul_le_mul_right h1' (by omega)
  have hAo : #A ≤ 2 * #O_set := by
    have h2' : #A * (#O_set - 1) ≤ (2 * #O_set) * (#O_set - 1) := by rw [mul_assoc]; exact h2''
    exact Nat.le_of_mul_le_mul_right h2' (by omega)
  have heo : #E_set = #O_set := by omega
  have hA2e : #A = 2 * #E_set := by omega
  have hcov : #A * (#A - 1) ≤ 2 * (#E_set * (#E_set - 1)) + 2 * (#O_set * (#O_set - 1)) := by
    have ha' : #A * #A - #A = #A * (#A - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    have he' : #E_set * #E_set - #E_set = #E_set * (#E_set - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    have ho' : #O_set * #O_set - #O_set = #O_set * (#O_set - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hA2e, heo] at hcov
  have hkill : 2 * #O_set * (2 * #O_set - 1) = 4 * (#O_set * (#O_set - 1)) + 2 * #O_set := by
    cases ho' : #O_set with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this]; ring
  omega

/-- **Balanced even modulus without antipodal pairs from `MLG`:**
Balanced even modulus `2 * M` with `InjOn (2*·) A` satisfies `2 ^ #A ≤ 2 * M`. -/
theorem bal_no_anti_of_MLG (hMLG : MLG) :
    ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      6 ≤ #A → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M := by
  classical
  intro M hM A h6 h0 h2 he ho hA
  have : NeZero (2 * M) := ⟨by omega⟩
  have hsurp : #(S A 2) + 1 ≤ #(K A 3) := card_K3_balanced_even hM hA h2 he ho
  have hlayer := card_S_ge_of_MLG h0 hA h2 hMLG 1 (fun _ => hsurp)
  let j := #A / 2
  have hj3 : 3 ≤ j := by omega
  have hnj3 : 3 ≤ #A - j := by omega
  have hL1 := hlayer j (by omega) (by omega)
  have hL2 := hlayer (#A - j) (by omega) (by omega)
  simp only [hj3, hnj3, ite_true] at hL1 hL2
  have hdual : #(S A j) + #(S A (#A - j)) ≤ 2 * M + Nat.choose #A j := by
    have h1 := card_S_add_card_K_le hA (j := j) (by omega)
    have h2' := card_S_eq hA (#A - j)
    rw [Nat.choose_symm (by omega : j ≤ #A)] at h2'
    omega
  have hsym := Fsum_add_symm #A j (by omega)
  have hpow2 : 2 ≤ 2 ^ #A := by
    have : 2 ^ 1 ≤ 2 ^ #A := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- **Milestone 1D (Tight odd core tail from `MLG`):**
Exact input needed by `R2 §3` (for `R1.H3` and antipodal `R1.H2.R1.{H2, H3}`):
on a tight odd core `B ⊂ ZMod (2^m - 1)` of size `m ≥ 2`, `#(S B (m - 1)) ≥ 2^m - 2`! -/
theorem tight_odd_tail_of_MLG (hMLG : MLG) {m : ℕ} (hm : 2 ≤ m) {B : Finset (ZMod (2 ^ m - 1))}
    (hcard : #B = m) (h0 : (0 : ZMod (2 ^ m - 1)) ∈ B) (hB : IsValidMod B) :
    2 ^ m - 2 ≤ #(S B (m - 1)) := by
  classical
  have hpos : 0 < 2 ^ m - 1 := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  have hodd : (2 ^ m - 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  have h2inj : Set.InjOn (fun x : ZMod (2 ^ m - 1) => 2 * x) (B : Set (ZMod (2 ^ m - 1))) := by
    intro x _ y _ hxy
    have hcop : Nat.Coprime 2 (2 ^ m - 1) := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
    exact ((ZMod.isUnit_iff_coprime 2 (2 ^ m - 1)).2 hcop).mul_left_cancel hxy
  have hlayer := card_S_ge_of_MLG h0 hB h2inj hMLG 0 (fun _ => by simpa using card_K3 hB h2inj)
  have hL := hlayer (m - 1) (by omega) (by omega)
  rw [hcard] at hL
  simp only [ite_self, add_zero] at hL
  have hF : Fsum m (m - 1) = 2 ^ m - 2 := by
    have hsym := Fsum_add_symm m 1 (by omega)
    have hF1 : Fsum m 1 = m := by simp [Fsum, Nat.choose_one_right]
    rw [hF1, Nat.choose_one_right] at hsym
    have : 2 ≤ 2 ^ m := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
    omega
  omega

/-
## 7. Milestone 2A — `MLG_upto`, Tight Odd Core Structure, Tree Theorem,
`R1.H2.R1.H3`, and Degree-`(m+2)` Parity Coverage
-/

/-- Bounded-size form of `MLG` (`#A ≤ nmax`, `N ≤ 2 ^ #A - 1`) — exact form needed by `root_of_MLG_upto`! -/
def MLG_upto (nmax : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    #A ≤ nmax → N ≤ 2 ^ #A - 1 → (0 : ZMod N) ∈ A → IsValidMod A →
    Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    ∀ j : ℕ, 4 ≤ j → j < #A → #(S A (j - 1)) ≤ #(K A j)

lemma MLG_to_upto (hMLG : MLG) (nmax : ℕ) : MLG_upto nmax :=
  fun N _ A _ _ h0 hA h2 j hj4 hjn => hMLG N A h0 hA h2 j hj4 hjn

lemma MLG_upto_mono {m n : ℕ} (hmn : m ≤ n) (h : MLG_upto n) : MLG_upto m :=
  fun N _ A hAm hNle h0 hA h2 j hj4 hjn => h N A (le_trans hAm hmn) hNle h0 hA h2 j hj4 hjn

lemma MLG_upto_four : MLG_upto 4 := by
  intro N _ A hA4 _ _ _ _ j hj4 hjn; omega

/-- Inductive layer lower bound from `MLG_upto #A`. -/
lemma card_S_ge_of_MLG_upto {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hNle : N ≤ 2 ^ #A - 1) (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    (hMLG : MLG_upto #A) (d : ℕ) (hd : 3 < #A → #(S A 2) + d ≤ #(K A 3)) :
    ∀ j : ℕ, 1 ≤ j → j < #A → Fsum #A j + (if 3 ≤ j then d else 0) ≤ #(S A j) := by
  intro j hj1 hjn
  induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [Fsum, card_S1]
    · rcases k with _ | k
      · have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
        simp [Fsum, Nat.choose_one_right]; omega
      · rcases k with _ | k
        · have hS3 : #(S A 3) = Nat.choose #A 3 + #(K A 3) := card_S_eq hA 3
          have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
          have hd' := hd hjn
          simp [Fsum, Nat.choose_one_right] at *
          omega
        · have hprev := ih (by omega) (by omega)
          have hstep := hMLG N A (le_refl _) hNle h0 hA h2 (k + 4) (by omega) hjn
          have hS := card_S_eq hA (k + 4)
          change Fsum #A (k + 3) + (if 3 ≤ k + 3 then d else 0) ≤ #(S A (k + 3)) at hprev
          change Fsum #A (k + 4) + (if 3 ≤ k + 4 then d else 0) ≤ #(S A (k + 4))
          simp only [show k + 4 - 1 = k + 3 by omega] at hstep
          simp only [show 3 ≤ k + 3 by omega, show 3 ≤ k + 4 by omega, ite_true] at hprev ⊢
          have hF : Fsum #A (k + 4) = Fsum #A (k + 3) + Nat.choose #A (k + 4) := rfl
          rw [hF]
          omega

/-- Odd-modulus bound `2^n ≤ N + 1` under `MLG_upto nmax`. -/
theorem odd_of_MLG_upto {nmax : ℕ} (hMLG : MLG_upto nmax) :
    ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1 := by
  classical
  intro n N hnmax hodd A hcard hA
  by_cases hn : n ≤ 6
  · exact odd_uncond_le_6 n N hn hodd A hcard hA
  · have hNpos : 0 < N := by omega
    have : NeZero N := ⟨by omega⟩
    obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    let B := A.image fun a => a + (-a₀)
    have hBcard : #B = n := by rw [Finset.card_image_of_injective _ (add_left_injective _), hcard]
    have hB0 : (0 : ZMod N) ∈ B := Finset.mem_image.2 ⟨a₀, ha₀, add_neg_cancel a₀⟩
    have hBvalid : IsValidMod B := isValidMod_translate (-a₀) hA
    have h2inj : Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)) := by
      intro x _ y _ hxy
      have hcop : Nat.Coprime 2 N := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
      exact ((ZMod.isUnit_iff_coprime 2 N).2 hcop).mul_left_cancel hxy
    by_contra hltN; push Not at hltN
    have hNle : N ≤ 2 ^ #B - 1 := by rw [hBcard]; omega
    have hlayer := card_S_ge_of_MLG_upto hNle hB0 hBvalid h2inj (MLG_upto_mono (by omega) hMLG) 0
      (fun _ => by simpa using card_K3 hBvalid h2inj)
    let j := n / 2
    have hL1 := hlayer j (by omega) (by omega)
    have hL2 := hlayer (n - j) (by omega) (by omega)
    rw [hBcard] at hL1 hL2
    simp only [ite_self, add_zero] at hL1 hL2
    have hdual : #(S B j) + #(S B (n - j)) ≤ N + Nat.choose n j := by
      have h1 := card_S_add_card_K_le hBvalid (j := j) (by omega)
      have h2 := card_S_eq hBvalid (#B - j)
      rw [hBcard] at h1 h2
      rw [Nat.choose_symm (by omega : j ≤ n)] at h2
      omega
    have hsym := Fsum_add_symm n j (by omega)
    have hpow2 : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n); omega
    have hge : 2 ^ n - 2 ≤ N := by omega
    have h2ev : 2 ^ n % 2 = 0 := by have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega); omega
    omega

/-- Balanced even without antipodal pair under `MLG_upto nmax` for ALL `#A ≥ 4`
(unconditional for `#A = 4, 5` via `card_K3_balanced_even` + duality!). -/
theorem bal_no_anti_of_MLG_upto {nmax : ℕ} (hMLG : MLG_upto nmax) :
    ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      #A ≤ nmax → 4 ≤ #A → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M := by
  classical
  intro M hM A hnmax h4 h0 h2 he ho hA
  have : NeZero (2 * M) := ⟨by omega⟩
  have hsurp : #(S A 2) + 1 ≤ #(K A 3) := card_K3_balanced_even hM hA h2 he ho
  by_cases h6 : 6 ≤ #A
  · by_contra hltM; push Not at hltM
    have hNle : 2 * M ≤ 2 ^ #A - 1 := by omega
    have hlayer := card_S_ge_of_MLG_upto hNle h0 hA h2 (MLG_upto_mono hnmax hMLG) 1 (fun _ => hsurp)
    let j := #A / 2
    have hj3 : 3 ≤ j := by omega
    have hnj3 : 3 ≤ #A - j := by omega
    have hL1 := hlayer j (by omega) (by omega)
    have hL2 := hlayer (#A - j) (by omega) (by omega)
    simp only [hj3, hnj3, ite_true] at hL1 hL2
    have hdual : #(S A j) + #(S A (#A - j)) ≤ 2 * M + Nat.choose #A j := by
      have h1 := card_S_add_card_K_le hA (j := j) (by omega)
      have h2' := card_S_eq hA (#A - j)
      rw [Nat.choose_symm (by omega : j ≤ #A)] at h2'
      omega
    have hsym := Fsum_add_symm #A j (by omega)
    have hpow2 : 2 ≤ 2 ^ #A := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ #A); omega
    omega
  · -- Unconditional `#A = 4` or `#A = 5`!
    have hS1 : #(S A 1) = #A := card_S1 A
    have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
    rcases (show #A = 4 ∨ #A = 5 by omega) with hA4 | hA5
    · have hd := card_S_add_card_K_le hA (j := 1) (by omega)
      rw [hA4] at hS1 hS2 hd ⊢
      have hc2 : Nat.choose 4 2 = 6 := by decide
      rw [hc2] at hS2
      norm_num at hd ⊢; omega
    · have hd := card_S_add_card_K_le hA (j := 2) (by omega)
      rw [hA5] at hS2 hd ⊢
      have hc2 : Nat.choose 5 2 = 10 := by decide
      rw [hc2] at hS2
      norm_num at hd ⊢; omega

/-- Tight odd core tail `#(S B (m - 1)) ≥ 2^m - 2` under `MLG_upto m`. -/
theorem tight_odd_tail_of_MLG_upto {m : ℕ} (hMLG : MLG_upto m) (hm : 2 ≤ m)
    {B : Finset (ZMod (2 ^ m - 1))} (hcard : #B = m)
    (h0 : (0 : ZMod (2 ^ m - 1)) ∈ B) (hB : IsValidMod B) :
    2 ^ m - 2 ≤ #(S B (m - 1)) := by
  classical
  have hpos : 0 < 2 ^ m - 1 := by have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  have hodd : (2 ^ m - 1) % 2 = 1 := by have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega); omega
  have h2inj : Set.InjOn (fun x : ZMod (2 ^ m - 1) => 2 * x) (B : Set (ZMod (2 ^ m - 1))) := by
    intro x _ y _ hxy
    have hcop : Nat.Coprime 2 (2 ^ m - 1) := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
    exact ((ZMod.isUnit_iff_coprime 2 (2 ^ m - 1)).2 hcop).mul_left_cancel hxy
  have hlayer := card_S_ge_of_MLG_upto (by rw [hcard]) h0 hB h2inj (MLG_upto_mono (by omega) hMLG) 0
    (fun _ => by simpa using card_K3 hB h2inj)
  have hL := hlayer (m - 1) (by omega) (by omega)
  rw [hcard] at hL
  simp only [ite_self, add_zero] at hL
  have hF : Fsum m (m - 1) = 2 ^ m - 2 := by
    have hsym := Fsum_add_symm m 1 (by omega)
    have hF1 : Fsum m 1 = m := by simp [Fsum, Nat.choose_one_right]
    rw [hF1, Nat.choose_one_right] at hsym
    have : 2 ≤ 2 ^ m := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
    omega
  omega

/-- Adding `0 ∈ B` preserves `S B k ⊆ S B (k + 1)`. -/
lemma S_subset_S_succ {N : ℕ} {B : Finset (ZMod N)} (h0 : (0 : ZMod N) ∈ B) (k : ℕ) :
    S B k ⊆ S B (k + 1) := by
  intro x hx
  simp only [S, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨x, hx, 0, h0, add_zero x⟩

lemma S_mono {N : ℕ} {B : Finset (ZMod N)} (h0 : (0 : ZMod N) ∈ B) {j k : ℕ} (hjk : j ≤ k) :
    S B j ⊆ S B k := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (S_subset_S_succ h0 _)

lemma S_add_mem {N : ℕ} {B : Finset (ZMod N)} {j k : ℕ} {x y : ZMod N}
    (hx : x ∈ S B j) (hy : y ∈ S B k) : x + y ∈ S B (j + k) := by
  rw [mem_S_iff] at hx hy ⊢
  obtain ⟨m₁, hm₁c, hm₁s⟩ := hx
  obtain ⟨m₂, hm₂c, hm₂s⟩ := hy
  refine ⟨fun a => m₁ a + m₂ a, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, hm₁c, hm₂c]
  · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, hm₁s, hm₂s]

/-- Tight odd core full coverage: every `g : ZMod (2^m - 1)` lies in `S B m`. -/
theorem tight_odd_full_of_MLG_upto {m : ℕ} (hMLG : MLG_upto m) (hm : 2 ≤ m)
    {B : Finset (ZMod (2 ^ m - 1))} (hcard : #B = m)
    (h0 : (0 : ZMod (2 ^ m - 1)) ∈ B) (hB : IsValidMod B) :
    ∀ g : ZMod (2 ^ m - 1), g ∈ S B m := by
  classical
  have hpos : 0 < 2 ^ m - 1 := by have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  have hodd : (2 ^ m - 1) % 2 = 1 := by have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega); omega
  have h2inj : Set.InjOn (fun x : ZMod (2 ^ m - 1) => 2 * x) (B : Set (ZMod (2 ^ m - 1))) := by
    intro x _ y _ hxy
    have hcop : Nat.Coprime 2 (2 ^ m - 1) := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
    exact ((ZMod.isUnit_iff_coprime 2 (2 ^ m - 1)).2 hcop).mul_left_cancel hxy
  have hlayer := card_S_ge_of_MLG_upto (by rw [hcard]) h0 hB h2inj (MLG_upto_mono (by omega) hMLG) 0
    (fun _ => by simpa using card_K3 hB h2inj)
  let j := m / 2
  have hL1 := hlayer j (by omega) (by omega)
  have hL2 := hlayer (m - j) (by omega) (by omega)
  rw [hcard] at hL1 hL2
  simp only [ite_self, add_zero] at hL1 hL2
  have hsym := Fsum_add_symm m j (by omega)
  have hch : 2 ≤ Nat.choose m j := by
    have hj1 : 1 ≤ j := by omega
    have hjm : j ≤ m - 1 := by omega
    have h1 : 1 ≤ Nat.choose (m - 1) (j - 1) := Nat.choose_pos (by omega)
    have h2' : 1 ≤ Nat.choose (m - 1) j := Nat.choose_pos (by omega)
    have hrec : Nat.choose m j = Nat.choose (m - 1) (j - 1) + Nat.choose (m - 1) j := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, show j = (j - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, show (j - 1).succ = j by omega]
    omega
  have hsum_gt : 2 ^ m - 1 < #(S B j) + #(S B (m - j)) := by
    have : 2 ≤ 2 ^ m := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
    omega
  intro g
  let R := (S B (m - j)).image fun y => g - y
  have hRcard : #R = #(S B (m - j)) := Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.1 h)
  have hnonempty : (S B j ∩ R).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (S B j) R := Finset.disjoint_iff_inter_eq_empty.2 hemp
    have hle : #(S B j ∪ R) ≤ 2 ^ m - 1 := by
      have := (S B j ∪ R).card_le_univ
      rwa [ZMod.card] at this
    rw [Finset.card_union_of_disjoint hdisj, hRcard] at hle
    omega
  obtain ⟨x, hx⟩ := hnonempty
  rw [Finset.mem_inter, Finset.mem_image] at hx
  obtain ⟨hxS, y, hyS, hy_eq⟩ := hx
  have hg : g = x + y := by linear_combination hy_eq
  rw [hg]
  have hmem := S_add_mem hxS hyS
  rwa [show j + (m - j) = m by omega] at hmem

/-- Self-contained affine bijection preserves validity. -/
lemma isValidMod_affine {N : ℕ} (u c : ZMod N) (hu : Function.Injective fun x : ZMod N => u * x)
    {A : Finset (ZMod N)} (hA : IsValidMod A) :
    IsValidMod (A.image fun a => u * a + c) := by
  classical
  have hinj : Set.InjOn (fun a : ZMod N => u * a + c) (A : Set (ZMod N)) :=
    fun _ _ _ _ e => hu (add_right_cancel e)
  intro m hsize hsum t ht
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at hsize
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at hsum
  apply hA (fun b => m (u * b + c)) hsize _ a ha
  apply hu
  have heq : u * (∑ b ∈ A, (m (u * b + c) : ZMod N) * b) +
      (∑ b ∈ A, (m (u * b + c) : ZMod N)) * c = u * (∑ b ∈ A, b) + (#A : ZMod N) * c := by
    calc _ = ∑ b ∈ A, (m (u * b + c) : ZMod N) * (u * b + c) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b ∈ A, (u * b + c) := hsum
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  rw [← Nat.cast_sum, hsize] at heq
  exact add_right_cancel heq

/-- Self-contained anchored subset-sum injection (for any `z ∈ A`). -/
lemma anchored_subset_sums_inj {N : ℕ} {A : Finset (ZMod N)} {z : ZMod N}
    (hz : z ∈ A) (hA : IsValidMod A) :
    Set.InjOn (fun B : Finset (ZMod N) => ∑ a ∈ B, (a - z))
      (↑(A.erase z).powerset : Set (Finset (ZMod N))) := by
  classical
  intro B hB C hC heq
  wlog hcard : #B ≤ #C generalizing B C
  · exact (this hC hB heq.symm (by omega)).symm
  have hB : B ⊆ A.erase z := Finset.mem_powerset.1 hB
  have hC : C ⊆ A.erase z := Finset.mem_powerset.1 hC
  change ∑ a ∈ B, (a - z) = ∑ a ∈ C, (a - z) at heq
  let q (T : Finset (ZMod N)) (a : ZMod N) : ℕ := if a ∈ T then 1 else 0
  let e (a : ZMod N) : ℕ := if a = z then #C - #B else 0
  let m (a : ZMod N) : ℕ := (1 - q C a) + q B a + e a
  have hp (a) : m a + q C a = 1 + q B a + e a := by
    by_cases ha : a ∈ C <;> simp [m, q, ha, add_left_comm, add_comm]
  have hq (T : Finset (ZMod N)) (hTA : T ⊆ A) : ∑ a ∈ A, q T a = #T := by
    calc _ = ∑ a ∈ T, q T a := (Finset.sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = #T := by simp [q]
  have he : ∑ a ∈ A, e a = #C - #B := by
    rw [Finset.sum_eq_single_of_mem z hz (fun a _ h => by simp [e, h])]; simp [e]
  have hn : ∑ a ∈ A, m a = #A := by
    have h := Finset.sum_congr (s₁ := A) rfl (fun a _ => hp a)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [hq C (hC.trans (Finset.erase_subset _ _)), hq B (hB.trans (Finset.erase_subset _ _)), he] at h
    omega
  have hweight (T : Finset (ZMod N)) (hTA : T ⊆ A) :
      ∑ a ∈ A, (q T a : ZMod N) * (a - z) = ∑ a ∈ T, (a - z) := by
    calc _ = ∑ a ∈ T, (q T a : ZMod N) * (a - z) :=
          (Finset.sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = _ := Finset.sum_congr rfl (fun a h => by simp [q, h])
  have hew : ∑ a ∈ A, (e a : ZMod N) * (a - z) = 0 :=
    Finset.sum_eq_zero fun a _ => by by_cases h : a = z <;> simp [e, h]
  have hshift : ∑ a ∈ A, (m a : ZMod N) * (a - z) = ∑ a ∈ A, (a - z) := by
    have h := Finset.sum_congr (s₁ := A) rfl
      (fun a _ => congrArg (fun k : ℕ => (k : ZMod N) * (a - z)) (hp a))
    push_cast at h
    simp only [add_mul, Finset.sum_add_distrib, one_mul] at h
    rw [hweight C (hC.trans (Finset.erase_subset _ _)), hweight B (hB.trans (Finset.erase_subset _ _)),
      hew, add_zero, heq] at h
    exact add_right_cancel h
  have hw : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, hn,
      Finset.sum_const, nsmul_eq_mul] at hshift
    exact sub_left_inj.1 hshift
  have hall := hA m hn hw
  ext a
  by_cases hb : a ∈ B <;> by_cases hc : a ∈ C
  · simp [hb, hc]
  · have hA' := Finset.mem_of_mem_erase (hB hb)
    have hne := Finset.ne_of_mem_erase (hB hb)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · have hA' := Finset.mem_of_mem_erase (hC hc)
    have hne := Finset.ne_of_mem_erase (hC hc)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · simp [hb, hc]

/-- General `|K A 3| = |S A 2|` equality structure in ANY `ZMod N`:
(1) every `z ∈ K A 3` lies in AT MOST 2 translates `2*a + A` (`deg z ≤ 2`);
(2) every pair `a ≠ b ∈ A` has `#((2*a + A) ∩ (2*b + A)) = 1`. -/
lemma tight_K3_structure {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    (heq : #(K A 3) = #(S A 2)) :
    (∀ z ∈ K A 3, #(A.filter fun a => z ∈ A.image fun u => (2 : ZMod N) * a + u) ≤ 2) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      #((A.image fun u => (2 : ZMod N) * a + u) ∩ (A.image fun u => (2 : ZMod N) * b + u)) = 1) := by
  classical
  let f : ZMod N → Finset (ZMod N) := fun a => A.image fun u => 2 * a + u
  have hK3 : K A 3 = A.biUnion f := by
    ext z
    simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
      Finset.mem_biUnion, Finset.mem_image, f]
    have hS1 : S A 1 = A := by ext w; simp [S]
    rw [hS1]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, u, hu, rfl⟩; exact ⟨a, ha, u, hu, rfl⟩
    · rintro ⟨a, ha, u, hu, rfl⟩; exact ⟨2 * a, ⟨a, ha, rfl⟩, u, hu, rfl⟩
  let deg : ZMod N → ℕ := fun z => #(A.filter fun a => z ∈ f a)
  have hsum_deg : ∑ z ∈ K A 3, deg z = #A * #A := by
    calc ∑ z ∈ K A 3, deg z
        = ∑ z ∈ K A 3, ∑ a ∈ A, (if z ∈ f a then 1 else 0) :=
            Finset.sum_congr rfl fun z _ => by simp [deg, Finset.sum_boole]
      _ = ∑ a ∈ A, ∑ z ∈ K A 3, (if z ∈ f a then 1 else 0) := Finset.sum_comm
      _ = ∑ a ∈ A, #(f a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : f a ⊆ K A 3 := by rw [hK3]; exact Finset.subset_biUnion_of_mem f ha
            have : (K A 3).filter (· ∈ f a) = f a := by
              ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [this]
      _ = ∑ _a ∈ A, #A := Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (add_right_injective _)
      _ = #A * #A := by simp
  have hdeg_pos : ∀ z ∈ K A 3, 1 ≤ deg z := by
    intro z hz
    rw [hK3, Finset.mem_biUnion] at hz
    obtain ⟨a, ha, hza⟩ := hz
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hza⟩⟩
  have hsum_pairs : ∑ z ∈ K A 3, deg z * (deg z - 1) = ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) := by
    calc ∑ z ∈ K A 3, deg z * (deg z - 1)
        = ∑ z ∈ K A 3, #((A.filter fun a => z ∈ f a).offDiag) :=
            Finset.sum_congr rfl fun z _ => by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      _ = ∑ z ∈ K A 3, ∑ p ∈ A.offDiag, (if z ∈ f p.1 ∩ f p.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext ⟨a, b⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_inter]; tauto
      _ = ∑ p ∈ A.offDiag, ∑ z ∈ K A 3, (if z ∈ f p.1 ∩ f p.2 then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : f p.1 ∩ f p.2 ⊆ K A 3 :=
              Finset.Subset.trans Finset.inter_subset_left (hK3 ▸ Finset.subset_biUnion_of_mem f (Finset.mem_offDiag.1 hp).1)
            have : (K A 3).filter (· ∈ f p.1 ∩ f p.2) = f p.1 ∩ f p.2 := by
              ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [this]
  have hle_off : ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) ≤ #A * (#A - 1) := by
    calc ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2)
        ≤ ∑ _p ∈ A.offDiag, 1 := Finset.sum_le_sum fun p hp =>
            card_inter_two_mul_add_le_one hA h2 (Finset.mem_offDiag.1 hp).1
              (Finset.mem_offDiag.1 hp).2.1 (Finset.mem_offDiag.1 hp).2.2
      _ = #A * (#A - 1) := by simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  have h2le : ∀ z ∈ K A 3, 2 * (deg z - 1) ≤ deg z * (deg z - 1) := by
    intro z hz
    have hd := hdeg_pos z hz
    rcases (show deg z = 1 ∨ 2 ≤ deg z by omega) with h1 | h2'
    · simp [h1]
    · exact Nat.mul_le_mul_right _ h2'
  have hS2_eq : 2 * (#A * #A - #(K A 3)) = #A * (#A - 1) := by
    rw [heq, card_S_eq hA 2, card_K2 h2]
    have hdiv : 2 * Nat.choose #A 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #A).two_dvd
    have hleA : Nat.choose #A 2 + #A ≤ #A * #A := by
      cases hn : #A with
      | zero => simp
      | succ m =>
        rw [hn] at hdiv; simp only [Nat.add_sub_cancel] at hdiv
        have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
        omega
    have hmulsub : #A * (#A - 1) = #A * #A - #A := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hsub1 : #A ≤ #A * #A := by nlinarith
    omega
  have hsum_sub : ∑ z ∈ K A 3, (deg z - 1) = #A * #A - #(K A 3) := by
    have : (∑ z ∈ K A 3, (deg z - 1)) + #(K A 3) = ∑ z ∈ K A 3, deg z := by
      have h1 : #(K A 3) = ∑ _z ∈ K A 3, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z hz => by have := hdeg_pos z hz; omega
    omega
  have htight_pairs : ∑ z ∈ K A 3, deg z * (deg z - 1) = #A * (#A - 1) := by
    have hlow : #A * (#A - 1) ≤ ∑ z ∈ K A 3, deg z * (deg z - 1) := by
      rw [← hS2_eq, ← hsum_sub, Finset.mul_sum]
      exact Finset.sum_le_sum h2le
    omega
  refine ⟨?_, ?_⟩
  · by_contra hbad
    push Not at hbad
    obtain ⟨z₀, hz₀, hgt2⟩ := hbad
    change 2 < deg z₀ at hgt2
    have hstrict : 2 * (deg z₀ - 1) < deg z₀ * (deg z₀ - 1) :=
      Nat.mul_lt_mul_of_pos_right hgt2 (by omega)
    have hlt_sum : ∑ z ∈ K A 3, 2 * (deg z - 1) < ∑ z ∈ K A 3, deg z * (deg z - 1) :=
      Finset.sum_lt_sum h2le ⟨z₀, hz₀, hstrict⟩
    rw [← Finset.mul_sum, hsum_sub, hS2_eq, htight_pairs] at hlt_sum
    omega
  · by_contra hbad
    push Not at hbad
    obtain ⟨a₀, ha₀, b₀, hb₀, hne, hnot1⟩ := hbad
    change #(f a₀ ∩ f b₀) ≠ 1 at hnot1
    have hlt1 : #(f a₀ ∩ f b₀) < 1 := by
      have hle1 := card_inter_two_mul_add_le_one hA h2 ha₀ hb₀ hne
      change #(f a₀ ∩ f b₀) ≤ 1 at hle1; omega
    have hlt_sum : ∑ p ∈ A.offDiag, #(f p.1 ∩ f p.2) < ∑ _p ∈ A.offDiag, 1 :=
      Finset.sum_lt_sum
        (fun p hp => card_inter_two_mul_add_le_one hA h2 (Finset.mem_offDiag.1 hp).1
          (Finset.mem_offDiag.1 hp).2.1 (Finset.mem_offDiag.1 hp).2.2)
        ⟨(a₀, b₀), Finset.mem_offDiag.2 ⟨ha₀, hb₀, hne⟩, hlt1⟩
    rw [← hsum_pairs, htight_pairs] at hlt_sum
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card] at hlt_sum
    rw [Nat.mul_sub_left_distrib, mul_one] at hlt_sum
    omega

/-- **Tight-core tree constancy theorem:**
In any odd modulus `M`, if `B = insert 0 C` (`0 ∉ C`, `#C ≥ 2`), `IsValidMod B`, and `#(K B 3) = #(S B 2)`,
then any binary labeling `b : ZMod M → ZMod 2` constant across every edge `2*x + y = z` (`x, y, z ∈ C`)
is constant on `C`. -/
theorem tight_odd_tree_const {M : ℕ} (hodd : M % 2 = 1) {C : Finset (ZMod M)}
    (h0C : (0 : ZMod M) ∉ C) (hB : IsValidMod (insert 0 C))
    (heq : #(K (insert 0 C) 3) = #(S (insert 0 C) 2))
    (b : ZMod M → ZMod 2) (hedge : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, 2 * x + y = z → b y = b z) :
    ∃ r : ZMod 2, ∀ z ∈ C, b z = r := by
  classical
  have : NeZero M := ⟨by omega⟩
  have h2unit : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_iff_coprime 2 M).2 (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have h2inj : Set.InjOn (fun x : ZMod M => 2 * x) ((insert 0 C : Finset (ZMod M)) : Set (ZMod M)) :=
    fun _ _ _ _ h => h2unit.mul_left_cancel h
  let B := insert (0 : ZMod M) C
  have h0B : (0 : ZMod M) ∈ B := Finset.mem_insert_self 0 C
  have hBcard : #B = #C + 1 := Finset.card_insert_of_notMem h0C
  obtain ⟨hdeg2, hmeet1⟩ := tight_K3_structure hB h2inj heq
  let f : ZMod M → Finset (ZMod M) := fun a => B.image fun u => 2 * a + u
  have hf0 : f 0 = B := by ext z; simp [f]
  -- For each x ∈ C, there is a unique z ∈ B (and unique y ∈ B) with 2*x + y = z.
  -- Moreover y ≠ 0 (else 2*x = 0 + z violates K_2 ∩ Q_2 = ∅ for z ≠ 0, or 2*x = 0 for z = 0).
  have hx_edge : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ B, 2 * x + y = z := by
    intro x hx
    have hxB : x ∈ B := Finset.mem_insert_of_mem hx
    have hx0 : x ≠ 0 := fun h => h0C (h ▸ hx)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hmeet1 0 h0B x hxB hx0.symm)
    have hzmem : z ∈ f 0 ∩ f x := by rw [hz]; exact Finset.mem_singleton_self z
    rw [Finset.mem_inter, hf0, Finset.mem_image] at hzmem
    obtain ⟨hzB, y, hyB, hy_eq⟩ := hzmem
    have hy0 : y ≠ 0 := by
      intro hy0; subst hy0
      rw [add_zero] at hy_eq
      by_cases hz0 : z = 0
      · subst hz0; exact hx0 (h2unit.mul_left_cancel (by simpa using hy_eq))
      · -- 2*x = 0 + z ∈ K_2 ∩ Q_2!
        have hK : 2 * x ∈ K B 2 := by
          rw [mem_K_iff B (by omega)]
          refine ⟨fun a => if a = x then 2 else 0, ?_, ?_, x, hxB, by simp⟩
          · simp [hxB]
          · simp [hxB]
        have hQ : z ∈ Q B 2 := by
          rw [Q, Finset.mem_image]
          refine ⟨{0, z}, Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair (Ne.symm hz0)⟩, ?_⟩
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          · simp [Ne.symm hz0]
        rw [hy_eq] at hK
        exact Finset.disjoint_left.1 (disjoint_Q_K hB 2) hQ hK
    have hyC : y ∈ C := (Finset.mem_insert.1 hyB).resolve_left hy0
    exact ⟨y, hyC, z, hzB, hy_eq⟩
  -- Define `z` as a function of `x ∈ C`: `tgt x`!
  -- Because `deg(z) ≤ 2` for every `z ∈ K B 3`, `x ↦ tgt x` is INJECTIVE on `C`!
  -- Proof: if `2*x₁ + y₁ = z = 2*x₂ + y₂` with `x₁ ≠ x₂ ∈ C` and `z ∈ B = f 0`,
  -- then `z ∈ f 0 ∩ f x₁ ∩ f x₂`, so `{0, x₁, x₂} ⊆ B.filter (z ∈ f ·)`, contradicting `deg(z) ≤ 2`!
  have huniq_in : ∀ z ∈ B, ∀ x₁ ∈ C, ∀ y₁ ∈ B, ∀ x₂ ∈ C, ∀ y₂ ∈ B,
      2 * x₁ + y₁ = z → 2 * x₂ + y₂ = z → x₁ = x₂ ∧ y₁ = y₂ := by
    intro z hzB x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ h1 h2'
    by_cases hx12 : x₁ = x₂
    · subst hx12; exact ⟨rfl, add_left_cancel (h1.trans h2'.symm)⟩
    · exfalso
      have hzK : z ∈ K B 3 := by
        simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
          Finset.mem_biUnion, Finset.mem_image]
        have hS1 : S B 1 = B := by ext w; simp [S]
        rw [hS1]
        exact ⟨2 * 0, ⟨0, h0B, rfl⟩, z, hzB, by simp⟩
      have hsub3 : ({0, x₁, x₂} : Finset (ZMod M)) ⊆ B.filter fun a => z ∈ f a := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact Finset.mem_filter.2 ⟨h0B, by rw [hf0]; exact hzB⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hx₁, Finset.mem_image.2 ⟨y₁, hy₁, h1⟩⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hx₂, Finset.mem_image.2 ⟨y₂, hy₂, h2'⟩⟩
      have hcard3 : #({0, x₁, x₂} : Finset (ZMod M)) = 3 := by
        have h0x1 : (0 : ZMod M) ≠ x₁ := fun h => h0C (h ▸ hx₁)
        have h0x2 : (0 : ZMod M) ≠ x₂ := fun h => h0C (h ▸ hx₂)
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx12]
        simp [h0x1, h0x2]
      have hle2 : #(B.filter fun a => z ∈ f a) ≤ 2 := hdeg2 z hzK
      have h3le := Finset.card_le_card hsub3
      omega
  -- Hence the set `In := {z ∈ B : ∃ x ∈ C, ∃ y ∈ C, 2*x + y = z}` has size `#C = #B - 1`!
  let tgt : ZMod M → ZMod M := fun x =>
    if h : x ∈ C then (hx_edge x h).choose_spec.2.choose else 0
  have htgt_spec : ∀ x (hx : x ∈ C), ∃ y ∈ C, tgt x ∈ B ∧ 2 * x + y = tgt x := by
    intro x hx
    simp only [tgt, dif_pos hx]
    exact ⟨(hx_edge x hx).choose, (hx_edge x hx).choose_spec.1,
      (hx_edge x hx).choose_spec.2.choose_spec.1,
      (hx_edge x hx).choose_spec.2.choose_spec.2⟩
  have htgt_inj : Set.InjOn tgt (C : Set (ZMod M)) := by
    intro x₁ hx₁ x₂ hx₂ heq_t
    obtain ⟨y₁, hy₁C, hz₁B, h1⟩ := htgt_spec x₁ hx₁
    obtain ⟨y₂, hy₂C, _, h2'⟩ := htgt_spec x₂ hx₂
    rw [heq_t] at h1
    exact (huniq_in (tgt x₂) (by rw [← heq_t]; exact hz₁B) x₁ hx₁ y₁ (Finset.mem_insert_of_mem hy₁C)
      x₂ hx₂ y₂ (Finset.mem_insert_of_mem hy₂C) h1 h2').1
  let In := C.image tgt
  have hIn_sub : In ⊆ B := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz; exact (htgt_spec x hx).choose_spec.2.1
  have hIn_card : #In = #C := Finset.card_image_of_injOn htgt_inj
  -- So `B \ In` has size `1`: there is a UNIQUE root `root ∈ B` with `root ∉ In`!
  have hdiff_card : #(B \ In) = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hIn_sub
    omega
  obtain ⟨root, hroot_eq⟩ := Finset.card_eq_one.1 hdiff_card
  have hroot_mem : root ∈ B ∧ root ∉ In := by
    have : root ∈ B \ In := by rw [hroot_eq]; exact Finset.mem_singleton_self root
    exact Finset.mem_sdiff.1 this
  -- Every `z ∈ B` with `z ≠ root` lies in `In`, so has a unique incoming edge `2 * inX z + prev z = z`
  -- with `inX z ∈ C` and `prev z ∈ C`!
  have hin_mem : ∀ z ∈ B, z ≠ root → z ∈ In := by
    intro z hzB hzr
    by_contra hno
    have : z ∈ B \ In := Finset.mem_sdiff.2 ⟨hzB, hno⟩
    rw [hroot_eq, Finset.mem_singleton] at this
    exact hzr this
  have hstep : ∀ z ∈ B, z ≠ root → ∃ x ∈ C, ∃ y ∈ C, 2 * x + y = z := by
    intro z hzB hzr
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.1 (hin_mem z hzB hzr)
    obtain ⟨y, hyC, _, he⟩ := htgt_spec x hxC
    exact ⟨x, hxC, y, hyC, he⟩
  -- Define `prev : ZMod M → ZMod M` and `inX : ZMod M → ZMod M` on `In` (else `root`).
  let prev : ZMod M → ZMod M := fun z =>
    if h : z ∈ B ∧ z ≠ root then (hstep z h.1 h.2).choose_spec.2.choose else root
  let inX : ZMod M → ZMod M := fun z =>
    if h : z ∈ B ∧ z ≠ root then (hstep z h.1 h.2).choose else 0
  have hprev_spec : ∀ z ∈ B, z ≠ root → inX z ∈ C ∧ prev z ∈ C ∧ 2 * inX z + prev z = z := by
    intro z hzB hzr
    have h : z ∈ B ∧ z ≠ root := ⟨hzB, hzr⟩
    simp only [prev, inX, dif_pos h]
    exact ⟨(hstep z hzB hzr).choose_spec.1,
      (hstep z hzB hzr).choose_spec.2.choose_spec.1,
      (hstep z hzB hzr).choose_spec.2.choose_spec.2⟩
  -- Key acyclicity lemma: iterating `prev` from any `z ∈ C` CANNOT return to a previously visited vertex
  -- before hitting `root`! Because a cycle `v_0, ..., v_{k-1}` (`k ≥ 1`, all distinct, `v_i ≠ root`,
  -- `prev v_i = v_{i+1}`) gives distinct `inX v_i ∈ C` summing to `2 * ∑ inX v_i = 0`,
  -- contradicting `anchored_subset_sums_inj`!
  have hno_cycle : ∀ (k : ℕ) (v : ℕ → ZMod M), 1 ≤ k →
      (∀ i < k, v i ∈ C ∧ v i ≠ root) →
      (∀ i < k, prev (v i) = v ((i + 1) % k)) →
      (∀ i < k, ∀ j < k, v i = v j → i = j) → False := by
    intro k v hk hv hrec hdistinct
    -- The `inX (v i)` for `i ∈ range k` are pairwise distinct elements of `C`!
    have hx_mem : ∀ i ∈ Finset.range k, inX (v i) ∈ B.erase 0 := by
      intro i hi
      have hvi := hv i (Finset.mem_range.1 hi)
      have hsp := hprev_spec (v i) (Finset.mem_insert_of_mem hvi.1) hvi.2
      exact Finset.mem_erase.2 ⟨fun h0 => h0C (h0 ▸ hsp.1), Finset.mem_insert_of_mem hsp.1⟩
    have hx_inj : Set.InjOn (fun i => inX (v i)) (Finset.range k : Set ℕ) := by
      intro i hi j hj hij
      have hvi := hv i (Finset.mem_range.1 hi)
      have hvj := hv j (Finset.mem_range.1 hj)
      have hsi := hprev_spec (v i) (Finset.mem_insert_of_mem hvi.1) hvi.2
      have hsj := hprev_spec (v j) (Finset.mem_insert_of_mem hvj.1) hvj.2
      -- Both `v i` and `v j` are `tgt (inX (v i))`!
      have hvieq : v i = tgt (inX (v i)) := by
        obtain ⟨y', hy', hz', h'⟩ := htgt_spec (inX (v i)) hsi.1
        have := hmeet1 0 h0B (inX (v i)) (Finset.mem_insert_of_mem hsi.1) (fun h0 => h0C (h0 ▸ hsi.1))
        obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.1 this
        have hm1 : v i ∈ f 0 ∩ f (inX (v i)) := Finset.mem_inter.2
          ⟨by rw [hf0]; exact Finset.mem_insert_of_mem hvi.1,
           Finset.mem_image.2 ⟨prev (v i), Finset.mem_insert_of_mem hsi.2.1, hsi.2.2⟩⟩
        have hm2 : tgt (inX (v i)) ∈ f 0 ∩ f (inX (v i)) := Finset.mem_inter.2
          ⟨by rw [hf0]; exact hz', Finset.mem_image.2 ⟨y', Finset.mem_insert_of_mem hy', h'⟩⟩
        rw [hz₀, Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
      have hvjeq : v j = tgt (inX (v j)) := by
        obtain ⟨y', hy', hz', h'⟩ := htgt_spec (inX (v j)) hsj.1
        have := hmeet1 0 h0B (inX (v j)) (Finset.mem_insert_of_mem hsj.1) (fun h0 => h0C (h0 ▸ hsj.1))
        obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.1 this
        have hm1 : v j ∈ f 0 ∩ f (inX (v j)) := Finset.mem_inter.2
          ⟨by rw [hf0]; exact Finset.mem_insert_of_mem hvj.1,
           Finset.mem_image.2 ⟨prev (v j), Finset.mem_insert_of_mem hsj.2.1, hsj.2.2⟩⟩
        have hm2 : tgt (inX (v j)) ∈ f 0 ∩ f (inX (v j)) := Finset.mem_inter.2
          ⟨by rw [hf0]; exact hz', Finset.mem_image.2 ⟨y', Finset.mem_insert_of_mem hy', h'⟩⟩
        rw [hz₀, Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
      dsimp only at hij
      have hvv : v i = v j := by rw [hvieq, hvjeq, hij]
      exact hdistinct i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hvv
    -- Sum `2 * inX (v i) + prev (v i) = v i` over `i ∈ range k`!
    have hsum_eq : (∑ i ∈ Finset.range k, 2 * inX (v i)) + (∑ i ∈ Finset.range k, prev (v i))
        = ∑ i ∈ Finset.range k, v i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hvi := hv i (Finset.mem_range.1 hi)
      exact (hprev_spec (v i) (Finset.mem_insert_of_mem hvi.1) hvi.2).2.2
    have hsum_rot : ∑ i ∈ Finset.range k, prev (v i) = ∑ i ∈ Finset.range k, v i := by
      calc ∑ i ∈ Finset.range k, prev (v i)
          = ∑ i ∈ Finset.range k, v ((i + 1) % k) :=
              Finset.sum_congr rfl fun i hi => hrec i (Finset.mem_range.1 hi)
        _ = ∑ i ∈ Finset.range k, v i := by
              refine Finset.sum_bij (fun i _ => (i + 1) % k) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro i _; exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
              · intro i₁ hi₁ i₂ hi₂ heqm
                have h1 := Finset.mem_range.1 hi₁
                have h2' := Finset.mem_range.1 hi₂
                by_cases c1 : i₁ + 1 < k <;> by_cases c2 : i₂ + 1 < k
                · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heqm; omega
                · rw [Nat.mod_eq_of_lt c1, show i₂ + 1 = k by omega, Nat.mod_self] at heqm; omega
                · rw [show i₁ + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at heqm; omega
                · omega
              · intro j hj
                have hjlt := Finset.mem_range.1 hj
                by_cases hj0 : j = 0
                · refine ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
                  rw [show k - 1 + 1 = k by omega, Nat.mod_self, hj0]
                · refine ⟨j - 1, Finset.mem_range.2 (by omega), ?_⟩
                  rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hjlt]
    have h2sum0 : 2 * (∑ i ∈ Finset.range k, inX (v i)) = 0 := by
      rw [Finset.mul_sum]; linear_combination hsum_eq - hsum_rot
    have hsum0 : ∑ i ∈ Finset.range k, inX (v i) = 0 :=
      h2unit.mul_left_cancel (by simpa using h2sum0)
    let X := (Finset.range k).image fun i => inX (v i)
    have hXsub : X ⊆ B.erase 0 := by
      intro a ha; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha; exact hx_mem i hi
    have hXsum : ∑ a ∈ X, (a - 0) = ∑ a ∈ (∅ : Finset (ZMod M)), (a - 0) := by
      simp only [sub_zero, Finset.sum_empty]
      rw [Finset.sum_image hx_inj, hsum0]
    have hXeq := anchored_subset_sums_inj h0B hB (Finset.mem_powerset.2 hXsub)
      (Finset.mem_powerset.2 (Finset.empty_subset _)) hXsum
    have hXne : X.Nonempty := ⟨inX (v 0), Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
    rw [hXeq] at hXne
    exact Finset.not_nonempty_empty hXne
  -- Therefore, starting from ANY `z ∈ C`, `prev^[t] z` MUST hit `root` for some `t ≤ #C`!
  have hex_hit : ∀ z ∈ C, ∃ t ≤ #C, prev^[t] z = root := by
    intro z hzC
    by_contra hno
    push Not at hno
    have hall : ∀ s ≤ #C, prev^[s] z ∈ C ∧ prev^[s] z ≠ root := by
      intro s hs
      induction s with
      | zero => exact ⟨hzC, by simpa using hno 0 (Nat.zero_le _)⟩
      | succ s ih =>
        have hprevs := ih (by omega)
        have hsp := hprev_spec (prev^[s] z) (Finset.mem_insert_of_mem hprevs.1) hprevs.2
        have hmem : prev^[s + 1] z ∈ C := by rw [Function.iterate_succ_apply']; exact hsp.2.1
        exact ⟨hmem, hno (s + 1) hs⟩
    have hnotinj : ¬ Set.InjOn (fun s => prev^[s] z) (Finset.range (#C + 1) : Set ℕ) := by
      intro hinj
      have hsub : (Finset.range (#C + 1)).image (fun s => prev^[s] z) ⊆ C := by
        intro w hw; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
        exact (hall s (by have := Finset.mem_range.1 hs; omega)).1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
      omega
    have hex_pair : ∃ d, 1 ≤ d ∧ ∃ i, i + d ≤ #C ∧ prev^[i] z = prev^[i + d] z := by
      simp only [Set.InjOn, not_forall, exists_prop] at hnotinj
      obtain ⟨i, hi, j, hj, heqij, hneij⟩ := hnotinj
      have hi' := Finset.mem_range.1 hi
      have hj' := Finset.mem_range.1 hj
      rcases lt_or_gt_of_ne hneij with hlt | hgt
      · exact ⟨j - i, by omega, i, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩
      · exact ⟨i - j, by omega, j, by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact heqij.symm⟩
    let dmin := Nat.find hex_pair
    obtain ⟨hdmin1, i₀, hi₀, heq_cyc⟩ := Nat.find_spec hex_pair
    apply hno_cycle dmin (fun t => prev^[i₀ + t] z) hdmin1
    · intro t ht; exact hall (i₀ + t) (by omega)
    · intro t ht
      by_cases hlast : t + 1 < dmin
      · rw [Nat.mod_eq_of_lt hlast, ← Function.iterate_succ_apply' prev, show (i₀ + t).succ = i₀ + (t + 1) by omega]
      · rw [show t + 1 = dmin by omega, Nat.mod_self, add_zero, ← Function.iterate_succ_apply' prev,
            show (i₀ + t).succ = i₀ + dmin by omega, ← heq_cyc]
    · intro t₁ ht₁ t₂ ht₂ heqt
      by_contra hnet
      rcases lt_or_gt_of_ne hnet with hlt | hgt
      · have hlt_d : t₂ - t₁ < dmin := by omega
        exact Nat.find_min hex_pair hlt_d ⟨by omega, i₀ + t₁, by omega, by
          rwa [show i₀ + t₁ + (t₂ - t₁) = i₀ + t₂ by omega]⟩
      · have hlt_d : t₁ - t₂ < dmin := by omega
        exact Nat.find_min hex_pair hlt_d ⟨by omega, i₀ + t₂, by omega, by
          rw [show i₀ + t₂ + (t₁ - t₂) = i₀ + t₁ by omega]; exact heqt.symm⟩
  -- For every `z ∈ C`, take the FIRST hit `t` of `root` and show `b z = b root`!
  refine ⟨b root, fun z hzC => ?_⟩
  have hex : ∃ t, prev^[t] z = root := let ⟨t, _, ht⟩ := hex_hit z hzC; ⟨t, ht⟩
  let t := Nat.find hex
  have htr : prev^[t] z = root := Nat.find_spec hex
  have hstay : ∀ s < t, prev^[s] z ∈ C ∧ prev^[s] z ≠ root := by
    intro s hs
    induction s with
    | zero => exact ⟨hzC, Nat.find_min hex hs⟩
    | succ s ih =>
      have hps := ih (by omega)
      have hsp := hprev_spec (prev^[s] z) (Finset.mem_insert_of_mem hps.1) hps.2
      exact ⟨by rw [Function.iterate_succ_apply']; exact hsp.2.1, Nat.find_min hex hs⟩
  have hind : ∀ s ≤ t, b (prev^[s] z) = b z := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      have hs_lt : s < t := by omega
      have hst := hstay s hs_lt
      have hsp := hprev_spec (prev^[s] z) (Finset.mem_insert_of_mem hst.1) hst.2
      have hb_step := hedge (inX (prev^[s] z)) hsp.1 (prev (prev^[s] z)) hsp.2.1 (prev^[s] z) hst.1 hsp.2.2
      rw [Function.iterate_succ_apply', hb_step, ih (by omega)]
  rw [← htr, hind t (le_refl _)]

/-
## 8. Fast Pure-Kernel Finite Certificates (`N = 12, 7, 15, 31`) and Bridges to `ZMod N`
-/

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

private def noDupNat : List ℕ → Bool
  | [] => true
  | x :: xs => if memNat x xs then false else noDupNat xs

private def pairSums (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let rec go : List ℕ → List ℕ → List ℕ
      | [], acc => acc
      | y :: ys, acc => go ys (((x + y) % N) :: acc)
    go xs (pairSums N xs)

private def allNotIn (N : ℕ) (q2 : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => if memNat ((2 * x) % N) q2 then false else allNotIn N q2 xs

private def q2k2Ok (N : ℕ) (xs : List ℕ) : Bool :=
  let q2 := pairSums N xs
  if noDupNat q2 then allNotIn N q2 xs else false

private def dedupAdd (x : ℕ) (acc : List ℕ) : List ℕ :=
  if memNat x acc then acc else x :: acc

private def k3AddRow (N x : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | y :: ys, acc => k3AddRow N x ys (dedupAdd ((2 * x + y) % N) acc)

private def k3SetAux (N : ℕ) (all : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | x :: xs, acc => k3SetAux N all xs (k3AddRow N x all acc)

private def k3Card (N : ℕ) (xs : List ℕ) : ℕ :=
  (k3SetAux N xs xs []).length

private def k3ForY (N : ℕ) (xs : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | y :: ys, acc =>
    let rec goX : List ℕ → List ℕ → List ℕ
      | [], a => a
      | x :: xr, a => goX xr (dedupAdd ((2 * x + y) % N) a)
    k3ForY N xs ys (goX xs acc)

private def countInter (ys : List ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => countInter ys xs (if memNat x ys then acc + 1 else acc)

private def hasTwoDP2xy (N : ℕ) (xs y0 y1 : List ℕ) : Bool :=
  let p0 := k3ForY N xs y0 []
  let p1 := k3ForY N xs y1 []
  Nat.ble 2 (countInter p1 p0 0)

private def allFrom (lo : ℕ) (len : ℕ) (f : ℕ → Bool) : Bool :=
  match len with
  | 0 => true
  | k + 1 => if f lo then allFrom (lo + 1) k f else false

private def check12 : Bool :=
  let rec go : List ℕ → Bool
    | [] => true
    | o1 :: rest =>
      let rec go2 : List ℕ → Bool
        | [] => true
        | o2 :: r2 => if q2k2Ok 12 [0, 6, o1, o2] then false else go2 r2
      if go2 rest then go rest else false
  go [1, 3, 5, 7, 9, 11]

private theorem check12_ok : check12 = true := by decide +kernel

private def check7 : Bool :=
  allFrom 2 5 fun a =>
    if !q2k2Ok 7 [0, 1, a] then true
    else
      Nat.beq (k3Card 7 [0, 1, a]) 6 &&
      hasTwoDP2xy 7 [0, 1, a] [0, 1] [a] &&
      hasTwoDP2xy 7 [0, 1, a] [0, a] [1] &&
      hasTwoDP2xy 7 [0, 1, a] [0] [1, a]

private theorem check7_ok : check7 = true := by decide +kernel

private def ss8Ok15 (a b c : ℕ) : Bool :=
  noDupNat [0, a, b, (a + b) % 15, c, (a + c) % 15, (b + c) % 15, (a + b + c) % 15]

private def q3k3Ok15 (a b c : ℕ) : Bool :=
  let k3 := k3SetAux 15 [0, a, b, c] [0, a, b, c] []
  let q0 := (a + b) % 15
  let q1 := (a + c) % 15
  let q2 := (b + c) % 15
  let q3 := (a + b + c) % 15
  noDupNat [q0, q1, q2, q3] && !memNat q0 k3 && !memNat q1 k3 && !memNat q2 k3 && !memNat q3 k3

private def edgeChk15 (a b c b0 b1 b2 x y by_ : ℕ) : Bool :=
  let z := (2 * x + y) % 15
  (Nat.beq z a && !Nat.beq by_ b0) ||
  (Nat.beq z b && !Nat.beq by_ b1) ||
  (Nat.beq z c && !Nat.beq by_ b2)

private def edgeBreaks15 (a b c b0 b1 b2 : ℕ) : Bool :=
  edgeChk15 a b c b0 b1 b2 a a b0 || edgeChk15 a b c b0 b1 b2 a b b1 || edgeChk15 a b c b0 b1 b2 a c b2 ||
  edgeChk15 a b c b0 b1 b2 b a b0 || edgeChk15 a b c b0 b1 b2 b b b1 || edgeChk15 a b c b0 b1 b2 b c b2 ||
  edgeChk15 a b c b0 b1 b2 c a b0 || edgeChk15 a b c b0 b1 b2 c b b1 || edgeChk15 a b c b0 b1 b2 c c b2

private def hasOppDeg5_go1 (a b c b0 b1 b2 target targetP m0 : ℕ) : ℕ → Bool
  | 0 => false
  | k1 + 1 =>
    let m1 := k1
    let m2 := 5 - m0 - m1
    if Nat.beq ((m0 * a + m1 * b + m2 * c) % 15) target &&
       !Nat.beq ((m0 * b0 + m1 * b1 + m2 * b2) % 2) targetP then true
    else hasOppDeg5_go1 a b c b0 b1 b2 target targetP m0 k1

private def hasOppDeg5_go0 (a b c b0 b1 b2 target targetP : ℕ) : ℕ → Bool
  | 0 => false
  | k0 + 1 =>
    if hasOppDeg5_go1 a b c b0 b1 b2 target targetP k0 (6 - k0) then true
    else hasOppDeg5_go0 a b c b0 b1 b2 target targetP k0

private def hasOppDeg5_15 (a b c b0 b1 b2 : ℕ) : Bool :=
  hasOppDeg5_go0 a b c b0 b1 b2 ((a + b + c) % 15) ((b0 + b1 + b2) % 2) 6

private def h3Refuted15 (a b c b0 b1 b2 : ℕ) : Bool :=
  edgeBreaks15 a b c b0 b1 b2 || hasOppDeg5_15 a b c b0 b1 b2

private def check15All : Bool :=
  allFrom 1 14 fun a =>
    allFrom (a + 1) (14 - a) fun b =>
      if !q2k2Ok 15 [0, a, b] then true
      else
        allFrom (b + 1) (14 - b) fun c =>
          if !(q2k2Ok 15 [0, a, b, c] && ss8Ok15 a b c && q3k3Ok15 a b c) then true
          else
            let xs := [0, a, b, c]
            hasTwoDP2xy 15 xs [0, a, b] [c] &&
            hasTwoDP2xy 15 xs [0, a, c] [b] &&
            hasTwoDP2xy 15 xs [0, a] [b, c] &&
            hasTwoDP2xy 15 xs [0, b, c] [a] &&
            hasTwoDP2xy 15 xs [0, b] [a, c] &&
            hasTwoDP2xy 15 xs [0, c] [a, b] &&
            hasTwoDP2xy 15 xs [0] [a, b, c] &&
            h3Refuted15 a b c 0 0 1 &&
            h3Refuted15 a b c 0 1 0 &&
            h3Refuted15 a b c 0 1 1 &&
            h3Refuted15 a b c 1 0 0 &&
            h3Refuted15 a b c 1 0 1 &&
            h3Refuted15 a b c 1 1 0

private theorem check15All_ok : check15All = true := by decide +kernel

private def check31ForA (a : ℕ) : Bool :=
  if !q2k2Ok 31 [0, 1, a] then true
  else
    allFrom (a + 1) (30 - a) fun b =>
      if !q2k2Ok 31 [0, 1, a, b] then true
      else
        allFrom (b + 1) (30 - b) fun c =>
          if !q2k2Ok 31 [0, 1, a, b, c] then true
          else !Nat.beq (k3Card 31 [0, 1, a, b, c]) 16

private theorem check31K3_ok : allFrom 2 29 check31ForA = true := by decide +kernel

-- Bridge lemmas for our pure-kernel checkers

private lemma memNat_iff (x : ℕ) (l : List ℕ) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, List.mem_cons]
    cases h : Nat.beq x y
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hne : x ≠ y := by intro heq; subst heq; simp at h
      tauto
    · simp only [↓reduceIte, true_iff]
      left; exact Nat.eq_of_beq_eq_true h

private lemma noDupNat_iff (l : List ℕ) : noDupNat l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons x xs ih =>
    simp only [noDupNat, List.nodup_cons]
    cases h : memNat x xs
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hnm : x ∉ xs := fun hm => by rw [(memNat_iff x xs).2 hm] at h; exact Bool.noConfusion h
      tauto
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      intro ⟨hnm, _⟩; exact hnm ((memNat_iff x xs).1 h)

private lemma allFrom_spec {lo len : ℕ} {f : ℕ → Bool} (h : allFrom lo len f = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction len generalizing lo with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [allFrom] at h
    cases hf : f lo
    · rw [hf] at h; simp at h
    · rw [hf] at h; simp only [↓reduceIte] at h
      intro x h1 h2
      rcases (show x = lo ∨ lo + 1 ≤ x by omega) with rfl | hge
      · exact hf
      · exact ih h x hge (by omega)

private lemma pairSums_go_mem (N x : ℕ) (ys acc : List ℕ) (v : ℕ) :
    v ∈ pairSums.go N x ys acc ↔ (∃ y ∈ ys, (x + y) % N = v) ∨ v ∈ acc := by
  induction ys generalizing acc with
  | nil => simp [pairSums.go]
  | cons y ys ih =>
    simp only [pairSums.go, ih, List.mem_cons]
    constructor
    · rintro (⟨y', hy', h⟩ | (rfl | hacc))
      · exact Or.inl ⟨y', Or.inr hy', h⟩
      · exact Or.inl ⟨y, Or.inl rfl, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨y', (rfl | hy'), h⟩ | hacc)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl ⟨y', hy', h⟩
      · exact Or.inr (Or.inr hacc)

private lemma pairSums_go_nodup (N x : ℕ) (ys acc : List ℕ)
    (hacc : acc.Nodup)
    (hys : ∀ i j, (hi : i < ys.length) → (hj : j < ys.length) → i ≠ j →
      (x + ys[i]) % N ≠ (x + ys[j]) % N)
    (hdisj : ∀ y ∈ ys, (x + y) % N ∉ acc) :
    (pairSums.go N x ys acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    simp only [pairSums.go]
    refine ih (((x + y) % N) :: acc) (List.nodup_cons.2 ⟨hdisj y (by simp), hacc⟩) ?_ ?_
    · intro i j hi hj hij
      exact hys (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
    · intro y' hy'
      simp only [List.mem_cons, not_or]
      refine ⟨?_, hdisj y' (List.mem_cons_of_mem _ hy')⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy'
      exact Ne.symm (hys 0 (idx + 1) (by simp) (by simpa using hidx) (by omega))

private lemma mem_pairSums_iff (N : ℕ) (xs : List ℕ) (v : ℕ) :
    v ∈ pairSums N xs ↔ ∃ i j, ∃ (hi : i < xs.length) (hj : j < xs.length), i < j ∧ (xs[i] + xs[j]) % N = v := by
  induction xs with
  | nil => simp [pairSums]
  | cons x xs ih =>
    simp only [pairSums, pairSums_go_mem, ih]
    constructor
    · rintro (⟨y, hy, hv⟩ | ⟨i, j, hi, hj, hij, hv⟩)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
        exact ⟨0, idx + 1, by simp, by simpa using hidx, by omega, hv⟩
      · exact ⟨i + 1, j + 1, by simpa using hi, by simpa using hj, by omega, hv⟩
    · rintro ⟨i, j, hi, hj, hij, hv⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < xs.length := by simpa using hj
          left; exact ⟨xs[j'], List.getElem_mem hj', hv⟩
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          right; exact ⟨i', j', by simpa using hi, by simpa using hj, by omega, hv⟩

private lemma q2k2Ok_of_valid {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : IsValidMod A)
    (xs : List ℕ) (hxs_lt : ∀ x ∈ xs, x < N) (hxs_nd : xs.Nodup)
    (hxs_sub : ∀ x ∈ xs, (x : ZMod N) ∈ A) :
    q2k2Ok N xs = true := by
  have hcast_inj : ∀ x ∈ xs, ∀ y ∈ xs, (x : ZMod N) = (y : ZMod N) → x = y := by
    intro x hx y hy hxy
    have h := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hxs_lt x hx),
      Nat.mod_eq_of_lt (hxs_lt y hy)] at h
  have hpair_ne : ∀ i j i' j', (hi : i < xs.length) → (hj : j < xs.length) →
      (hi' : i' < xs.length) → (hj' : j' < xs.length) →
      i < j → i' < j' → (i ≠ i' ∨ j ≠ j') →
      (xs[i] + xs[j]) % N ≠ (xs[i'] + xs[j']) % N := by
    intro i j i' j' hi hj hi' hj' hij hij' hne heq
    have hz : ((xs[i] : ZMod N) + (xs[j] : ZMod N)) = ((xs[i'] : ZMod N) + (xs[j'] : ZMod N)) := by
      have := (ZMod.natCast_eq_natCast_iff' (xs[i] + xs[j]) (xs[i'] + xs[j']) N).2 heq
      push_cast at this; exact this
    have hxi : (xs[i] : ZMod N) ∈ A := hxs_sub _ (List.getElem_mem hi)
    have hxj : (xs[j] : ZMod N) ∈ A := hxs_sub _ (List.getElem_mem hj)
    have hxi' : (xs[i'] : ZMod N) ∈ A := hxs_sub _ (List.getElem_mem hi')
    have hxj' : (xs[j'] : ZMod N) ∈ A := hxs_sub _ (List.getElem_mem hj')
    have hxij_ne : (xs[i] : ZMod N) ≠ (xs[j] : ZMod N) := fun h =>
      (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hxs_nd).1 (hcast_inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) h))
    have hxij'_ne : (xs[i'] : ZMod N) ≠ (xs[j'] : ZMod N) := fun h =>
      (Nat.ne_of_lt hij') ((List.Nodup.getElem_inj_iff hxs_nd).1 (hcast_inj _ (List.getElem_mem hi') _ (List.getElem_mem hj') h))
    have hQeq : ({(xs[i] : ZMod N), (xs[j] : ZMod N)} : Finset (ZMod N)) = {(xs[i'] : ZMod N), (xs[j'] : ZMod N)} := by
      have h1 : ({(xs[i] : ZMod N), (xs[j] : ZMod N)} : Finset (ZMod N)) ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption,
          Finset.card_pair hxij_ne⟩
      have h2 : ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)) ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption,
          Finset.card_pair hxij'_ne⟩
      have hsum : ∑ u ∈ ({(xs[i] : ZMod N), (xs[j] : ZMod N)} : Finset (ZMod N)), u
          = ∑ u ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)), u := by
        rw [Finset.sum_pair hxij_ne, Finset.sum_pair hxij'_ne, hz]
      -- Use valid_unique_rep_of_subset!
      have hrep := valid_unique_rep_of_subset hA (T := {(xs[i] : ZMod N), (xs[j] : ZMod N)})
        (Finset.mem_powersetCard.1 h1).1
        (m := fun a => if a ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)) then 1 else 0)
        (by
          rw [Finset.sum_boole, Nat.cast_id]
          have hflt : A.filter (· ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)))
              = {(xs[i'] : ZMod N), (xs[j'] : ZMod N)} := by
            ext u; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_powersetCard.1 h2).1 h, h⟩⟩
          rw [hflt, Finset.card_pair hxij'_ne, Finset.card_pair hxij_ne])
        (by
          have hflt : ∑ a ∈ A, ((if a ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)) then 1 else 0 : ℕ) : ZMod N) * a
              = ∑ a ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)), a := by
            rw [← Finset.sum_subset (Finset.mem_powersetCard.1 h2).1]
            · exact Finset.sum_congr rfl fun a ha => by simp [ha]
            · intro a _ hna; simp [hna]
          rw [hflt, ← hsum])
      ext u
      constructor
      · intro hu
        have huA : u ∈ A := (Finset.mem_powersetCard.1 h1).1 hu
        have := hrep u huA
        simp only [hu, ite_true] at this
        by_contra hnu; simp [hnu] at this
      · intro hu
        have huA : u ∈ A := (Finset.mem_powersetCard.1 h2).1 hu
        have := hrep u huA
        simp only [hu, ite_true] at this
        by_contra hnu; simp [hnu] at this
    have hi_mem : (xs[i] : ZMod N) ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)) := by
      rw [← hQeq]; simp
    have hj_mem : (xs[j] : ZMod N) ∈ ({(xs[i'] : ZMod N), (xs[j'] : ZMod N)} : Finset (ZMod N)) := by
      rw [← hQeq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
    have hidx_eq : ∀ a b, (ha : a < xs.length) → (hb : b < xs.length) → (xs[a] : ZMod N) = (xs[b] : ZMod N) → a = b :=
      fun a b ha hb h => (List.Nodup.getElem_inj_iff hxs_nd).1 (hcast_inj _ (List.getElem_mem ha) _ (List.getElem_mem hb) h)
    rcases hi_mem with h1 | h1 <;> rcases hj_mem with h2 | h2
    · have := hidx_eq _ _ hi hi' h1; have := hidx_eq _ _ hj hi' h2; omega
    · have := hidx_eq _ _ hi hi' h1; have := hidx_eq _ _ hj hj' h2; omega
    · have := hidx_eq _ _ hi hj' h1; have := hidx_eq _ _ hj hi' h2; omega
    · have := hidx_eq _ _ hi hj' h1; have := hidx_eq _ _ hj hj' h2; omega
  -- Prove `noDupNat (pairSums N xs) = true` by induction!
  have hnd_ps : (pairSums N xs).Nodup := by
    have hgen : ∀ (l : List ℕ),
        (∀ i j i' j', (hi : i < l.length) → (hj : j < l.length) →
          (hi' : i' < l.length) → (hj' : j' < l.length) →
          i < j → i' < j' → (i ≠ i' ∨ j ≠ j') →
          (l[i] + l[j]) % N ≠ (l[i'] + l[j']) % N) → (pairSums N l).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp [pairSums]
      | cons x l ih =>
        intro hp
        simp only [pairSums]
        refine pairSums_go_nodup N x l (pairSums N l) ?_ ?_ ?_
        · exact ih fun i j i' j' hi hj hi' hj' hij hij' hne =>
            hp (i + 1) (j + 1) (i' + 1) (j' + 1) (by simpa using hi) (by simpa using hj)
              (by simpa using hi') (by simpa using hj') (by omega) (by omega) (by omega)
        · intro i j hi hj hij
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hp 0 (i + 1) 0 (j + 1) (by simp) (by simpa using hi) (by simp) (by simpa using hj)
              (by omega) (by omega) (Or.inr (by omega))
          · exact Ne.symm (hp 0 (j + 1) 0 (i + 1) (by simp) (by simpa using hj) (by simp) (by simpa using hi)
              (by omega) (by omega) (Or.inr (by omega)))
        · intro y hy hmem
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
          obtain ⟨i, j, hi, hj, hij, heq⟩ := (mem_pairSums_iff N l _).1 hmem
          exact hp 0 (idx + 1) (i + 1) (j + 1) (by simp) (by simpa using hidx)
            (by simpa using hi) (by simpa using hj) (by omega) (by omega) (Or.inl (by omega)) heq.symm
    exact hgen xs hpair_ne
  have hall_not : allNotIn N (pairSums N xs) xs = true := by
    have hgen : ∀ l : List ℕ, (∀ x ∈ l, x ∈ xs) → allNotIn N (pairSums N xs) l = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        simp only [allNotIn]
        have hnm : (2 * x) % N ∉ pairSums N xs := by
          intro hmem
          obtain ⟨i, j, hi, hj, hij, heq⟩ := (mem_pairSums_iff N xs _).1 hmem
          have hz : (2 : ZMod N) * (x : ZMod N) = (xs[i] : ZMod N) + (xs[j] : ZMod N) := by
            have := (ZMod.natCast_eq_natCast_iff' (2 * x) (xs[i] + xs[j]) N).2 heq.symm
            push_cast at this; exact this
          have hxA : (x : ZMod N) ∈ A := hxs_sub x (hl x (by simp))
          have hxi : (xs[i] : ZMod N) ∈ A := hxs_sub _ (List.getElem_mem hi)
          have hxj : (xs[j] : ZMod N) ∈ A := hxs_sub _ (List.getElem_mem hj)
          have hxij_ne : (xs[i] : ZMod N) ≠ (xs[j] : ZMod N) := fun h =>
            (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hxs_nd).1 (hcast_inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) h))
          have hK : (2 : ZMod N) * (x : ZMod N) ∈ K A 2 := by
            rw [mem_K_iff A (by omega)]
            exact ⟨fun a => if a = (x : ZMod N) then 2 else 0, by simp [hxA], by simp [hxA], (x : ZMod N), hxA, by simp⟩
          have hQ : (xs[i] : ZMod N) + (xs[j] : ZMod N) ∈ Q A 2 := by
            rw [Q, Finset.mem_image]
            refine ⟨{(xs[i] : ZMod N), (xs[j] : ZMod N)}, Finset.mem_powersetCard.2
              ⟨by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption, Finset.card_pair hxij_ne⟩,
              Finset.sum_pair hxij_ne⟩
          rw [hz] at hK
          exact Finset.disjoint_left.1 (disjoint_Q_K hA 2) hQ hK
        cases hm : memNat ((2 * x) % N) (pairSums N xs)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        · exact absurd ((memNat_iff _ _).1 hm) hnm
    exact hgen xs fun _ h => h
  simp only [q2k2Ok, (noDupNat_iff _).2 hnd_ps, ↓reduceIte, hall_not]

private lemma mem_dedupAdd (x y : ℕ) (acc : List ℕ) :
    y ∈ dedupAdd x acc ↔ y = x ∨ y ∈ acc := by
  simp only [dedupAdd]
  cases h : memNat x acc
  · simp [List.mem_cons]
  · simp only [↓reduceIte]
    have hx := (memNat_iff x acc).1 h
    exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ hx) id⟩

private lemma nodup_dedupAdd (x : ℕ) (acc : List ℕ) (h : acc.Nodup) : (dedupAdd x acc).Nodup := by
  simp only [dedupAdd]
  cases hm : memNat x acc
  · exact List.nodup_cons.2 ⟨fun hx => by rw [(memNat_iff x acc).2 hx] at hm; exact Bool.noConfusion hm, h⟩
  · exact h

private lemma mem_k3AddRow (N x : ℕ) (ys acc : List ℕ) (v : ℕ) :
    v ∈ k3AddRow N x ys acc ↔ (∃ y ∈ ys, (2 * x + y) % N = v) ∨ v ∈ acc := by
  induction ys generalizing acc with
  | nil => simp [k3AddRow]
  | cons y ys ih =>
    simp only [k3AddRow, ih, mem_dedupAdd, List.mem_cons]
    constructor
    · rintro (⟨y', hy', h⟩ | (rfl | hacc))
      · exact Or.inl ⟨y', Or.inr hy', h⟩
      · exact Or.inl ⟨y, Or.inl rfl, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨y', (rfl | hy'), h⟩ | hacc)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl ⟨y', hy', h⟩
      · exact Or.inr (Or.inr hacc)

private lemma nodup_k3AddRow (N x : ℕ) (ys acc : List ℕ) (h : acc.Nodup) : (k3AddRow N x ys acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact h
  | cons y ys ih => exact ih _ (nodup_dedupAdd _ _ h)

private lemma mem_k3SetAux (N : ℕ) (all xs acc : List ℕ) (v : ℕ) :
    v ∈ k3SetAux N all xs acc ↔ (∃ x ∈ xs, ∃ y ∈ all, (2 * x + y) % N = v) ∨ v ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [k3SetAux]
  | cons x xs ih =>
    simp only [k3SetAux, ih, mem_k3AddRow, List.mem_cons]
    constructor
    · rintro (⟨x', hx', y, hy, h⟩ | (⟨y, hy, h⟩ | hacc))
      · exact Or.inl ⟨x', Or.inr hx', y, hy, h⟩
      · exact Or.inl ⟨x, Or.inl rfl, y, hy, h⟩
      · exact Or.inr hacc
    · rintro (⟨x', (rfl | hx'), y, hy, h⟩ | hacc)
      · exact Or.inr (Or.inl ⟨y, hy, h⟩)
      · exact Or.inl ⟨x', hx', y, hy, h⟩
      · exact Or.inr (Or.inr hacc)

private lemma nodup_k3SetAux (N : ℕ) (all xs acc : List ℕ) (h : acc.Nodup) : (k3SetAux N all xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih => exact ih _ (nodup_k3AddRow N x all acc h)

private lemma k3Card_eq_card_K3 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (xs : List ℕ)
    (hA_eq : A = (xs.map fun x : ℕ => (x : ZMod N)).toFinset) :
    k3Card N xs = #(K A 3) := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  let l := k3SetAux N xs xs []
  have hnd : l.Nodup := nodup_k3SetAux N xs xs [] List.nodup_nil
  have hlt : ∀ v ∈ l, v < N := by
    intro v hv
    rcases (mem_k3SetAux N xs xs [] v).1 hv with ⟨_, _, _, _, rfl⟩ | h
    · exact Nat.mod_lt _ hNpos
    · simp at h
  have hinj : Set.InjOn (fun v : ℕ => (v : ZMod N)) (l.toFinset : Set ℕ) := by
    intro u hu v hv huv
    have h := congrArg ZMod.val huv
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt u (List.mem_toFinset.1 hu)),
      Nat.mod_eq_of_lt (hlt v (List.mem_toFinset.1 hv))] at h
  have himg : l.toFinset.image (fun v : ℕ => (v : ZMod N)) = K A 3 := by
    ext z
    dsimp only [l]
    simp only [Finset.mem_image, List.mem_toFinset, mem_k3SetAux, List.not_mem_nil, or_false]
    simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
      Finset.mem_biUnion, Finset.mem_image]
    have hS1 : S A 1 = A := by ext w; simp [S]
    rw [hS1]
    constructor
    · rintro ⟨v, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      refine ⟨2 * (x : ZMod N), ⟨(x : ZMod N), ?_, rfl⟩, (y : ZMod N), ?_, ?_⟩
      · rw [hA_eq, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
      · rw [hA_eq, List.mem_toFinset, List.mem_map]; exact ⟨y, hy, rfl⟩
      · simp [ZMod.natCast_mod]
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
      rw [hA_eq, List.mem_toFinset, List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨(2 * x + y) % N, ⟨x, hx, y, hy, rfl⟩, by simp [ZMod.natCast_mod]⟩
  calc k3Card N xs = l.length := rfl
    _ = #l.toFinset := (List.toFinset_card_of_nodup hnd).symm
    _ = #(l.toFinset.image fun v : ℕ => (v : ZMod N)) := (Finset.card_image_of_injOn hinj).symm
    _ = #(K A 3) := by rw [himg]

private lemma mem_k3ForY_goX (N y : ℕ) (xs acc : List ℕ) (v : ℕ) :
    v ∈ k3ForY.goX N y xs acc ↔ (∃ x ∈ xs, (2 * x + y) % N = v) ∨ v ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [k3ForY.goX]
  | cons x xr ih =>
    simp only [k3ForY.goX, ih, mem_dedupAdd, List.mem_cons]
    constructor
    · rintro (⟨x', hx', h⟩ | (rfl | hacc))
      · exact Or.inl ⟨x', Or.inr hx', h⟩
      · exact Or.inl ⟨x, Or.inl rfl, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨x', (rfl | hx'), h⟩ | hacc)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl ⟨x', hx', h⟩
      · exact Or.inr (Or.inr hacc)

private lemma nodup_k3ForY_goX (N y : ℕ) (xs acc : List ℕ) (h : acc.Nodup) : (k3ForY.goX N y xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xr ih => exact ih _ (nodup_dedupAdd _ _ h)

private lemma mem_k3ForY (N : ℕ) (xs ys acc : List ℕ) (v : ℕ) :
    v ∈ k3ForY N xs ys acc ↔ (∃ x ∈ xs, ∃ y ∈ ys, (2 * x + y) % N = v) ∨ v ∈ acc := by
  induction ys generalizing acc with
  | nil => simp [k3ForY]
  | cons y ys ih =>
    simp only [k3ForY, ih, mem_k3ForY_goX, List.mem_cons]
    constructor
    · rintro (⟨x, hx, y', hy', h⟩ | (⟨x, hx, h⟩ | hacc))
      · exact Or.inl ⟨x, hx, y', Or.inr hy', h⟩
      · exact Or.inl ⟨x, hx, y, Or.inl rfl, h⟩
      · exact Or.inr hacc
    · rintro (⟨x, hx, y', (rfl | hy'), h⟩ | hacc)
      · exact Or.inr (Or.inl ⟨x, hx, h⟩)
      · exact Or.inl ⟨x, hx, y', hy', h⟩
      · exact Or.inr (Or.inr hacc)

private lemma nodup_k3ForY (N : ℕ) (xs ys acc : List ℕ) (h : acc.Nodup) : (k3ForY N xs ys acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact h
  | cons y ys ih => exact ih _ (nodup_k3ForY_goX N y xs acc h)

private lemma countInter_eq (ys xs : List ℕ) (acc : ℕ) :
    countInter ys xs acc = acc + (xs.filter fun x => memNat x ys).length := by
  induction xs generalizing acc with
  | nil => simp [countInter]
  | cons x xs ih =>
    simp only [countInter, List.filter_cons]
    cases h : memNat x ys
    · simp [ih]
    · simp [ih]; omega

private lemma hasTwoDP2xy_sound {N : ℕ} [NeZero N] {B : Finset (ZMod N)} {ε : ZMod N → ZMod 2}
    (xs y0 y1 : List ℕ)
    (hxs : ∀ x ∈ xs, (x : ZMod N) ∈ B)
    (hy0 : ∀ y ∈ y0, (y : ZMod N) ∈ B ∧ ε (y : ZMod N) = 0)
    (hy1 : ∀ y ∈ y1, (y : ZMod N) ∈ B ∧ ε (y : ZMod N) = 1)
    (hok : hasTwoDP2xy N xs y0 y1 = true) :
    ∃ u₁ u₂ : ZMod N, u₁ ≠ u₂ ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₁) ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₁) ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₂) ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₂) := by
  have hNpos : 0 < N := NeZero.pos N
  simp only [hasTwoDP2xy, countInter_eq, zero_add] at hok
  have hge2 : 2 ≤ ((k3ForY N xs y0 []).filter fun x => memNat x (k3ForY N xs y1 [])).length :=
    Nat.le_of_ble_eq_true hok
  let L := (k3ForY N xs y0 []).filter fun x => memNat x (k3ForY N xs y1 [])
  have hnd : L.Nodup := List.Nodup.filter _ (nodup_k3ForY N xs y0 [] List.nodup_nil)
  cases hL : L with
  | nil => change L.length ≥ 2 at hge2; rw [hL] at hge2; simp at hge2
  | cons v₁ rest =>
    cases hR : rest with
    | nil => change L.length ≥ 2 at hge2; rw [hL, hR] at hge2; simp at hge2
    | cons v₂ tail =>
      have hnd' : (v₁ :: v₂ :: tail).Nodup := hR ▸ hL ▸ hnd
      have hv12 : v₁ ≠ v₂ := fun h => by
        subst h
        exact (List.nodup_cons.1 hnd').1 (by simp)
      have hv_spec : ∀ v, v ∈ L → v < N ∧
          (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = (v : ZMod N)) ∧
          (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = (v : ZMod N)) := by
        intro v hv
        rw [List.mem_filter] at hv
        obtain ⟨h0, h1⟩ := hv
        have h1' := (memNat_iff v _).1 h1
        rcases (mem_k3ForY N xs y0 [] v).1 h0 with ⟨x0, hx0, y0', hy0', rfl⟩ | hnil
        · rcases (mem_k3ForY N xs y1 [] _).1 h1' with ⟨x1, hx1, y1', hy1', heq1⟩ | hnil2
          · refine ⟨Nat.mod_lt _ hNpos, ?_, ?_⟩
            · exact ⟨(x0 : ZMod N), hxs x0 hx0, (y0' : ZMod N), (hy0 y0' hy0').1, (hy0 y0' hy0').2,
                by simp [ZMod.natCast_mod]⟩
            · refine ⟨(x1 : ZMod N), hxs x1 hx1, (y1' : ZMod N), (hy1 y1' hy1').1, (hy1 y1' hy1').2, ?_⟩
              have hcast := (ZMod.natCast_eq_natCast_iff' (2 * x1 + y1') (2 * x0 + y0') N).2
                (by simpa [Nat.mod_mod] using heq1)
              push_cast at hcast
              simpa [ZMod.natCast_mod] using hcast
          · simp at hnil2
        · simp at hnil
      obtain ⟨hv1lt, hv10, hv11⟩ := hv_spec v₁ (by rw [hL]; simp)
      obtain ⟨hv2lt, hv20, hv21⟩ := hv_spec v₂ (by rw [hL, hR]; simp)
      have hneZ : (v₁ : ZMod N) ≠ (v₂ : ZMod N) := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv1lt, Nat.mod_eq_of_lt hv2lt] at hv
        exact hv12 hv
      exact ⟨(v₁ : ZMod N), (v₂ : ZMod N), hneZ, hv10, hv11, hv20, hv21⟩

/-- Helper to sort 3 distinct `ZMod N` elements by `.val`. -/
private lemma sort3_zmod {N : ℕ} [NeZero N] {x y z : ZMod N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < N ∧
      ({x, y, z} : Finset (ZMod N)) = {(a : ZMod N), (b : ZMod N), (c : ZMod N)} := by
  have hxlt := ZMod.val_lt x
  have hylt := ZMod.val_lt y
  have hzlt := ZMod.val_lt z
  have hvxy : x.val ≠ y.val := fun h => hxy (ZMod.val_injective N h)
  have hvxz : x.val ≠ z.val := fun h => hxz (ZMod.val_injective N h)
  have hvyz : y.val ≠ z.val := fun h => hyz (ZMod.val_injective N h)
  have hmk : ∀ u v w : ZMod N, u.val < v.val → v.val < w.val → ({x, y, z} : Finset (ZMod N)) = {u, v, w} →
      ∃ a b c : ℕ, a < b ∧ b < c ∧ c < N ∧
        ({x, y, z} : Finset (ZMod N)) = {(a : ZMod N), (b : ZMod N), (c : ZMod N)} := by
    intro u v w h1 h2 heq
    exact ⟨u.val, v.val, w.val, h1, h2, ZMod.val_lt w, by simpa only [ZMod.natCast_zmod_val] using heq⟩
  rcases lt_or_gt_of_ne hvxy with h1 | h1 <;> rcases lt_or_gt_of_ne hvxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hvyz with h3 | h3
  · exact hmk x y z h1 h3 rfl
  · exact hmk x z y h2 h3 (by ext t; simp; tauto)
  · omega
  · exact hmk z x y h2 h1 (by ext t; simp; tauto)
  · exact hmk y x z h1 h2 (by ext t; simp; tauto)
  · omega
  · exact hmk y z x h3 h2 (by ext t; simp; tauto)
  · exact hmk z y x h3 h1 (by ext t; simp; tauto)

/-- **Finite certificate 1 (`N = 12`):** no valid 4-set `{0, 6, o1, o2}` with `o1, o2` odd. -/
theorem no_valid_12_anti (A : Finset (ZMod 12)) (hcard : #A = 4) (h0 : (0 : ZMod 12) ∈ A)
    (h6 : (6 : ZMod 12) ∈ A) (hev2 : #(A.filter fun a => a.val % 2 = 0) = 2)
    (hA : IsValidMod A) : False := by
  classical
  let E := (A.erase 0).erase 6
  have h60 : (6 : ZMod 12) ≠ 0 := by decide
  have h6e : (6 : ZMod 12) ∈ A.erase 0 := Finset.mem_erase.2 ⟨h60, h6⟩
  have hEcard : #E = 2 := by
    rw [Finset.card_erase_of_mem h6e, Finset.card_erase_of_mem h0, hcard]
  obtain ⟨x, y, hxy, hEeq⟩ := Finset.card_eq_two.1 hEcard
  have hEv_eq : A.filter (fun a => a.val % 2 = 0) = {0, 6} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.2 ⟨h0, by decide⟩
      · exact Finset.mem_filter.2 ⟨h6, by decide⟩
    · rw [hev2, Finset.card_pair h60.symm]
  have hodd_E : ∀ z ∈ E, z.val % 2 = 1 := by
    intro z hz
    have hzA : z ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hnz0 : z ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hnz6 : z ≠ 6 := Finset.ne_of_mem_erase hz
    have hne : z.val % 2 ≠ 0 := by
      intro h0'
      have : z ∈ A.filter fun a => a.val % 2 = 0 := Finset.mem_filter.2 ⟨hzA, h0'⟩
      rw [hEv_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hnz0 hnz6
    omega
  -- Sort x.val, y.val into o1 < o2
  have hvxy : x.val ≠ y.val := fun h => hxy (ZMod.val_injective 12 h)
  obtain ⟨o1, o2, ho12, ho1_odd, ho2_odd, ho1lt, ho2lt, ho1A, ho2A⟩ :
      ∃ o1 o2 : ℕ, o1 < o2 ∧ o1 % 2 = 1 ∧ o2 % 2 = 1 ∧ o1 < 12 ∧ o2 < 12 ∧
        (o1 : ZMod 12) ∈ A ∧ (o2 : ZMod 12) ∈ A := by
    have hxE : x ∈ E := by rw [hEeq]; simp
    have hyE : y ∈ E := by rw [hEeq]; simp
    rcases lt_or_gt_of_ne hvxy with hlt | hgt
    · exact ⟨x.val, y.val, hlt, hodd_E x hxE, hodd_E y hyE, ZMod.val_lt x, ZMod.val_lt y,
        by simpa only [ZMod.natCast_zmod_val] using Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxE),
        by simpa only [ZMod.natCast_zmod_val] using Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyE)⟩
    · exact ⟨y.val, x.val, hgt, hodd_E y hyE, hodd_E x hxE, ZMod.val_lt y, ZMod.val_lt x,
        by simpa only [ZMod.natCast_zmod_val] using Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyE),
        by simpa only [ZMod.natCast_zmod_val] using Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxE)⟩
  have hok : q2k2Ok 12 [0, 6, o1, o2] = true := by
    apply q2k2Ok_of_valid hA [0, 6, o1, o2]
    · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
  -- Contradicts `check12_ok` by enumerating the 6 odd values `1, 3, 5, 7, 9, 11`!
  have h1 : o1 = 1 ∨ o1 = 3 ∨ o1 = 5 ∨ o1 = 7 ∨ o1 = 9 ∨ o1 = 11 := by omega
  have h2 : o2 = 1 ∨ o2 = 3 ∨ o2 = 5 ∨ o2 = 7 ∨ o2 = 9 ∨ o2 = 11 := by omega
  have hchk := check12_ok
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | (simp [q2k2Ok, pairSums, pairSums.go, noDupNat, allNotIn, memNat] at hok)

/-- **Finite certificate 2 (`m = 3, N = 7`):** valid 3-set with `0 ∈ B` has `#(K B 3) = 6`
AND `∃ u₁ ≠ u₂` each realized as `2*x + y` with both `ε`-parities for every nonconstant `ε`. -/
theorem small_core_7 {B : Finset (ZMod 7)} (hcard : #B = 3) (h0 : (0 : ZMod 7) ∈ B)
    (hB : IsValidMod B) :
    #(K B 3) = 6 ∧
    (∀ ε : ZMod 7 → ZMod 2, (∃ x ∈ B, ε x = 0) → (∃ y ∈ B, ε y = 1) →
      ∃ u₁ u₂ : ZMod 7, u₁ ≠ u₂ ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₁) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₁) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₂) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₂)) := by
  classical
  -- Scale by `u⁻¹` for some `u ∈ B.erase 0` so `{0, 1} ⊆ B'`!
  have hne : (B.erase 0).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem h0, hcard]; omega)
  obtain ⟨u, huE⟩ := hne
  have hu0 : u ≠ 0 := Finset.ne_of_mem_erase huE
  have huB : u ∈ B := Finset.mem_of_mem_erase huE
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hu_inv : u⁻¹ * u = 1 := inv_mul_cancel₀ hu0
  have hmul_inj : Function.Injective fun x : ZMod 7 => u⁻¹ * x :=
    mul_right_injective₀ (inv_ne_zero hu0)
  let B' := B.image fun x => u⁻¹ * x
  have hB'card : #B' = 3 := by rw [Finset.card_image_of_injective _ hmul_inj, hcard]
  have hB'0 : (0 : ZMod 7) ∈ B' := Finset.mem_image.2 ⟨0, h0, by simp⟩
  have hB'1 : (1 : ZMod 7) ∈ B' := Finset.mem_image.2 ⟨u, huB, hu_inv⟩
  have hB'v : IsValidMod B' := by
    have := isValidMod_affine u⁻¹ 0 hmul_inj hB
    simpa only [add_zero] using this
  have h10 : (1 : ZMod 7) ≠ 0 := by norm_num
  have hEcard : #((B'.erase 0).erase 1) = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h10, hB'1⟩), Finset.card_erase_of_mem hB'0, hB'card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hEcard
  have hwB' : w ∈ B' := by
    have : w ∈ (B'.erase 0).erase 1 := by rw [hw_eq]; simp
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
  have hw0 : w ≠ 0 := by
    have : w ∈ (B'.erase 0).erase 1 := by rw [hw_eq]; simp
    exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase this)
  have hw1 : w ≠ 1 := by
    have : w ∈ (B'.erase 0).erase 1 := by rw [hw_eq]; simp
    exact Finset.ne_of_mem_erase this
  have hB'eq : B' = {0, 1, w} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases h0' : z = 0
      · exact Or.inl h0'
      · by_cases h1' : z = 1
        · exact Or.inr (Or.inl h1')
        · right; right
          have : z ∈ (B'.erase 0).erase 1 := Finset.mem_erase.2 ⟨h1', Finset.mem_erase.2 ⟨h0', hz⟩⟩
          rw [hw_eq, Finset.mem_singleton] at this; exact this
    · rintro (rfl | rfl | rfl) <;> assumption
  let a := w.val
  have ha_ge2 : 2 ≤ a := by
    have h0' : a ≠ 0 := fun h => hw0 (ZMod.val_injective 7 (by simpa [a] using h))
    have h1' : a ≠ 1 := fun h => hw1 (ZMod.val_injective 7 (by
      have h1v : (1 : ZMod 7).val = 1 := ZMod.val_one 7
      simpa [a, h1v] using h))
    omega
  have ha_lt7 : a < 7 := ZMod.val_lt w
  have ha_cast : (a : ZMod 7) = w := ZMod.natCast_zmod_val w
  have hlist_eq : B' = (([0, 1, a] : List ℕ).map fun x : ℕ => (x : ZMod 7)).toFinset := by
    rw [hB'eq]; ext z; simp [ha_cast]
  have hq2 : q2k2Ok 7 [0, 1, a] = true := by
    apply q2k2Ok_of_valid hB'v [0, 1, a]
    · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
      · exact hB'0
      · exact hB'1
      · rw [ha_cast]; exact hwB'
  have hchk := allFrom_spec check7_ok a ha_ge2 (by omega)
  simp only [hq2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hk3_eq, hdp1⟩, hdp2⟩, hdp3⟩ := hchk
  -- Scaling preserves `K B 3`: `K B' 3 = (K B 3).image (u⁻¹ * ·)`!
  have hK3_img : K B' 3 = (K B 3).image fun z => u⁻¹ * z := by
    ext z
    simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
      Finset.mem_biUnion, Finset.mem_image]
    have hS1 : S B 1 = B := by ext t; simp [S]
    have hS1' : S B' 1 = B' := by ext t; simp [S]
    rw [hS1, hS1']
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, y', hy', rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      exact ⟨2 * x + y, ⟨2 * x, ⟨x, hx, rfl⟩, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
      exact ⟨2 * (u⁻¹ * x), ⟨u⁻¹ * x, Finset.mem_image_of_mem _ hx, rfl⟩,
        u⁻¹ * y, Finset.mem_image_of_mem _ hy, by ring⟩
  refine ⟨?_, ?_⟩
  · have hc' : #(K B' 3) = 6 := by
      rw [← k3Card_eq_card_K3 [0, 1, a] hlist_eq]
      exact Nat.eq_of_beq_eq_true hk3_eq
    rw [hK3_img, Finset.card_image_of_injective _ hmul_inj] at hc'
    exact hc'
  · intro ε hε0 hε1
    -- Define `ε' : ZMod 7 → ZMod 2` on `B'` by `ε'(x) = ε(u * x) + ε(0)` (so `ε'(0) = 0` and nonconstant!).
    let ε' : ZMod 7 → ZMod 2 := fun x => ε (u * x) + ε 0
    have hε'0 : ε' 0 = 0 := by
      simp only [ε', mul_zero]
      have : ∀ t : ZMod 2, t + t = 0 := by decide
      exact this (ε 0)
    have hε'nc : ε' 1 = 1 ∨ ε' w = 1 := by
      by_contra hno
      push Not at hno
      have hz2 : ∀ t : ZMod 2, t ≠ 1 → t = 0 := by decide
      have h1z : ε' 1 = 0 := hz2 _ hno.1
      have hwz : ε' w = 0 := hz2 _ hno.2
      have hconst : ∀ z ∈ B, ε z = ε 0 := by
        intro z hz
        have hz' : u⁻¹ * z ∈ B' := Finset.mem_image_of_mem _ hz
        rw [hB'eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz'
        have huz : u * (u⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        have hsum0 : ε z + ε 0 = 0 := by
          rcases hz' with he | he | he
          · have := congrArg (u * ·) he; rw [huz, mul_zero] at this; subst this; exact hε'0
          · have := h1z; simp only [ε'] at this; rw [← he, huz] at this; exact this
          · have := hwz; simp only [ε'] at this; rw [← he, huz] at this; exact this
        have : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
        exact this _ _ hsum0
      obtain ⟨x0, hx0, h0v⟩ := hε0
      obtain ⟨x1, hx1, h1v⟩ := hε1
      have := (hconst x0 hx0).trans (hconst x1 hx1).symm
      rw [h0v, h1v] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
    -- Apply `hasTwoDP2xy_sound` to whichever of the 3 cases `(ε' 1, ε' w) ∈ {(0,1), (1,0), (1,1)}` holds!
    have h2b : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have hdp' : ∃ v₁ v₂ : ZMod 7, v₁ ≠ v₂ ∧
        (∃ x ∈ B', ∃ y ∈ B', ε' y = 0 ∧ 2 * x + y = v₁) ∧
        (∃ x ∈ B', ∃ y ∈ B', ε' y = 1 ∧ 2 * x + y = v₁) ∧
        (∃ x ∈ B', ∃ y ∈ B', ε' y = 0 ∧ 2 * x + y = v₂) ∧
        (∃ x ∈ B', ∃ y ∈ B', ε' y = 1 ∧ 2 * x + y = v₂) := by
      have hxs : ∀ x ∈ ([0, 1, a] : List ℕ), (x : ZMod 7) ∈ B' := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · exact hB'0
        · exact hB'1
        · rw [ha_cast]; exact hwB'
      rcases h2b (ε' 1) with h10' | h11' <;> rcases h2b (ε' w) with hw0' | hw1'
      · exfalso; rcases hε'nc with h | h
        · rw [h10'] at h; exact absurd h (by decide)
        · rw [hw0'] at h; exact absurd h (by decide)
      · exact hasTwoDP2xy_sound [0, 1, a] [0, 1] [a] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl; exact ⟨hB'0, hε'0⟩; exact ⟨hB'1, h10'⟩)
          (fun y hy => by simp at hy; subst hy; rw [ha_cast]; exact ⟨hwB', hw1'⟩) hdp1
      · exact hasTwoDP2xy_sound [0, 1, a] [0, a] [1] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl; exact ⟨hB'0, hε'0⟩; rw [ha_cast]; exact ⟨hwB', hw0'⟩)
          (fun y hy => by simp at hy; subst hy; exact ⟨hB'1, h11'⟩) hdp2
      · exact hasTwoDP2xy_sound [0, 1, a] [0] [1, a] hxs
          (fun y hy => by simp at hy; subst hy; exact ⟨hB'0, hε'0⟩)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl; exact ⟨hB'1, h11'⟩; rw [ha_cast]; exact ⟨hwB', hw1'⟩) hdp3
    -- Pull `v₁, v₂` back to `B` via `u * ·` (and flip parity if `ε 0 = 1`)!
    obtain ⟨v₁, v₂, hv12, hv10, hv11, hv20, hv21⟩ := hdp'
    have hpull : ∀ v r, (∃ x ∈ B', ∃ y ∈ B', ε' y = r ∧ 2 * x + y = v) →
        ∃ x ∈ B, ∃ y ∈ B, ε y = r + ε 0 ∧ 2 * x + y = u * v := by
      rintro v r ⟨x', hx', y', hy', her, heq⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have huy : u * (u⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      have hux : u * (u⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      refine ⟨x, hx, y, hy, ?_, ?_⟩
      · simp only [ε', huy] at her
        have : ∀ p q r' : ZMod 2, p + q = r' → p = r' + q := by decide
        exact this _ _ _ her
      · calc 2 * x + y = u * (2 * (u⁻¹ * x) + u⁻¹ * y) := by rw [mul_add, mul_left_comm, hux, huy]
          _ = u * v := by rw [heq]
    have huv12 : u * v₁ ≠ u * v₂ := fun h => hv12 (mul_left_cancel₀ hu0 h)
    rcases h2b (ε 0) with hεz | hεo
    · refine ⟨u * v₁, u * v₂, huv12, ?_, ?_, ?_, ?_⟩
      · simpa [hεz] using hpull v₁ 0 hv10
      · simpa [hεz] using hpull v₁ 1 hv11
      · simpa [hεz] using hpull v₂ 0 hv20
      · simpa [hεz] using hpull v₂ 1 hv21
    · refine ⟨u * v₁, u * v₂, huv12, ?_, ?_, ?_, ?_⟩
      · have h := hpull v₁ 1 hv11; simpa [hεo, show (1 : ZMod 2) + 1 = 0 by decide] using h
      · have h := hpull v₁ 0 hv10; simpa [hεo] using h
      · have h := hpull v₂ 1 hv21; simpa [hεo, show (1 : ZMod 2) + 1 = 0 by decide] using h
      · have h := hpull v₂ 0 hv20; simpa [hεo] using h

set_option maxHeartbeats 400000 in
/-- **Finite certificate 3 (`m = 4, N = 15`):** valid 4-set with `0 ∈ B` satisfies:
(a) `∃ u₁ ≠ u₂` each realized as `2*x + y` with both `ε`-parities for every nonconstant `ε`;
(b) `R1.H2.R1.H3` at `M = 15, #C = 3`. -/
theorem small_core_15 {B : Finset (ZMod 15)} (hcard : #B = 4) (h0 : (0 : ZMod 15) ∈ B)
    (hB : IsValidMod B) :
    (∀ ε : ZMod 15 → ZMod 2, (∃ x ∈ B, ε x = 0) → (∃ y ∈ B, ε y = 1) →
      ∃ u₁ u₂ : ZMod 15, u₁ ≠ u₂ ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₁) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₁) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₂) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₂)) ∧
    (∀ b : ZMod 15 → ZMod 2,
      (∃ x ∈ B.erase 0, b x = 0) → (∃ x ∈ B.erase 0, b x = 1) →
      (∀ x ∈ B.erase 0, ∀ y ∈ B.erase 0, ∀ z ∈ B.erase 0, 2 * x + y = z → b y = b z) →
      (∀ m : ZMod 15 → ℕ, (∑ x ∈ B.erase 0, m x) = 5 →
        (∑ x ∈ B.erase 0, (m x : ZMod 15) * x) = ∑ x ∈ B.erase 0, x →
        (∑ x ∈ B.erase 0, (m x : ZMod 2) * b x) = ∑ x ∈ B.erase 0, b x) → False) := by
  classical
  have hEcard : #(B.erase 0) = 3 := by rw [Finset.card_erase_of_mem h0, hcard]
  obtain ⟨x, y, z, hxy, hxz, hyz, hEeq⟩ := Finset.card_eq_three.1 hEcard
  obtain ⟨a, b, c, hab, hbc, hc15, hsort⟩ := sort3_zmod hxy hxz hyz
  rw [hsort] at hEeq
  have ha1 : 1 ≤ a := by
    by_contra h0a
    have ha0 : a = 0 := by omega
    have hmem : (0 : ZMod 15) ∈ B.erase 0 := by rw [hEeq, ha0]; simp
    exact (Finset.mem_erase.1 hmem).1 rfl
  have hBeq : B = {0, (a : ZMod 15), (b : ZMod 15), (c : ZMod 15)} := by
    rw [← Finset.insert_erase h0, hEeq]
  have haB : (a : ZMod 15) ∈ B := by rw [hBeq]; simp
  have hbB : (b : ZMod 15) ∈ B := by rw [hBeq]; simp
  have hcB : (c : ZMod 15) ∈ B := by rw [hBeq]; simp
  have hq2_ab : q2k2Ok 15 [0, a, b] = true :=
    q2k2Ok_of_valid hB [0, a, b]
      (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl <;> omega)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption)
  have hq2_abc : q2k2Ok 15 [0, a, b, c] = true :=
    q2k2Ok_of_valid hB [0, a, b, c]
      (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
  -- Prove `ss8Ok15 a b c = true` from `anchored_subset_sums_inj h0 hB`!
  have hss8 : ss8Ok15 a b c = true := by
    rw [ss8Ok15, noDupNat_iff]
    let subsets : List (Finset (ZMod 15)) :=
      [∅, {(a : ZMod 15)}, {(b : ZMod 15)}, {(a : ZMod 15), (b : ZMod 15)},
       {(c : ZMod 15)}, {(a : ZMod 15), (c : ZMod 15)}, {(b : ZMod 15), (c : ZMod 15)},
       {(a : ZMod 15), (b : ZMod 15), (c : ZMod 15)}]
    have habZ : (a : ZMod 15) ≠ (b : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hacZ : (a : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hbcZ : (b : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hnd_sub : subsets.Nodup := by
      let tags : List (Bool × Bool × Bool) :=
        [(false,false,false), (true,false,false), (false,true,false), (true,true,false),
         (false,false,true), (true,false,true), (false,true,true), (true,true,true)]
      have htags_nd : tags.Nodup := by decide
      let tagOf : Finset (ZMod 15) → Bool × Bool × Bool :=
        fun S => (decide ((a : ZMod 15) ∈ S), decide ((b : ZMod 15) ∈ S), decide ((c : ZMod 15) ∈ S))
      have hmap_tag : subsets.map tagOf = tags := by
        simp only [subsets, tags, tagOf, List.map_cons, List.map_nil, Finset.notMem_empty,
          Finset.mem_singleton, Finset.mem_insert, habZ, hacZ, hbcZ, habZ.symm, hacZ.symm, hbcZ.symm,
          or_false, or_true, decide_true, decide_false]
      exact List.Nodup.of_map tagOf (hmap_tag ▸ htags_nd)
    have hinj := anchored_subset_sums_inj h0 hB
    have hmap : subsets.map (fun T => (∑ u ∈ T, (u - 0)).val)
        = [0, a, b, (a + b) % 15, c, (a + c) % 15, (b + c) % 15, (a + b + c) % 15] := by
      simp only [subsets, List.map_cons, List.map_nil, sub_zero, Finset.sum_empty, Finset.sum_singleton,
        Finset.sum_pair habZ, Finset.sum_pair hacZ, Finset.sum_pair hbcZ]
      have h3sum : ∑ u ∈ ({(a : ZMod 15), (b : ZMod 15), (c : ZMod 15)} : Finset (ZMod 15)), u
          = (a : ZMod 15) + (b : ZMod 15) + (c : ZMod 15) := by
        rw [Finset.sum_insert (by simp [habZ, hacZ]), Finset.sum_pair hbcZ]; ring
      rw [h3sum]
      simp only [ZMod.val_zero, ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show a < 15 by omega), Nat.mod_eq_of_lt (show b < 15 by omega),
        Nat.mod_eq_of_lt (show c < 15 by omega)]
    rw [← hmap]
    refine List.Nodup.map_on ?_ hnd_sub
    intro T₁ hT₁ T₂ hT₂ heqv
    have hsub1 : T₁ ⊆ B.erase 0 := by
      rw [hEeq]; simp only [subsets, List.mem_cons, List.not_mem_nil, or_false] at hT₁
      rcases hT₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro u hu; simp at hu ⊢; try tauto)
    have hsub2 : T₂ ⊆ B.erase 0 := by
      rw [hEeq]; simp only [subsets, List.mem_cons, List.not_mem_nil, or_false] at hT₂
      rcases hT₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro u hu; simp at hu ⊢; try tauto)
    exact hinj (Finset.mem_powerset.2 hsub1) (Finset.mem_powerset.2 hsub2) (ZMod.val_injective 15 heqv)
  -- Prove `q3k3Ok15 a b c = true` from `card_Q hB 3` + `disjoint_Q_K hB 3`!
  have hq3k3 : q3k3Ok15 a b c = true := by
    have habZ : (a : ZMod 15) ≠ (b : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hacZ : (a : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hbcZ : (b : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h0aZ : (0 : ZMod 15) ≠ (a : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h0bZ : (0 : ZMod 15) ≠ (b : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h0cZ : (0 : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hq3_mem : ∀ v ∈ [(a + b) % 15, (a + c) % 15, (b + c) % 15, (a + b + c) % 15], (v : ZMod 15) ∈ Q B 3 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [Q, Finset.mem_image]
      rcases hv with rfl | rfl | rfl | rfl
      · refine ⟨{0, (a : ZMod 15), (b : ZMod 15)}, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [h0aZ, h0bZ]), Finset.card_pair habZ]
        · rw [Finset.sum_insert (by simp [h0aZ, h0bZ]), Finset.sum_pair habZ, zero_add]; simp [ZMod.natCast_mod]
      · refine ⟨{0, (a : ZMod 15), (c : ZMod 15)}, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [h0aZ, h0cZ]), Finset.card_pair hacZ]
        · rw [Finset.sum_insert (by simp [h0aZ, h0cZ]), Finset.sum_pair hacZ, zero_add]; simp [ZMod.natCast_mod]
      · refine ⟨{0, (b : ZMod 15), (c : ZMod 15)}, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [h0bZ, h0cZ]), Finset.card_pair hbcZ]
        · rw [Finset.sum_insert (by simp [h0bZ, h0cZ]), Finset.sum_pair hbcZ, zero_add]; simp [ZMod.natCast_mod]
      · refine ⟨{(a : ZMod 15), (b : ZMod 15), (c : ZMod 15)}, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [habZ, hacZ]), Finset.card_pair hbcZ]
        · rw [Finset.sum_insert (by simp [habZ, hacZ]), Finset.sum_pair hbcZ]; simp [ZMod.natCast_mod, add_assoc]
    have hnd_q3 : [(a + b) % 15, (a + c) % 15, (b + c) % 15, (a + b + c) % 15].Nodup := by
      have hss := (noDupNat_iff _).1 hss8
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true] at hss ⊢
      tauto
    have hnotK3 : ∀ v ∈ [(a + b) % 15, (a + c) % 15, (b + c) % 15, (a + b + c) % 15],
        memNat v (k3SetAux 15 [0, a, b, c] [0, a, b, c] []) = false := by
      intro v hv
      cases hm : memNat v (k3SetAux 15 [0, a, b, c] [0, a, b, c] [])
      · rfl
      · exfalso
        rcases (mem_k3SetAux 15 [0, a, b, c] [0, a, b, c] [] v).1 ((memNat_iff _ _).1 hm) with
          ⟨x', hx', y', hy', heq⟩ | hnil
        · have hx'B : (x' : ZMod 15) ∈ B := by simp at hx'; rcases hx' with rfl | rfl | rfl | rfl <;> assumption
          have hy'B : (y' : ZMod 15) ∈ B := by simp at hy'; rcases hy' with rfl | rfl | rfl | rfl <;> assumption
          have hK : (v : ZMod 15) ∈ K B 3 := by
            simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
              Finset.mem_biUnion, Finset.mem_image]
            have hS1 : S B 1 = B := by ext t; simp [S]
            rw [hS1]
            exact ⟨2 * (x' : ZMod 15), ⟨(x' : ZMod 15), hx'B, rfl⟩, (y' : ZMod 15), hy'B,
              by rw [← heq]; simp [ZMod.natCast_mod]⟩
          exact Finset.disjoint_left.1 (disjoint_Q_K hB 3) (hq3_mem v hv) hK
        · simp at hnil
    have hnk0 := hnotK3 ((a + b) % 15) (by simp)
    have hnk1 := hnotK3 ((a + c) % 15) (by simp)
    have hnk2 := hnotK3 ((b + c) % 15) (by simp)
    have hnk3 := hnotK3 ((a + b + c) % 15) (by simp)
    simp only [q3k3Ok15, (noDupNat_iff _).2 hnd_q3, hnk0, hnk1, hnk2, hnk3, Bool.not_false, Bool.and_self]
  -- Extract ALL checks for `(a, b, c)` from `check15All_ok`!
  have hchkA := allFrom_spec check15All_ok a ha1 (by omega)
  have hchkB := allFrom_spec hchkA b (by omega) (by omega)
  simp only [hq2_ab, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchkB
  have hchkC := allFrom_spec hchkB c (by omega) (by omega)
  simp only [hq2_abc, hss8, hq3k3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at hchkC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdp1, hdp2⟩, hdp3⟩, hdp4⟩, hdp5⟩, hdp6⟩, hdp7⟩, hh1⟩, hh2⟩, hh3⟩, hh4⟩, hh5⟩, hh6⟩ := hchkC
  have h2b : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  refine ⟨?_, ?_⟩
  · -- Part (a): `exists_two_dp2xy` for every nonconstant `ε`!
    intro ε hε0 hε1
    let ε' : ZMod 15 → ZMod 2 := fun x => ε x + ε 0
    have hε'0 : ε' 0 = 0 := by simp only [ε']; exact (by decide : ∀ t : ZMod 2, t + t = 0) (ε 0)
    have hxs : ∀ x ∈ ([0, a, b, c] : List ℕ), (x : ZMod 15) ∈ B := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hdp' : ∃ v₁ v₂ : ZMod 15, v₁ ≠ v₂ ∧
        (∃ x ∈ B, ∃ y ∈ B, ε' y = 0 ∧ 2 * x + y = v₁) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε' y = 1 ∧ 2 * x + y = v₁) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε' y = 0 ∧ 2 * x + y = v₂) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε' y = 1 ∧ 2 * x + y = v₂) := by
      rcases h2b (ε' a) with ha0 | ha1' <;> rcases h2b (ε' b) with hb0 | hb1 <;>
        rcases h2b (ε' c) with hc0 | hc1
      · exfalso
        have hconst : ∀ z ∈ B, ε z = ε 0 := by
          intro z hz; rw [hBeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          have h0s : ε z + ε 0 = 0 := by
            rcases hz with rfl | rfl | rfl | rfl
            · exact hε'0
            · exact ha0
            · exact hb0
            · exact hc0
          exact (by decide : ∀ p q : ZMod 2, p + q = 0 → p = q) _ _ h0s
        obtain ⟨x0, hx0, h0v⟩ := hε0; obtain ⟨x1, hx1, h1v⟩ := hε1
        have := (hconst x0 hx0).trans (hconst x1 hx1).symm
        rw [h0v, h1v] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
      · exact hasTwoDP2xy_sound [0, a, b, c] [0, a, b] [c] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
          (fun y hy => by simp at hy; subst hy; exact ⟨hcB, hc1⟩) hdp1
      · exact hasTwoDP2xy_sound [0, a, b, c] [0, a, c] [b] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
          (fun y hy => by simp at hy; subst hy; exact ⟨hbB, hb1⟩) hdp2
      · exact hasTwoDP2xy_sound [0, a, b, c] [0, a] [b, c] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩) hdp3
      · exact hasTwoDP2xy_sound [0, a, b, c] [0, b, c] [a] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
          (fun y hy => by simp at hy; subst hy; exact ⟨haB, ha1'⟩) hdp4
      · exact hasTwoDP2xy_sound [0, a, b, c] [0, b] [a, c] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩) hdp5
      · exact hasTwoDP2xy_sound [0, a, b, c] [0, c] [a, b] hxs
          (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩) hdp6
      · exact hasTwoDP2xy_sound [0, a, b, c] [0] [a, b, c] hxs
          (fun y hy => by simp at hy; subst hy; exact ⟨h0, hε'0⟩)
          (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩) hdp7
    obtain ⟨v₁, v₂, hv12, hv10, hv11, hv20, hv21⟩ := hdp'
    have hflip : ∀ v r, (∃ x ∈ B, ∃ y ∈ B, ε' y = r ∧ 2 * x + y = v) →
        ∃ x ∈ B, ∃ y ∈ B, ε y = r + ε 0 ∧ 2 * x + y = v := by
      rintro v r ⟨x, hx, y, hy, her, heq⟩
      exact ⟨x, hx, y, hy, (by decide : ∀ p q r' : ZMod 2, p + q = r' → p = r' + q) _ _ _ her, heq⟩
    rcases h2b (ε 0) with hεz | hεo
    · exact ⟨v₁, v₂, hv12, by simpa [hεz] using hflip v₁ 0 hv10, by simpa [hεz] using hflip v₁ 1 hv11,
        by simpa [hεz] using hflip v₂ 0 hv20, by simpa [hεz] using hflip v₂ 1 hv21⟩
    · exact ⟨v₁, v₂, hv12,
        by simpa [hεo, show (1 : ZMod 2) + 1 = 0 by decide] using hflip v₁ 1 hv11,
        by simpa [hεo] using hflip v₁ 0 hv10,
        by simpa [hεo, show (1 : ZMod 2) + 1 = 0 by decide] using hflip v₂ 1 hv21,
        by simpa [hεo] using hflip v₂ 0 hv20⟩
  · -- Part (b): `R1.H2.R1.H3` at `M = 15, #C = 3`!
    intro col hcol0 hcol1 hedge hdeg5
    have habZ : (a : ZMod 15) ≠ (b : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hacZ : (a : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hbcZ : (b : ZMod 15) ≠ (c : ZMod 15) := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have haE : (a : ZMod 15) ∈ B.erase 0 := by rw [hEeq]; simp
    have hbE : (b : ZMod 15) ∈ B.erase 0 := by rw [hEeq]; simp
    have hcE : (c : ZMod 15) ∈ B.erase 0 := by rw [hEeq]; simp
    have hsumE : ∀ f : ZMod 15 → ZMod 15, ∑ u ∈ B.erase 0, f u = f a + f b + f c := by
      intro f; rw [hEeq, Finset.sum_insert (by simp [habZ, hacZ]), Finset.sum_pair hbcZ]; ring
    have hsumE2 : ∀ f : ZMod 15 → ZMod 2, ∑ u ∈ B.erase 0, f u = f a + f b + f c := by
      intro f; rw [hEeq, Finset.sum_insert (by simp [habZ, hacZ]), Finset.sum_pair hbcZ]; ring
    have hsumEN : ∀ f : ZMod 15 → ℕ, ∑ u ∈ B.erase 0, f u = f a + f b + f c := by
      intro f; rw [hEeq, Finset.sum_insert (by simp [habZ, hacZ]), Finset.sum_pair hbcZ]; omega
    have href : ∀ b0 b1 b2 : ℕ, col a = (b0 : ZMod 2) → col b = (b1 : ZMod 2) → col c = (b2 : ZMod 2) →
        b0 < 2 → b1 < 2 → b2 < 2 → h3Refuted15 a b c b0 b1 b2 = true → False := by
      intro b0 b1 b2 hca hcb hcc hb0lt hb1lt hb2lt hrf
      simp only [h3Refuted15, Bool.or_eq_true] at hrf
      rcases hrf with heb | hopp
      · -- Edge break!
        have hchk_abs : ∀ x y by_ : ℕ, (x : ZMod 15) ∈ B.erase 0 → (y : ZMod 15) ∈ B.erase 0 →
            col y = (by_ : ZMod 2) → by_ < 2 →
            edgeChk15 a b c b0 b1 b2 x y by_ = true → False := by
          intro x y by_ hxE hyE hcy hbylt hbr
          simp only [edgeChk15, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbr
          have hne_z2 : ∀ p q : ℕ, p < 2 → q < 2 → Nat.beq p q = false → (p : ZMod 2) ≠ (q : ZMod 2) := by
            intro p q hp hq hbf heq
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hv
            subst hv; simp at hbf
          rcases hbr with (⟨he, hne⟩ | ⟨he, hne⟩) | ⟨he, hne⟩
          · have h2xy : 2 * (x : ZMod 15) + (y : ZMod 15) = (a : ZMod 15) := by
              have := Nat.eq_of_beq_eq_true he
              have := congrArg (fun t : ℕ => (t : ZMod 15)) this; simpa [ZMod.natCast_mod] using this
            have := hedge _ hxE _ hyE _ haE h2xy
            rw [hcy, hca] at this; exact hne_z2 _ _ hbylt hb0lt hne this
          · have h2xy : 2 * (x : ZMod 15) + (y : ZMod 15) = (b : ZMod 15) := by
              have := Nat.eq_of_beq_eq_true he
              have := congrArg (fun t : ℕ => (t : ZMod 15)) this; simpa [ZMod.natCast_mod] using this
            have := hedge _ hxE _ hyE _ hbE h2xy
            rw [hcy, hcb] at this; exact hne_z2 _ _ hbylt hb1lt hne this
          · have h2xy : 2 * (x : ZMod 15) + (y : ZMod 15) = (c : ZMod 15) := by
              have := Nat.eq_of_beq_eq_true he
              have := congrArg (fun t : ℕ => (t : ZMod 15)) this; simpa [ZMod.natCast_mod] using this
            have := hedge _ hxE _ hyE _ hcE h2xy
            rw [hcy, hcc] at this; exact hne_z2 _ _ hbylt hb2lt hne this
        simp only [edgeBreaks15, Bool.or_eq_true] at heb
        rcases heb with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
        · exact hchk_abs a a b0 haE haE hca hb0lt h
        · exact hchk_abs a b b1 haE hbE hcb hb1lt h
        · exact hchk_abs a c b2 haE hcE hcc hb2lt h
        · exact hchk_abs b a b0 hbE haE hca hb0lt h
        · exact hchk_abs b b b1 hbE hbE hcb hb1lt h
        · exact hchk_abs b c b2 hbE hcE hcc hb2lt h
        · exact hchk_abs c a b0 hcE haE hca hb0lt h
        · exact hchk_abs c b b1 hcE hbE hcb hb1lt h
        · exact hchk_abs c c b2 hcE hcE hcc hb2lt h
      · -- Opposite-parity deg-5 multiset witness!
        have hex_m : ∃ m0 m1 : ℕ, m0 + m1 ≤ 5 ∧
            (m0 * a + m1 * b + (5 - m0 - m1) * c) % 15 = (a + b + c) % 15 ∧
            (m0 * b0 + m1 * b1 + (5 - m0 - m1) * b2) % 2 ≠ (b0 + b1 + b2) % 2 := by
          have hgo1 : ∀ m0 k1, hasOppDeg5_go1 a b c b0 b1 b2 ((a + b + c) % 15) ((b0 + b1 + b2) % 2) m0 k1 = true →
              ∃ m1 < k1,
                (m0 * a + m1 * b + (5 - m0 - m1) * c) % 15 = (a + b + c) % 15 ∧
                (m0 * b0 + m1 * b1 + (5 - m0 - m1) * b2) % 2 ≠ (b0 + b1 + b2) % 2 := by
            intro m0 k1
            induction k1 with
            | zero => simp [hasOppDeg5_go1]
            | succ k1 ih =>
              intro hg
              simp only [hasOppDeg5_go1] at hg
              split at hg
              · rename_i hcond
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                refine ⟨k1, Nat.lt_succ_self _, Nat.eq_of_beq_eq_true hcond.1, fun he => ?_⟩
                rw [he] at hcond; simp at hcond
              · obtain ⟨m1, hm1, h1, h2⟩ := ih hg
                exact ⟨m1, Nat.lt_succ_of_lt hm1, h1, h2⟩
          have hgo0 : ∀ k0, hasOppDeg5_go0 a b c b0 b1 b2 ((a + b + c) % 15) ((b0 + b1 + b2) % 2) k0 = true →
              ∃ m0 < k0, ∃ m1 < 6 - m0,
                (m0 * a + m1 * b + (5 - m0 - m1) * c) % 15 = (a + b + c) % 15 ∧
                (m0 * b0 + m1 * b1 + (5 - m0 - m1) * b2) % 2 ≠ (b0 + b1 + b2) % 2 := by
            intro k0
            induction k0 with
            | zero => simp [hasOppDeg5_go0]
            | succ k0 ih =>
              intro hg
              simp only [hasOppDeg5_go0] at hg
              split at hg
              · rename_i h1
                obtain ⟨m1, hm1, ha1, ha2⟩ := hgo1 k0 (6 - k0) h1
                exact ⟨k0, Nat.lt_succ_self _, m1, hm1, ha1, ha2⟩
              · obtain ⟨m0, hm0, m1, hm1, ha1, ha2⟩ := ih hg
                exact ⟨m0, Nat.lt_succ_of_lt hm0, m1, hm1, ha1, ha2⟩
          obtain ⟨m0, hm0, m1, hm1, ha1, ha2⟩ := hgo0 6 hopp
          exact ⟨m0, m1, by omega, ha1, ha2⟩
        obtain ⟨m0, m1, hm01, hsum15, hpar2⟩ := hex_m
        let m : ZMod 15 → ℕ := fun u =>
          if u = (a : ZMod 15) then m0 else if u = (b : ZMod 15) then m1 else 5 - m0 - m1
        have hmc : ∑ u ∈ B.erase 0, m u = 5 := by
          rw [hsumEN]; simp only [m, ite_true, habZ.symm, hacZ.symm, hbcZ.symm, ite_false]; omega
        have hms : ∑ u ∈ B.erase 0, (m u : ZMod 15) * u = ∑ u ∈ B.erase 0, u := by
          rw [hsumE, hsumE]
          simp only [m, ite_true, habZ.symm, hacZ.symm, hbcZ.symm, ite_false]
          have := (ZMod.natCast_eq_natCast_iff' (m0 * a + m1 * b + (5 - m0 - m1) * c) (a + b + c) 15).2 hsum15
          push_cast at this; exact this
        have hmp := hdeg5 m hmc hms
        rw [hsumE2, hsumE2] at hmp
        simp only [m, ite_true, habZ.symm, hacZ.symm, hbcZ.symm, ite_false, hca, hcb, hcc] at hmp
        have hcast2 : ((m0 * b0 + m1 * b1 + (5 - m0 - m1) * b2 : ℕ) : ZMod 2) = ((b0 + b1 + b2 : ℕ) : ZMod 2) := by
          push_cast; exact hmp
        exact hpar2 ((ZMod.natCast_eq_natCast_iff' _ _ 2).1 hcast2)
    rcases h2b (col a) with ha0 | ha1' <;> rcases h2b (col b) with hb0 | hb1 <;>
      rcases h2b (col c) with hc0 | hc1
    · obtain ⟨w, hw, hw1⟩ := hcol1; rw [hEeq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rw [ha0] at hw1; exact absurd hw1 (by decide)
      · rw [hb0] at hw1; exact absurd hw1 (by decide)
      · rw [hc0] at hw1; exact absurd hw1 (by decide)
    · exact href 0 0 1 ha0 hb0 hc1 (by omega) (by omega) (by omega) hh1
    · exact href 0 1 0 ha0 hb1 hc0 (by omega) (by omega) (by omega) hh2
    · exact href 0 1 1 ha0 hb1 hc1 (by omega) (by omega) (by omega) hh3
    · exact href 1 0 0 ha1' hb0 hc0 (by omega) (by omega) (by omega) hh4
    · exact href 1 0 1 ha1' hb0 hc1 (by omega) (by omega) (by omega) hh5
    · exact href 1 1 0 ha1' hb1 hc0 (by omega) (by omega) (by omega) hh6
    · obtain ⟨w, hw, hw0⟩ := hcol0; rw [hEeq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rw [ha1'] at hw0; exact absurd hw0 (by decide)
      · rw [hb1] at hw0; exact absurd hw0 (by decide)
      · rw [hc1] at hw0; exact absurd hw0 (by decide)

/-- **Finite certificate 4 (`m = 5, N = 31`):** every valid 5-set mod 31 containing `0` has `#(K B 3) = 15`. -/
theorem small_core_31_K3 {B : Finset (ZMod 31)} (hcard : #B = 5) (h0 : (0 : ZMod 31) ∈ B)
    (hB : IsValidMod B) : #(K B 3) = 15 := by
  classical
  have h2inj : Set.InjOn (fun x : ZMod 31 => 2 * x) (B : Set (ZMod 31)) := by
    intro x _ y _ hxy
    exact ((ZMod.isUnit_iff_coprime 2 31).2 (by decide)).mul_left_cancel hxy
  have hge15 : 15 ≤ #(K B 3) := by
    have h1 := card_K3 hB h2inj
    have h2 : #(S B 2) = 15 := by
      rw [card_S_eq hB 2, card_K2 h2inj, hcard]; decide
    omega
  have hle16 : #(K B 3) ≤ 16 := by
    have hd := card_S_add_card_K_le hB (j := 2) (by omega)
    have h2 : #(S B 2) = 15 := by rw [card_S_eq hB 2, card_K2 h2inj, hcard]; decide
    rw [hcard] at hd; norm_num at hd; omega
  -- Scale by `u⁻¹` for some `u ∈ B.erase 0` so `{0, 1} ⊆ B'`!
  have hne : (B.erase 0).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem h0, hcard]; omega)
  obtain ⟨u, huE⟩ := hne
  have hu0 : u ≠ 0 := Finset.ne_of_mem_erase huE
  have huB : u ∈ B := Finset.mem_of_mem_erase huE
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have hmul_inj : Function.Injective fun x : ZMod 31 => u⁻¹ * x := mul_right_injective₀ (inv_ne_zero hu0)
  let B' := B.image fun x => u⁻¹ * x
  have hB'card : #B' = 5 := by rw [Finset.card_image_of_injective _ hmul_inj, hcard]
  have hB'0 : (0 : ZMod 31) ∈ B' := Finset.mem_image.2 ⟨0, h0, by simp⟩
  have hB'1 : (1 : ZMod 31) ∈ B' := Finset.mem_image.2 ⟨u, huB, inv_mul_cancel₀ hu0⟩
  have hB'v : IsValidMod B' := by simpa only [add_zero] using isValidMod_affine u⁻¹ 0 hmul_inj hB
  have hK3_eq : #(K B' 3) = #(K B 3) := by
    have hK3_img : K B' 3 = (K B 3).image fun z => u⁻¹ * z := by
      ext z
      simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
        Finset.mem_biUnion, Finset.mem_image]
      have hS1 : S B 1 = B := by ext t; simp [S]
      have hS1' : S B' 1 = B' := by ext t; simp [S]
      rw [hS1, hS1']
      constructor
      · rintro ⟨_, ⟨x', hx', rfl⟩, y', hy', rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
        exact ⟨2 * x + y, ⟨2 * x, ⟨x, hx, rfl⟩, y, hy, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
        exact ⟨2 * (u⁻¹ * x), ⟨u⁻¹ * x, Finset.mem_image_of_mem _ hx, rfl⟩,
          u⁻¹ * y, Finset.mem_image_of_mem _ hy, by ring⟩
    rw [hK3_img, Finset.card_image_of_injective _ hmul_inj]
  have h10 : (1 : ZMod 31) ≠ 0 := by norm_num
  have hEcard : #((B'.erase 0).erase 1) = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h10, hB'1⟩), Finset.card_erase_of_mem hB'0, hB'card]
  obtain ⟨x, y, z, hxy, hxz, hyz, hEeq⟩ := Finset.card_eq_three.1 hEcard
  obtain ⟨a, b, c, hab, hbc, hc31, hsort⟩ := sort3_zmod hxy hxz hyz
  rw [hsort] at hEeq
  have ha2 : 2 ≤ a := by
    have h0' : a ≠ 0 := fun h => by
      have : (0 : ZMod 31) ∈ (B'.erase 0).erase 1 := by rw [hEeq, h]; simp
      exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase this)).1 rfl
    have h1' : a ≠ 1 := fun h => by
      have : (1 : ZMod 31) ∈ (B'.erase 0).erase 1 := by rw [hEeq, h]; simp
      exact (Finset.mem_erase.1 this).1 rfl
    omega
  have hB'eq : B' = (([0, 1, a, b, c] : List ℕ).map fun t : ℕ => (t : ZMod 31)).toFinset := by
    have h1 : insert (1 : ZMod 31) ((B'.erase 0).erase 1) = B'.erase 0 :=
      Finset.insert_erase (Finset.mem_erase.2 ⟨h10, hB'1⟩)
    have h2 : insert (0 : ZMod 31) (B'.erase 0) = B' := Finset.insert_erase hB'0
    rw [← h2, ← h1, hEeq]
    ext t; simp
  have hmemB' : ∀ t ∈ ([0, 1, a, b, c] : List ℕ), (t : ZMod 31) ∈ B' := by
    intro t ht; rw [hB'eq, List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩
  have hq2_a : q2k2Ok 31 [0, 1, a] = true :=
    q2k2Ok_of_valid hB'v [0, 1, a] (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl <;> omega)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun v hv => hmemB' v (by simp at hv ⊢; tauto))
  have hq2_ab : q2k2Ok 31 [0, 1, a, b] = true :=
    q2k2Ok_of_valid hB'v [0, 1, a, b] (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      (fun v hv => hmemB' v (by simp at hv ⊢; tauto))
  have hq2_abc : q2k2Ok 31 [0, 1, a, b, c] = true :=
    q2k2Ok_of_valid hB'v [0, 1, a, b, c] (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩)
      hmemB'
  have hchkA := allFrom_spec check31K3_ok a ha2 (by omega)
  simp only [check31ForA, hq2_a, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchkA
  have hchkB := allFrom_spec hchkA b (by omega) (by omega)
  simp only [hq2_ab, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchkB
  have hchkC := allFrom_spec hchkB c (by omega) (by omega)
  simp only [hq2_abc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hchkC
  have hne16 : #(K B' 3) ≠ 16 := by
    rw [← k3Card_eq_card_K3 [0, 1, a, b, c] hB'eq]
    intro heq; rw [heq] at hchkC; simp at hchkC
  omega

/-- **Tight odd core `#(K B 3) = #(S B 2)` for ALL `m ≥ 5`** under `MLG_upto m`! -/
theorem tight_odd_K3_eq_S2_upto {m : ℕ} (hMLG : MLG_upto m) (hm : 5 ≤ m)
    {B : Finset (ZMod (2 ^ m - 1))} (hcard : #B = m)
    (h0 : (0 : ZMod (2 ^ m - 1)) ∈ B) (hB : IsValidMod B) :
    #(K B 3) = #(S B 2) := by
  classical
  by_cases hm5 : m = 5
  · subst hm5
    have h2inj : Set.InjOn (fun x : ZMod 31 => 2 * x) (B : Set (ZMod 31)) :=
      fun _ _ _ _ h => ((ZMod.isUnit_iff_coprime 2 31).2 (by decide)).mul_left_cancel h
    have hS2 : #(S B 2) = 15 := by rw [card_S_eq hB 2, card_K2 h2inj, hcard]; decide
    rw [hS2]; exact small_core_31_K3 hcard h0 hB
  · have hm6 : 6 ≤ m := by omega
    have hpos : 0 < 2 ^ m - 1 := by have : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm6; omega
    have : NeZero (2 ^ m - 1) := ⟨by omega⟩
    have hodd : (2 ^ m - 1) % 2 = 1 := by have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega); omega
    have h2inj : Set.InjOn (fun x : ZMod (2 ^ m - 1) => 2 * x) (B : Set (ZMod (2 ^ m - 1))) := by
      intro x _ y _ hxy
      exact ((ZMod.isUnit_iff_coprime 2 (2 ^ m - 1)).2 (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)).mul_left_cancel hxy
    have hge := card_K3 hB h2inj
    let d := #(K B 3) - #(S B 2)
    have hd : 3 < #B → #(S B 2) + d ≤ #(K B 3) := fun _ => by omega
    have hlayer := card_S_ge_of_MLG_upto (by rw [hcard]) h0 hB h2inj (MLG_upto_mono (by omega) hMLG) d hd
    let j := m / 2
    have hL1 := hlayer j (by omega) (by omega)
    have hL2 := hlayer (m - j) (by omega) (by omega)
    rw [hcard] at hL1 hL2
    simp only [show 3 ≤ j by omega, show 3 ≤ m - j by omega, ite_true] at hL1 hL2
    have hdual : #(S B j) + #(S B (m - j)) ≤ (2 ^ m - 1) + Nat.choose m j := by
      have h1 := card_S_add_card_K_le hB (j := j) (by omega)
      have h2 := card_S_eq hB (#B - j)
      rw [hcard] at h1 h2
      rw [Nat.choose_symm (by omega : j ≤ m)] at h2
      omega
    have hsym := Fsum_add_symm m j (by omega)
    have hpow2 : 2 ≤ 2 ^ m := by have : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm6; omega
    -- `(2^m - 2) + 2*d ≤ 2^m - 1`, hence `d = 0`!
    omega

/-- **Component-Level Odd-Half Antipodal Branch (`R1.H2.R1.H3`):**
Only requires `hodd` and `hK3` (`#(K B 3) = #(S B 2)` on tight odd cores `5 ≤ m ≤ nmax`)! -/
theorem odd_half_anti_of_K3_eq {nmax : ℕ}
    (hodd_all : ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1)
    (hK3_all : ∀ m : ℕ, 5 ≤ m → m ≤ nmax → ∀ B : Finset (ZMod (2 ^ m - 1)),
      #B = m → (0 : ZMod (2 ^ m - 1)) ∈ B → IsValidMod B → #(K B 3) = #(S B 2)) :
    ∀ M : ℕ, M % 2 = 1 → ∀ (C : Finset (ZMod M)) (b : ZMod M → ZMod 2),
      #C + 1 ≤ nmax → 2 ≤ #C → (0 : ZMod M) ∉ C → IsValidMod (insert 0 C) →
      (∃ x ∈ C, b x = 0) → (∃ x ∈ C, b x = 1) →
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, 2 * x + y = z → b y = b z) →
      (∀ m : ZMod M → ℕ, (∑ x ∈ C, m x) = #C + 2 →
        (∑ x ∈ C, (m x : ZMod M) * x) = ∑ x ∈ C, x →
        (∑ x ∈ C, (m x : ZMod 2) * b x) = ∑ x ∈ C, b x) →
      2 ^ (#C + 1) ≤ M := by
  classical
  intro M hodd C b hnmax hC2 h0C hB hb0 hb1 hedge hdeg
  by_contra hlt
  push Not at hlt
  have hlow := hodd_all (#C + 1) M hnmax hodd (insert 0 C) (Finset.card_insert_of_notMem h0C) hB
  obtain ⟨m, hm_eq⟩ : ∃ m, m = #C + 1 := ⟨#C + 1, rfl⟩
  have hMeq : M = 2 ^ m - 1 := by rw [hm_eq]; omega
  have hmnmax : m ≤ nmax := by omega
  have hm3 : 3 ≤ m := by omega
  have haux : ∀ (M' : ℕ), M' = 2 ^ m - 1 → M' % 2 = 1 →
      ∀ (C' : Finset (ZMod M')) (b' : ZMod M' → ZMod 2),
        #C' + 1 = m → (0 : ZMod M') ∉ C' → IsValidMod (insert 0 C') →
        (∃ x ∈ C', b' x = 0) → (∃ x ∈ C', b' x = 1) →
        (∀ x ∈ C', ∀ y ∈ C', ∀ z ∈ C', 2 * x + y = z → b' y = b' z) →
        (∀ f : ZMod M' → ℕ, (∑ x ∈ C', f x) = #C' + 2 →
          (∑ x ∈ C', (f x : ZMod M') * x) = ∑ x ∈ C', x →
          (∑ x ∈ C', (f x : ZMod 2) * b' x) = ∑ x ∈ C', b' x) → False := by
    rintro M' rfl hodd' C' b' hCm h0C' hB' hb0' hb1' hedge' hdeg'
    let B' := insert (0 : ZMod (2 ^ m - 1)) C'
    have h0B' : (0 : ZMod (2 ^ m - 1)) ∈ B' := Finset.mem_insert_self 0 C'
    have hBm : #B' = m := by rw [Finset.card_insert_of_notMem h0C', hCm]
    rcases (show m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with rfl | rfl | hm5
    · have hK3_eq : #(K B' 3) = #(S B' 2) := by
        have h2inj : Set.InjOn (fun x : ZMod 7 => 2 * x) (B' : Set (ZMod 7)) :=
          fun _ _ _ _ h => ((ZMod.isUnit_iff_coprime 2 7).2 (by decide)).mul_left_cancel h
        have hS2 : #(S B' 2) = 6 := by rw [card_S_eq hB' 2, card_K2 h2inj, hBm]; decide
        rw [hS2]; exact (small_core_7 hBm h0B' hB').1
      obtain ⟨r, hr⟩ := tight_odd_tree_const hodd' h0C' hB' hK3_eq b' hedge'
      obtain ⟨x0, hx0, h0v⟩ := hb0'; obtain ⟨x1, hx1, h1v⟩ := hb1'
      have := (hr x0 hx0).trans (hr x1 hx1).symm; rw [h0v, h1v] at this
      exact (by decide : (0 : ZMod 2) ≠ 1) this
    · have hBe : B'.erase 0 = C' := Finset.erase_insert h0C'
      have hC3 : #C' = 3 := by omega
      exact (small_core_15 hBm h0B' hB').2 b' (hBe ▸ hb0') (hBe ▸ hb1') (hBe ▸ hedge')
        (by simpa [hBe, hC3] using hdeg')
    · have hK3_eq := hK3_all m hm5 hmnmax B' hBm h0B' hB'
      obtain ⟨r, hr⟩ := tight_odd_tree_const hodd' h0C' hB' hK3_eq b' hedge'
      obtain ⟨x0, hx0, h0v⟩ := hb0'; obtain ⟨x1, hx1, h1v⟩ := hb1'
      have := (hr x0 hx0).trans (hr x1 hx1).symm; rw [h0v, h1v] at this
      exact (by decide : (0 : ZMod 2) ≠ 1) this
  exact haux M hMeq hodd C b hm_eq.symm h0C hB hb0 hb1 hedge hdeg

/-- **Milestone 2A (`R1.H2.R1.H3` — Odd-Half Antipodal Branch for ALL `#C ≥ 2`):**
Closes `M = 7 (#C = 2)`, `M = 15 (#C = 3)`, and ALL `#C ≥ 4` from `MLG_upto (#C + 1)`! -/
theorem odd_half_anti_of_MLG_upto {nmax : ℕ} (hMLG : MLG_upto nmax) :
    ∀ M : ℕ, M % 2 = 1 → ∀ (C : Finset (ZMod M)) (b : ZMod M → ZMod 2),
      #C + 1 ≤ nmax → 2 ≤ #C → (0 : ZMod M) ∉ C → IsValidMod (insert 0 C) →
      (∃ x ∈ C, b x = 0) → (∃ x ∈ C, b x = 1) →
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, 2 * x + y = z → b y = b z) →
      (∀ m : ZMod M → ℕ, (∑ x ∈ C, m x) = #C + 2 →
        (∑ x ∈ C, (m x : ZMod M) * x) = ∑ x ∈ C, x →
        (∑ x ∈ C, (m x : ZMod 2) * b x) = ∑ x ∈ C, b x) →
      2 ^ (#C + 1) ≤ M :=
  odd_half_anti_of_K3_eq (odd_of_MLG_upto hMLG)
    (fun _m hm5 hmn _B hBm h0B hB => tight_odd_K3_eq_S2_upto (MLG_upto_mono hmn hMLG) hm5 hBm h0B hB)

/-- **Unified `≥ 2` double-parity `2*x + y` residues for ALL `m ≥ 3`:**
On any tight odd core `B ⊂ ZMod (2^m - 1)` (`#B = m ≥ 3`, `0 ∈ B`, `IsValidMod B`) and any nonconstant
`ε : ZMod (2^m - 1) → ZMod 2`, there exist `u₁ ≠ u₂` each realized as `2*x + y` with both `ε(y) = 0` and `ε(y) = 1`! -/
theorem exists_two_dp2xy_of_MLG_upto {m : ℕ} (hMLG : MLG_upto m) (hm : 3 ≤ m)
    {B : Finset (ZMod (2 ^ m - 1))} (hcard : #B = m)
    (h0 : (0 : ZMod (2 ^ m - 1)) ∈ B) (hB : IsValidMod B)
    (ε : ZMod (2 ^ m - 1) → ZMod 2) (hε0 : ∃ x ∈ B, ε x = 0) (hε1 : ∃ y ∈ B, ε y = 1) :
    ∃ u₁ u₂ : ZMod (2 ^ m - 1), u₁ ≠ u₂ ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₁) ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₁) ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u₂) ∧
      (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u₂) := by
  classical
  rcases (show m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with rfl | rfl | hm5
  · exact (small_core_7 hcard h0 hB).2 ε hε0 hε1
  · exact (small_core_15 hcard h0 hB).1 ε hε0 hε1
  · -- General case `m ≥ 5`: `≥ m - 1 ≥ 4` good anchors, each produces a double-parity residue `u(a) ∈ 2*a + B`,
    -- and `deg(u) ≤ 2` (`tight_K3_structure`) forces `≥ 2` distinct residues!
    have hpos : 0 < 2 ^ m - 1 := by have : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm5; omega
    have : NeZero (2 ^ m - 1) := ⟨by omega⟩
    have hodd : (2 ^ m - 1) % 2 = 1 := by have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega); omega
    have h2inj : Set.InjOn (fun x : ZMod (2 ^ m - 1) => 2 * x) (B : Set (ZMod (2 ^ m - 1))) :=
      fun _ _ _ _ h => ((ZMod.isUnit_iff_coprime 2 _).2 (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)).mul_left_cancel h
    have hK3_eq := tight_odd_K3_eq_S2_upto hMLG hm5 hcard h0 hB
    obtain ⟨hdeg2, _⟩ := tight_K3_structure hB h2inj hK3_eq
    -- Define the good anchors `G := {a ∈ B : (∃ x ∈ B.erase a, ε x = 0) ∧ (∃ y ∈ B.erase a, ε y = 1)}`.
    let G := B.filter fun a => (∃ x ∈ B.erase a, ε x = 0) ∧ (∃ y ∈ B.erase a, ε y = 1)
    -- At most 1 anchor can make `ε` constant on `B.erase a` (only if one color has size 1)!
    -- Wait: if both colors have size 1, `#B = 2 < 5`, impossible!
    have hG_ge3 : 3 ≤ #G := by
      let B0 := B.filter fun x => ε x = 0
      let B1 := B.filter fun x => ε x = 1
      have hB01 : #B0 + #B1 = m := by
        have h := Finset.card_filter_add_card_filter_not (s := B) (fun x => ε x = 0)
        have hcongr : (B.filter fun x => ¬ ε x = 0) = B1 :=
          Finset.filter_congr fun x _ => (by decide : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1) (ε x)
        rw [hcongr, hcard] at h; exact h
      have hB0p : 1 ≤ #B0 := Finset.card_pos.2 (let ⟨x, hx, h0'⟩ := hε0; ⟨x, Finset.mem_filter.2 ⟨hx, h0'⟩⟩)
      have hB1p : 1 ≤ #B1 := Finset.card_pos.2 (let ⟨y, hy, h1'⟩ := hε1; ⟨y, Finset.mem_filter.2 ⟨hy, h1'⟩⟩)
      -- At most 1 element of B fails to be in G (only the unique element of a singleton color class)!
      have hbad_le1 : #(B \ G) ≤ 1 := by
        by_contra hgt1
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < #(B \ G))
        have ha₁B : a₁ ∈ B := (Finset.mem_sdiff.1 ha₁).1
        have ha₂B : a₂ ∈ B := (Finset.mem_sdiff.1 ha₂).1
        have ha₁nG : a₁ ∉ G := (Finset.mem_sdiff.1 ha₁).2
        have ha₂nG : a₂ ∉ G := (Finset.mem_sdiff.1 ha₂).2
        have hnot_good : ∀ a ∈ B, a ∉ G →
            (∀ x ∈ B, x ≠ a → ε x = 1) ∨ (∀ x ∈ B, x ≠ a → ε x = 0) := by
          intro a ha hnG
          simp only [G, Finset.mem_filter, not_and, not_exists] at hnG
          have h := hnG ha
          by_cases h0ex : ∃ x ∈ B.erase a, ε x = 0
          · right
            have h1no := h h0ex
            intro x hx hxa
            have hne1 : ε x ≠ 1 := h1no x (Finset.mem_erase.2 ⟨hxa, hx⟩)
            exact (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) (ε x) hne1
          · left
            push Not at h0ex
            intro x hx hxa
            have hne0 : ε x ≠ 0 := h0ex x (Finset.mem_erase.2 ⟨hxa, hx⟩)
            exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) (ε x) hne0
        -- Since `m ≥ 5`, pick `w ∈ B` with `w ≠ a₁, w ≠ a₂` (actually pick `w₁ ≠ w₂` outside `{a₁, a₂}`):
        -- Any `a ∉ G` forces `m - 1 ≥ 4` elements to share one color, so the OTHER color has size `≤ 1` and its
        -- unique element MUST be `a`! Thus `a₁ = a₂`, contradiction!
        have hex3 : ∃ w ∈ B, w ≠ a₁ ∧ w ≠ a₂ := by
          have hsub : ((B.erase a₁).erase a₂).Nonempty := Finset.card_pos.1 (by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, ha₂B⟩),
                Finset.card_erase_of_mem ha₁B, hcard]; omega)
          obtain ⟨w, hw⟩ := hsub
          exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
        obtain ⟨w, hwB, hwa1, hwa2⟩ := hex3
        rcases hnot_good a₁ ha₁B ha₁nG with h1all | h0all <;>
          rcases hnot_good a₂ ha₂B ha₂nG with h1all' | h0all'
        · -- Both force `ε = 1` on `B \ {a_i}`, so `ε = 1` on ALL of `B`, contradicting `hε0`!
          obtain ⟨x0, hx0, h0v⟩ := hε0
          by_cases hx1 : x0 = a₁
          · subst hx1; have := h1all' x0 hx0 hne; rw [h0v] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
          · have := h1all x0 hx0 hx1; rw [h0v] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
        · have hw1 := h1all w hwB hwa1
          have hw0 := h0all' w hwB hwa2
          rw [hw0] at hw1; exact (by decide : (0 : ZMod 2) ≠ 1) hw1
        · have hw0 := h0all w hwB hwa1
          have hw1 := h1all' w hwB hwa2
          rw [hw0] at hw1; exact (by decide : (0 : ZMod 2) ≠ 1) hw1
        · obtain ⟨x1, hx1, h1v⟩ := hε1
          by_cases hx1' : x1 = a₁
          · subst hx1'; have := h0all' x1 hx1 hne; rw [h1v] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this
          · have := h0all x1 hx1 hx1'; rw [h1v] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this
      have hsub : G ⊆ B := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    -- For EVERY good anchor `a ∈ G`, translating `B` by `-a` and applying `tight_odd_tree_const`
    -- contrapositively yields a residue `u ∈ 2*a + B` with BOTH `ε`-parities as `2*x + y`!
    have hgood_u : ∀ a ∈ G, ∃ u : ZMod (2 ^ m - 1),
        u ∈ B.image (fun y => 2 * a + y) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u) ∧
        (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u) := by
      intro a haG
      obtain ⟨haB, ⟨x0, hx0, hεx0⟩, ⟨x1, hx1, hεx1⟩⟩ := Finset.mem_filter.1 haG
      let Ba := B.image fun x => x + (-a)
      let Ca := (B.erase a).image fun x => x + (-a)
      have h0Ca : (0 : ZMod (2 ^ m - 1)) ∉ Ca := by
        intro h0'; obtain ⟨x, hx, he⟩ := Finset.mem_image.1 h0'
        exact (Finset.mem_erase.1 hx).1 (by linear_combination he)
      have hBa_eq : insert 0 Ca = Ba := by
        ext z; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Ba, Ca]
        constructor
        · rintro (rfl | ⟨x, ⟨_, hxB⟩, rfl⟩)
          · exact ⟨a, haB, add_neg_cancel a⟩
          · exact ⟨x, hxB, rfl⟩
        · rintro ⟨x, hxB, rfl⟩
          by_cases hxa : x = a
          · left; subst hxa; exact add_neg_cancel x
          · right; exact ⟨x, ⟨hxa, hxB⟩, rfl⟩
      have hBa_v : IsValidMod (insert 0 Ca) := by rw [hBa_eq]; exact isValidMod_translate (-a) hB
      -- Translating by `-a` shifts `S B 2` by `-2*a` and `K B 3` by `-3*a`, preserving cardinality!
      have hBa_K3 : #(K (insert 0 Ca) 3) = #(S (insert 0 Ca) 2) := by
        rw [hBa_eq]
        have hKshift : K Ba 3 = (K B 3).image fun z => z + (-3 * a) := by
          ext z
          simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
            Finset.mem_biUnion, Finset.mem_image]
          have hS1 : S B 1 = B := by ext t; simp [S]
          have hS1' : S Ba 1 = Ba := by ext t; simp [S]
          rw [hS1, hS1']
          constructor
          · rintro ⟨_, ⟨x', hx', rfl⟩, y', hy', rfl⟩
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
            exact ⟨2 * x + y, ⟨2 * x, ⟨x, hx, rfl⟩, y, hy, rfl⟩, by ring⟩
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
            exact ⟨2 * (x + -a), ⟨x + -a, Finset.mem_image_of_mem _ hx, rfl⟩,
              y + -a, Finset.mem_image_of_mem _ hy, by ring⟩
        have hSshift : S Ba 2 = (S B 2).image fun z => z + (-2 * a) := by
          ext z
          simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨_, ⟨_, rfl, x', hx', rfl⟩, y', hy', rfl⟩
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
            exact ⟨0 + x + y, ⟨0 + x, ⟨0, rfl, x, hx, rfl⟩, y, hy, rfl⟩, by ring⟩
          · rintro ⟨_, ⟨_, ⟨_, rfl, x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
            exact ⟨0 + (x + -a), ⟨0, rfl, x + -a, Finset.mem_image_of_mem _ hx, rfl⟩,
              y + -a, Finset.mem_image_of_mem _ hy, by ring⟩
        rw [hKshift, hSshift, Finset.card_image_of_injective _ (add_left_injective _),
          Finset.card_image_of_injective _ (add_left_injective _), hK3_eq]
      let εa : ZMod (2 ^ m - 1) → ZMod 2 := fun w => ε (w + a)
      -- By contrapositive of `tight_odd_tree_const`, `∃ x', y', z' ∈ Ca` with `2*x' + y' = z'` and `εa y' ≠ εa z'`!
      have hex_edge : ∃ x' ∈ Ca, ∃ y' ∈ Ca, ∃ z' ∈ Ca, 2 * x' + y' = z' ∧ εa y' ≠ εa z' := by
        by_contra hno
        push Not at hno
        obtain ⟨r, hr⟩ := tight_odd_tree_const hodd h0Ca hBa_v hBa_K3 εa hno
        have h0' : εa (x0 + -a) = 0 := by simp [εa, hεx0]
        have h1' : εa (x1 + -a) = 1 := by simp [εa, hεx1]
        have hx0Ca : x0 + -a ∈ Ca := Finset.mem_image_of_mem _ hx0
        have hx1Ca : x1 + -a ∈ Ca := Finset.mem_image_of_mem _ hx1
        have := (hr (x0 + -a) hx0Ca).trans (hr (x1 + -a) hx1Ca).symm
        rw [h0', h1'] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
      obtain ⟨x', hx', y', hy', z', hz', heq', hne'⟩ := hex_edge
      obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.1 hy'
      obtain ⟨z, hzE, rfl⟩ := Finset.mem_image.1 hz'
      have hxB := Finset.mem_of_mem_erase hxE
      have hyB := Finset.mem_of_mem_erase hyE
      have hzB := Finset.mem_of_mem_erase hzE
      have h2xy_eq : 2 * x + y = 2 * a + z := by linear_combination heq'
      have hε_ne : ε y ≠ ε z := by simpa [εa] using hne'
      refine ⟨2 * a + z, Finset.mem_image_of_mem _ hzB, ?_, ?_⟩
      · rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (ε y) with hy0 | hy1
        · exact ⟨x, hxB, y, hyB, hy0, h2xy_eq⟩
        · have hz0 : ε z = 0 := (by decide : ∀ p q : ZMod 2, p = 1 → p ≠ q → q = 0) _ _ hy1 hε_ne
          exact ⟨a, haB, z, hzB, hz0, rfl⟩
      · rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (ε y) with hy0 | hy1
        · have hz1 : ε z = 1 := (by decide : ∀ p q : ZMod 2, p = 0 → p ≠ q → q = 1) _ _ hy0 hε_ne
          exact ⟨a, haB, z, hzB, hz1, rfl⟩
        · exact ⟨x, hxB, y, hyB, hy1, h2xy_eq⟩
    -- Pick 3 distinct good anchors `a₁, a₂, a₃ ∈ G`!
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.1 (by omega : 0 < #G)
    obtain ⟨a₂, ha₂⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha₁]; omega : 0 < #(G.erase a₁))
    obtain ⟨a₃, ha₃⟩ := Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem ha₁]; omega : 0 < #((G.erase a₁).erase a₂))
    have ha₂G : a₂ ∈ G := Finset.mem_of_mem_erase ha₂
    have ha₃G : a₃ ∈ G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃)
    have h12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂).symm
    have h13 : a₁ ≠ a₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₃)).symm
    have h23 : a₂ ≠ a₃ := (Finset.ne_of_mem_erase ha₃).symm
    obtain ⟨u₁, hu₁f, hu₁0, hu₁1⟩ := hgood_u a₁ ha₁
    obtain ⟨u₂, hu₂f, hu₂0, hu₂1⟩ := hgood_u a₂ ha₂G
    obtain ⟨u₃, hu₃f, hu₃0, hu₃1⟩ := hgood_u a₃ ha₃G
    by_cases h12u : u₁ ≠ u₂
    · exact ⟨u₁, u₂, h12u, hu₁0, hu₁1, hu₂0, hu₂1⟩
    · push Not at h12u
      by_cases h13u : u₁ ≠ u₃
      · exact ⟨u₁, u₃, h13u, hu₁0, hu₁1, hu₃0, hu₃1⟩
      · push Not at h13u
        -- All three equal `u₁`, so `u₁ ∈ (2*a₁ + B) ∩ (2*a₂ + B) ∩ (2*a₃ + B)`, contradicting `deg(u₁) ≤ 2`!
        exfalso
        subst h12u h13u
        have hu₁K : u₁ ∈ K B 3 := by
          obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.1 hu₁f
          simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by rfl,
            Finset.mem_biUnion, Finset.mem_image]
          have hS1 : S B 1 = B := by ext t; simp [S]
          rw [hS1]
          exact ⟨2 * a₁, ⟨a₁, (Finset.mem_filter.1 ha₁).1, rfl⟩, y, hyB, rfl⟩
        have hsub3 : ({a₁, a₂, a₃} : Finset (ZMod (2 ^ m - 1))) ⊆
            B.filter fun a => u₁ ∈ B.image fun y => 2 * a + y := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha₁).1, hu₁f⟩
          · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha₂G).1, hu₂f⟩
          · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha₃G).1, hu₃f⟩
        have hcard3 : #({a₁, a₂, a₃} : Finset (ZMod (2 ^ m - 1))) = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have := hdeg2 u₁ hu₁K
        have := Finset.card_le_card hsub3
        omega

/-- **Unified Degree-`(m+2)` Parity Coverage (`m ≥ 3`) from `MLG_upto m`:**
For ANY tight odd core `B ⊂ ZMod (2^m - 1)` (`#B = m ≥ 3`, `0 ∈ B`, `IsValidMod B`) and ANY nonconstant
`ε : ZMod (2^m - 1) → ZMod 2`, EVERY `(h, r) ∈ ZMod (2^m - 1) × ZMod 2` is achieved by a multiset
of size `m + 2` (and hence ANY size `L ≥ m + 2`, since `0 ∈ B`!) on `B`! -/
theorem tight_odd_parity_cover_of_MLG_upto {m : ℕ} (hMLG : MLG_upto m) (hm : 3 ≤ m)
    {B : Finset (ZMod (2 ^ m - 1))} (hcard : #B = m)
    (h0 : (0 : ZMod (2 ^ m - 1)) ∈ B) (hB : IsValidMod B)
    (ε : ZMod (2 ^ m - 1) → ZMod 2) (hε0 : ∃ x ∈ B, ε x = 0) (hε1 : ∃ y ∈ B, ε y = 1) :
    ∀ (h : ZMod (2 ^ m - 1)) (r : ZMod 2),
      ∃ μ : ZMod (2 ^ m - 1) → ℕ,
        (∑ x ∈ B, μ x) = m + 2 ∧
        (∑ x ∈ B, (μ x : ZMod (2 ^ m - 1)) * x) = h ∧
        (∑ x ∈ B, (μ x : ZMod 2) * ε x) = r := by
  classical
  have hpos : 0 < 2 ^ m - 1 := by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  obtain ⟨u₁, u₂, hu12, hu₁0, hu₁1, hu₂0, hu₂1⟩ :=
    exists_two_dp2xy_of_MLG_upto hMLG hm hcard h0 hB ε hε0 hε1
  have htail := tight_odd_tail_of_MLG_upto hMLG (by omega) hcard h0 hB
  intro h r
  -- Since `h - u₁ ≠ h - u₂` and `#(S B (m - 1)) ≥ 2^m - 2 = |ZMod (2^m - 1)| - 1`,
  -- at least one of `h - u₁, h - u₂` lies in `S B (m - 1)`!
  have hpick : (h - u₁ ∈ S B (m - 1)) ∨ (h - u₂ ∈ S B (m - 1)) := by
    by_contra hno
    push Not at hno
    have hdisj : Disjoint (S B (m - 1)) {h - u₁, h - u₂} := by
      rw [Finset.disjoint_right]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hno.1
      · exact hno.2
    have hne : h - u₁ ≠ h - u₂ := fun he => hu12 (sub_right_inj.1 he)
    have hle := (S B (m - 1) ∪ {h - u₁, h - u₂}).card_le_univ
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, ZMod.card] at hle
    omega
  have hcombine : ∀ u : ZMod (2 ^ m - 1), h - u ∈ S B (m - 1) →
      (∃ x ∈ B, ∃ y ∈ B, ε y = 0 ∧ 2 * x + y = u) →
      (∃ x ∈ B, ∃ y ∈ B, ε y = 1 ∧ 2 * x + y = u) →
      ∃ μ : ZMod (2 ^ m - 1) → ℕ,
        (∑ x ∈ B, μ x) = m + 2 ∧
        (∑ x ∈ B, (μ x : ZMod (2 ^ m - 1)) * x) = h ∧
        (∑ x ∈ B, (μ x : ZMod 2) * ε x) = r := by
    intro u hhu h0u h1u
    obtain ⟨ν, hνc, hνs⟩ := (mem_S_iff B (m - 1) (h - u)).1 hhu
    let r₀ : ZMod 2 := ∑ x ∈ B, (ν x : ZMod 2) * ε x
    have hxy : ∃ x ∈ B, ∃ y ∈ B, ε y = r - r₀ ∧ 2 * x + y = u := by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (r - r₀) with he | he
      · rw [he]; exact h0u
      · rw [he]; exact h1u
    obtain ⟨x, hxB, y, hyB, hεy, h2xy⟩ := hxy
    let μ : ZMod (2 ^ m - 1) → ℕ := fun w => ν w + (if w = x then 2 else 0) + (if w = y then 1 else 0)
    refine ⟨μ, ?_, ?_, ?_⟩
    · simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', hxB, hyB, if_true, hνc]; omega
    · simp only [μ, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', hxB, hyB, if_true, hνs]
      linear_combination h2xy
    · simp only [μ, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', hxB, hyB, if_true]
      change r₀ + (2 : ZMod 2) * ε x + ε y = r
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z, zero_mul, add_zero, hεy]; ring
  rcases hpick with h1 | h2
  · exact hcombine u₁ h1 hu₁0 hu₁1
  · exact hcombine u₂ h2 hu₂0 hu₂1

/-- **Explicit Degree-`5` (`m + 3`) Parity Coverage for `m = 2` (`ZMod 3`)** (zero `decide`, 10 lines!):
For ANY `B ⊂ ZMod 3` with `#B = 2, 0 ∈ B` and ANY nonconstant `ε : ZMod 3 → ZMod 2` on `B`,
EVERY `(h, r) ∈ ZMod 3 × ZMod 2` is realized by a 5-element multiset on `B`! -/
theorem tight_odd_parity_cover_m2 {B : Finset (ZMod 3)} (hcard : #B = 2)
    (h0 : (0 : ZMod 3) ∈ B) (ε : ZMod 3 → ZMod 2)
    (hε0 : ∃ x ∈ B, ε x = 0) (hε1 : ∃ y ∈ B, ε y = 1) :
    ∀ (h : ZMod 3) (r : ZMod 2),
      ∃ μ : ZMod 3 → ℕ,
        (∑ x ∈ B, μ x) = 5 ∧
        (∑ x ∈ B, (μ x : ZMod 3) * x) = h ∧
        (∑ x ∈ B, (μ x : ZMod 2) * ε x) = r := by
  classical
  have hEcard : #(B.erase 0) = 1 := by rw [Finset.card_erase_of_mem h0, hcard]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.1 hEcard
  have hb0 : b ≠ 0 := by
    have : b ∈ B.erase 0 := by rw [hb_eq]; simp
    exact Finset.ne_of_mem_erase this
  have hBeq : B = {0, b} := by rw [← Finset.insert_erase h0, hb_eq]
  have hε_ne : ε 0 ≠ ε b := by
    intro heq
    obtain ⟨x, hx, h0v⟩ := hε0; obtain ⟨y, hy, h1v⟩ := hε1
    rw [hBeq] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hconst : ∀ z ∈ ({0, b} : Finset (ZMod 3)), ε z = ε 0 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact rfl; exact heq.symm
    have h01 : (0 : ZMod 2) = 1 := h0v.symm.trans ((hconst x (by simpa using hx)).trans ((hconst y (by simpa using hy)).symm.trans h1v))
    exact absurd h01 (by decide)
  -- Take `k ∈ {0, 1, 2, 3, 4, 5}` copies of `b` and `5 - k` copies of `0`!
  -- Sum in `ZMod 3` is `k * b`, parity in `ZMod 2` is `(5 - k)*ε(0) + k*ε(b) = ε(0) + k`!
  intro h r
  have hex_k : ∃ k : ℕ, k ≤ 5 ∧ (k : ZMod 3) * b = h ∧
      ((5 - k : ℕ) : ZMod 2) * ε 0 + (k : ZMod 2) * ε b = r := by
    -- Explicit finite case split over `b ∈ {1, 2}`, `h ∈ ZMod 3`, `r ∈ ZMod 2`, `ε 0, ε b ∈ ZMod 2`!
    have hfin : ∀ (b' h' : ZMod 3) (e0 e1 r' : ZMod 2), b' ≠ 0 → e0 ≠ e1 →
        ∃ k ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ),
          (k : ZMod 3) * b' = h' ∧ ((5 - k : ℕ) : ZMod 2) * e0 + (k : ZMod 2) * e1 = r' := by
      decide
    obtain ⟨k, hk, h1, h2⟩ := hfin b h (ε 0) (ε b) r hb0 hε_ne
    have hkle : k ≤ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨k, hkle, h1, h2⟩
  obtain ⟨k, hkle, hk3, hk2⟩ := hex_k
  let μ : ZMod 3 → ℕ := fun x => if x = 0 then 5 - k else k
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [hBeq, Finset.sum_pair hb0.symm]; simp only [μ, ite_true, hb0, ite_false]; omega
  · rw [hBeq, Finset.sum_pair hb0.symm]; simp only [μ, ite_true, hb0, ite_false, mul_zero, zero_add, hk3]
  · rw [hBeq, Finset.sum_pair hb0.symm]
    simp only [μ, ite_true, hb0, ite_false, hk2]

/- Milestone 2B: Self-Contained `R1.H2` (`bal_even_of_MLG_upto`), `R1.H3` (`cap_of_MLG_upto`), and Full `root_of_MLG` -/

lemma isValidMod_subset {N : ℕ} {A B : Finset (ZMod N)} (hBA : B ⊆ A) (hA : IsValidMod A) :
    IsValidMod B := by
  classical
  intro m hsize hsum b hb
  have h1 : ∑ a ∈ A, (if a ∈ B then m a else 1) = #A := by
    rw [← Finset.sum_sdiff hBA]
    have e1 : ∑ a ∈ A \ B, (if a ∈ B then m a else 1) = #(A \ B) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun a ha => by rw [if_neg (Finset.mem_sdiff.1 ha).2]
    have e2 : ∑ a ∈ B, (if a ∈ B then m a else 1) = #B := by
      rw [← hsize]
      exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
    rw [e1, e2, Finset.card_sdiff_add_card_eq_card hBA]
  have h2 : ∑ a ∈ A, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ A, a := by
    rw [← Finset.sum_sdiff hBA, ← Finset.sum_sdiff hBA (f := fun a => a)]
    have e1 : ∑ a ∈ A \ B, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ A \ B, a := by
      exact Finset.sum_congr rfl fun a ha => by rw [if_neg (Finset.mem_sdiff.1 ha).2, Nat.cast_one, one_mul]
    have e2 : ∑ a ∈ B, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ B, a := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
    rw [e1, e2]
  have key := hA (fun a => if a ∈ B then m a else 1) h1 h2 b (hBA hb)
  simpa [hb] using key

lemma halve_valid {M : ℕ} (hM : 0 < M) (C : Finset (ZMod (2 * M))) (p : ℕ)
    (hp : ∀ a ∈ C, a.val % 2 = p) (hC : IsValidMod C) :
    Set.InjOn (fun a : ZMod (2 * M) => ((a.val / 2 : ℕ) : ZMod M)) (C : Set (ZMod (2 * M))) ∧
    IsValidMod (C.image fun a => ((a.val / 2 : ℕ) : ZMod M)) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  have hinj : Set.InjOn (fun a : ZMod (2 * M) => ((a.val / 2 : ℕ) : ZMod M)) (C : Set (ZMod (2 * M))) := by
    intro a ha b hb hab
    have ha2 : a.val / 2 < M := by have := ZMod.val_lt a; omega
    have hb2 : b.val / 2 < M := by have := ZMod.val_lt b; omega
    have hq : a.val / 2 = b.val / 2 := by
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
      rwa [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h
    apply ZMod.val_injective
    have h1 := hp a ha; have h2 := hp b hb; omega
  refine ⟨hinj, ?_⟩
  intro m' hsize hsum c' hc'
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hc'
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at hsize
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at hsum
  have hS : (∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (a.val / 2)) ≡ (∑ a ∈ C, a.val / 2) [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact hsum
  have hval : ∀ a ∈ C, a = ((2 * (a.val / 2) + p : ℕ) : ZMod (2 * M)) := by
    intro a ha
    have h1 := hp a ha
    have h2 : 2 * (a.val / 2) + p = a.val := by omega
    rw [h2, ZMod.natCast_zmod_val]
  refine hC (fun a => m' ((a.val / 2 : ℕ) : ZMod M)) hsize ?_ a₀ ha₀
  have hL : ∑ a ∈ C, ((m' ((a.val / 2 : ℕ) : ZMod M) : ℕ) : ZMod (2 * M)) * a
      = ((∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (2 * (a.val / 2) + p) : ℕ) : ZMod (2 * M)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [Nat.cast_mul]; congr 1; exact hval a ha
  have hR : ∑ a ∈ C, a = ((∑ a ∈ C, (2 * (a.val / 2) + p) : ℕ) : ZMod (2 * M)) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => hval a ha
  rw [hL, hR, ZMod.natCast_eq_natCast_iff]
  have e1 : ∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (2 * (a.val / 2) + p)
      = 2 * (∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (a.val / 2)) + p * #C := by
    rw [← hsize, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a ∈ C, (2 * (a.val / 2) + p) = 2 * (∑ a ∈ C, a.val / 2) + p * #C := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm p]
  rw [e1, e2]
  exact (Nat.ModEq.mul_left' 2 hS).add_right _

lemma halves_zmod (M : ℕ) (hM : 0 < M) (x : ZMod (2 * M)) :
    2 * x = 0 ↔ x = 0 ∨ x = (M : ZMod (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hh : (M : ZMod (2 * M)).val = M := ZMod.val_cast_of_lt (by omega)
  rw [show 2 * x = 0 ↔ -x = x by rw [neg_eq_iff_add_eq_zero, two_mul x], ZMod.neg_eq_self_iff]
  constructor
  · rintro (e | e)
    · exact Or.inl e
    · right; apply ZMod.val_injective (n := 2 * M); omega
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by omega)

def halfMap (M : ℕ) : ZMod (2 * M) →+* ZMod M :=
  ZMod.castHom (dvd_mul_left M 2) (ZMod M)

lemma project_kernel (M : ℕ) (hM : 0 < M) (x : ZMod (2 * M)) :
    halfMap M x = 0 → x = 0 ∨ x = (M : ZMod (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  intro eqn
  have hval : (x.val : ZMod M) = 0 := by
    have e := congrArg (halfMap M) (ZMod.natCast_zmod_val x)
    rw [map_natCast] at e; exact e.trans eqn
  obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  have bound := ZMod.val_lt x
  have small : j < 2 := by by_contra! h; nlinarith
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · left; exact (ZMod.val_eq_zero x).mp (by simpa using hj)
  · right; apply ZMod.val_injective (n := 2 * M)
    rw [ZMod.val_cast_of_lt (by omega)]; simpa using hj

lemma missed_multiple {N : ℕ} (A : Finset (ZMod N)) (zA : (0 : ZMod N) ∈ A)
    (valid : IsValidMod A) (x : ZMod N) (hx : x ∈ A.erase 0)
    (T : Finset (ZMod N)) (hs : T ⊆ A.erase 0) (k : ℕ) (hk : 2 ≤ k) (hr : k ≤ #T + 1) :
    (k : ZMod N) * x ≠ ∑ a ∈ T, a := by
  classical
  intro eqn
  let D := A.erase 0 \ T
  have hD : D ⊆ A := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  let w (a : ZMod N) : ℕ :=
    (if a ∈ D then 1 else 0) + (if a = x then k else 0) + (if a = 0 then #T + 1 - k else 0)
  have xA := Finset.mem_of_mem_erase hx
  have hnum : (∑ a ∈ A, (if a ∈ D then 1 else 0 : ℕ)) = #D := by
    rw [← Finset.sum_filter]
    have e : A.filter (· ∈ D) = D := by ext a; simp [and_iff_right_of_imp (fun hd => hD hd)]
    simp [e]
  have hweight : (∑ a ∈ A, (if a ∈ D then a else 0)) = ∑ a ∈ D, a := by
    rw [← Finset.sum_filter]
    have e : A.filter (· ∈ D) = D := by ext a; simp [and_iff_right_of_imp (fun hd => hD hd)]
    rw [e]
  have size : ∑ a ∈ A, w a = #A := by
    simp only [w, Finset.sum_add_distrib]
    rw [hnum]; simp [Finset.sum_ite_eq', xA, zA]
    have c := Finset.card_sdiff_add_card_eq_card hs
    change #D + #T = #(A.erase 0) at c
    have ne := Finset.card_pos.mpr ⟨0, zA⟩
    rw [Finset.card_erase_of_mem zA] at c; omega
  have weighted : (∑ a ∈ A, (w a : ZMod N) * a) = ∑ a ∈ A, a := by
    simp only [w, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, zero_mul, one_mul]
    rw [hweight]; simp [Finset.sum_ite_eq', xA, zA]
    rw [eqn, Finset.sum_sdiff hs, ← Finset.sum_erase_add _ _ zA]; simp
  have unique := valid w size weighted x xA
  have xne := Finset.ne_of_mem_erase hx
  simp [w, xne] at unique
  split at unique <;> omega

lemma pack_even_small (M : ℕ) (hM : 0 < M) (A : Finset (ZMod (2 * M))) (zA : (0 : ZMod (2 * M)) ∈ A)
    (enough : 2 ≤ #A) (valid : IsValidMod A)
    (hnorm : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))) ∨ (M : ZMod (2 * M)) ∈ A) :
    2 ^ (#A - 1) + (#A - 2) ≤ 2 * M := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  let E := A.erase 0
  let P := E.erase (M : ZMod (2 * M))
  let sums := E.powerset.image (fun U => ∑ a ∈ U, a)
  have size : #E = #A - 1 := Finset.card_erase_of_mem zA
  have pc : #A - 2 ≤ #P := by
    dsimp [P]
    by_cases h : (M : ZMod (2 * M)) ∈ E
    · rw [Finset.card_erase_of_mem h, size]; omega
    · rw [Finset.erase_eq_of_notMem h, size]; omega
  have inj : Set.InjOn (fun U : Finset (ZMod (2 * M)) => ∑ a ∈ U, a) (E.powerset : Set (Finset (ZMod (2 * M)))) := by
    simpa only [sub_zero] using anchored_subset_sums_inj zA valid
  have dbl : Set.InjOn (fun x => 2 * x) (P : Set (ZMod (2 * M))) := by
    intro x hx y hy eqn
    have hxE := Finset.mem_of_mem_erase (show x ∈ P from hx)
    have hyE := Finset.mem_of_mem_erase (show y ∈ P from hy)
    rcases hnorm with full | hmA
    · exact full (Finset.mem_of_mem_erase hxE) (Finset.mem_of_mem_erase hyE) eqn
    by_contra neq
    have e : 2 * (x - y) = 0 := by linear_combination eqn
    have diff := ((halves_zmod M hM _).mp e).resolve_left (sub_ne_zero.mpr neq)
    have hm0 : (M : ZMod (2 * M)) ≠ 0 := by
      have hval := ZMod.val_cast_of_lt (n := 2 * M) (a := M) (by omega)
      intro he; rw [he, ZMod.val_zero] at hval; omega
    have hmE : (M : ZMod (2 * M)) ∈ E := Finset.mem_erase.mpr ⟨hm0, hmA⟩
    have hmy : (M : ZMod (2 * M)) ≠ y := (Finset.ne_of_mem_erase (show y ∈ P from hy)).symm
    have sp : ({(M : ZMod (2 * M)), y} : Finset _) ⊆ E := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have sq : ({x} : Finset _) ⊆ E := Finset.singleton_subset_iff.mpr hxE
    have equal := inj (Finset.mem_powerset.mpr sp) (Finset.mem_powerset.mpr sq)
      (by simpa [hmy] using (show (M : ZMod (2 * M)) + y = x by linear_combination -diff))
    have := congrArg Finset.card equal
    simp [hmy] at this
  let D := P.image fun x => 2 * x
  have apart : Disjoint sums D := by
    apply Finset.disjoint_left.mpr
    intro b hb hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x, hx, eqn⟩ := Finset.mem_image.mp hd
    have hxE := Finset.mem_of_mem_erase hx
    by_cases e : T.Nonempty
    · exact missed_multiple A zA valid x hxE T (Finset.mem_powerset.mp hT) 2 (by omega)
        (by have := Finset.card_pos.mpr e; omega) eqn
    · have := Finset.not_nonempty_iff_eq_empty.mp e
      subst T
      have eq0 : 2 * x = 0 := by simpa using eqn
      exact Finset.ne_of_mem_erase hx ((halves_zmod M hM x).mp eq0 |>.resolve_left (Finset.ne_of_mem_erase hxE))
  have cs : #sums = 2 ^ #E := (Finset.card_image_of_injOn inj).trans (Finset.card_powerset E)
  have cd : #D = #P := Finset.card_image_of_injOn dbl
  have small := (sums ∪ D).card_le_univ
  rw [Finset.card_union_of_disjoint apart, cs, cd, size, ZMod.card] at small
  omega

def bitEven {N : ℕ} (even : 2 ∣ N) : ZMod N →+* ZMod 2 := ZMod.castHom even _
def fiberEven {N : ℕ} (even : 2 ∣ N) (A : Finset (ZMod N)) (p : ZMod 2) :=
  A.filter fun a => bitEven even a = p
def balancedEven {N : ℕ} (even : 2 ∣ N) (A : Finset (ZMod N)) :=
  ∀ p : ZMod 2, 2 ≤ #(fiberEven even A p)

lemma bitEven_val {N : ℕ} [NeZero N] (even : 2 ∣ N) (a : ZMod N) :
    (bitEven even a).val = a.val % 2 := by
  have h := congrArg (bitEven even) (ZMod.natCast_zmod_val a)
  rw [map_natCast] at h; rw [← h, ZMod.val_natCast]

lemma balancedEven_iff {N : ℕ} [NeZero N] (even : 2 ∣ N) (A : Finset (ZMod N)) :
    balancedEven even A ↔
      2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧ 2 ≤ #(A.filter fun a => a.val % 2 = 1) := by
  have eqn (p : ZMod 2) : fiberEven even A p = A.filter (fun a => a.val % 2 = p.val) := by
    ext x; simp only [fiberEven, Finset.mem_filter]
    rw [← bitEven_val even x]
    exact and_congr_right fun _ => ⟨congrArg ZMod.val, fun h => (ZMod.val_injective 2) h⟩
  constructor
  · intro h
    exact ⟨by simpa only [eqn, ZMod.val_zero] using h 0,
      by simpa only [eqn, show (1 : ZMod 2).val = 1 by decide] using h 1⟩
  · intro h p
    rw [eqn]
    have lt := ZMod.val_lt p
    rcases (show p.val = 0 ∨ p.val = 1 by omega) with e | e <;> rw [e]
    · exact h.1
    · exact h.2

lemma balancedEven_translate {N : ℕ} (even : 2 ∣ N) (A : Finset (ZMod N)) (c : ZMod N)
    (bal : balancedEven even A) : balancedEven even (A.image (· + c)) := by
  classical
  intro p
  have same : fiberEven even (A.image (· + c)) p = (fiberEven even A (p - bitEven even c)).image (· + c) := by
    ext a; constructor
    · intro ha
      obtain ⟨mem, atp⟩ := Finset.mem_filter.mp ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp mem
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
      rw [map_add] at atp; exact eq_sub_iff_add_eq.mpr atp
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨mem, atp⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ mem, ?_⟩
      rw [map_add]; exact eq_sub_iff_add_eq.mp atp
  rw [same, Finset.card_image_of_injective _ (add_left_injective c)]
  exact bal _

lemma normalized_even (M : ℕ) (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (ne : A.Nonempty) :
    ∃ (c : ZMod (2 * M)),
      (0 : ZMod (2 * M)) ∈ A.image (· + c) ∧
      (Set.InjOn (fun x => 2 * x) ((A.image (· + c)) : Set (ZMod (2 * M))) ∨
        (M : ZMod (2 * M)) ∈ A.image (· + c)) := by
  classical
  by_cases h : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))
  · obtain ⟨a, ha⟩ := ne
    refine ⟨-a, Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩, Or.inl ?_⟩
    exact injOn_two_mul_translate (-a) h
  · simp only [Set.InjOn, not_forall, exists_prop] at h
    obtain ⟨a, ha, b, hb, e, hn⟩ := h
    have hroot : 2 * (b - a) = 0 := by linear_combination -e
    have half := ((halves_zmod M hM (b - a)).mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
    refine ⟨-a, Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩, Or.inr ?_⟩
    exact Finset.mem_image.mpr ⟨b, hb, by linear_combination half⟩

lemma merge_pair (M : ℕ) (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (zA : (0 : ZMod (2 * M)) ∈ A) (tA : (M : ZMod (2 * M)) ∈ A) (valid : IsValidMod A) :
    let E := A.erase (M : ZMod (2 * M))
    Set.InjOn (halfMap M) (E : Set (ZMod (2 * M))) ∧
    #(E.image (halfMap M)) = #A - 1 ∧
    IsValidMod (E.image (halfMap M)) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  let t : ZMod (2 * M) := M
  let f := halfMap M
  let E := A.erase t
  have tne : t ≠ 0 := by
    have val : t.val = M := ZMod.val_cast_of_lt (by omega)
    intro he; rw [he, ZMod.val_zero] at val; omega
  have size : #E = #A - 1 := Finset.card_erase_of_mem tA
  have inj : Set.InjOn f (E : Set (ZMod (2 * M))) := by
    intro x hx y hy e
    by_contra ne
    have xy := ((project_kernel M hM (x - y)) (by change f (x - y) = 0; rw [map_sub, e, sub_self])).resolve_left (sub_ne_zero.mpr ne)
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hyf : f y = 0 := by rw [← e, map_zero]
      exact (project_kernel M hM y hyf).elim (fun he => ne he.symm) (Finset.ne_of_mem_erase hy)
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hxf : f x = 0 := by rw [e, map_zero]
      exact (project_kernel M hM x hxf).elim ne (Finset.ne_of_mem_erase hx)
    let D := A.erase 0
    have it : t ∈ D := Finset.mem_erase.mpr ⟨tne, tA⟩
    have ix : x ∈ D := Finset.mem_erase.mpr ⟨hx0, Finset.mem_of_mem_erase hx⟩
    have iy : y ∈ D := Finset.mem_erase.mpr ⟨hy0, Finset.mem_of_mem_erase hy⟩
    have hty : t ≠ y := Ne.symm (Finset.ne_of_mem_erase hy)
    have sp : ({t, y} : Finset _) ⊆ D := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have collision := anchored_subset_sums_inj zA valid (Finset.mem_powerset.mpr sp)
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ix))
      (by simpa [hty, sub_zero] using (show t + y = x by linear_combination -xy))
    have := congrArg Finset.card collision
    simp [hty] at this
  refine ⟨inj, (Finset.card_image_of_injOn inj).trans size, ?_⟩
  intro m cnt sum u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [Finset.sum_image inj, Finset.card_image_of_injOn inj] at cnt
  rw [Finset.sum_image inj, Finset.sum_image inj] at sum
  let w (a : ZMod (2 * M)) := if a = t then 0 else m (f a)
  have wt : w t = 0 := by simp [w]
  have wE (a : ZMod (2 * M)) (ha : a ∈ E) : w a = m (f a) := if_neg (Finset.ne_of_mem_erase ha)
  have wc : (∑ a ∈ A, w a) = #E := by
    rw [← Finset.sum_erase_add _ _ tA, wt, add_zero]
    exact (Finset.sum_congr rfl wE).trans cnt
  have ws : (∑ a ∈ A, (w a : ZMod (2 * M)) * a) = ∑ a ∈ E, (m (f a) : ZMod (2 * M)) * a := by
    rw [← Finset.sum_erase_add _ _ tA, wt, Nat.cast_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun a ha => by rw [wE a ha])
  let diff := (∑ a ∈ A, (w a : ZMod (2 * M)) * a) - ∑ a ∈ E, a
  have fd : f diff = 0 := by
    dsimp only [diff]; rw [ws, map_sub, map_sum, map_sum]
    simp only [map_mul, map_natCast, sum, sub_self]
  have lift (b : ZMod (2 * M)) (hb : b ∈ A) (eqn : diff + b = t) :
      ∀ a ∈ A, w a + (if a = b then 1 else 0) = 1 := by
    apply valid
    · rw [Finset.sum_add_distrib, wc]
      have hpos := Finset.card_pos.mpr ⟨0, zA⟩
      simp only [Finset.sum_ite_eq', hb, if_true, size]; omega
    · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hb, if_true]
      have hfull : (∑ a ∈ E, a) + t = ∑ a ∈ A, a := Finset.sum_erase_add _ _ tA
      dsimp only [diff] at eqn
      linear_combination eqn + hfull
  rcases project_kernel M hM diff fd with eq0 | eqt
  · have all := lift t tA (by rw [eq0, zero_add])
    have hxne := Finset.ne_of_mem_erase hx
    have h := all x (Finset.mem_of_mem_erase hx)
    change (if x = (M : ZMod (2 * M)) then 0 else m (halfMap M x)) +
      (if x = (M : ZMod (2 * M)) then 1 else 0) = 1 at h
    rw [if_neg hxne, if_neg hxne, add_zero] at h
    exact h
  · have bad := lift 0 zA (by rw [eqt, add_zero]) t tA
    simp [w, tne] at bad

lemma lift_sum_anti (M : ℕ) (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (zA : (0 : ZMod (2 * M)) ∈ A) (hA : (M : ZMod (2 * M)) ∈ A) (valid : IsValidMod A)
    (T : Finset (ZMod (2 * M))) (hs : T = (A.erase (M : ZMod (2 * M))).erase 0)
    (m : ZMod (2 * M) → ℕ) (cnt : (∑ a ∈ T, m a) = #A)
    (weighted : halfMap M (∑ a ∈ T, (m a : ZMod (2 * M)) * a) = halfMap M (∑ a ∈ T, a)) :
    (∑ a ∈ T, (m a : ZMod (2 * M)) * a) = ∑ a ∈ T, a := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  let t : ZMod (2 * M) := M
  have tne : t ≠ 0 := by
    have val : t.val = M := ZMod.val_cast_of_lt (by omega)
    intro he; rw [he, ZMod.val_zero] at val; omega
  have hz : 0 ∈ A.erase t := Finset.mem_erase.mpr ⟨Ne.symm tne, zA⟩
  have sub : T ⊆ A := by rw [hs]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hn : (0 : ZMod (2 * M)) ∉ T := by simp [hs]
  let w (x : ZMod (2 * M)) := if x ∈ T then m x else 0
  have count : (∑ a ∈ A, w a) = #A := by
    rw [← cnt, ← Finset.sum_subset sub (f := w) (fun a _ ha => if_neg ha)]
    exact Finset.sum_congr rfl fun a ha => if_pos ha
  have sum : (∑ a ∈ A, (w a : ZMod (2 * M)) * a) = ∑ a ∈ T, (m a : ZMod (2 * M)) * a := by
    rw [← Finset.sum_subset sub (f := fun a => (w a : ZMod (2 * M)) * a) (fun a _ ha => by simp [w, ha])]
    exact Finset.sum_congr rfl fun a ha => by rw [show w a = m a from if_pos ha]
  have allsum : (∑ a ∈ T, a) + t = ∑ a ∈ A, a := by
    rw [hs, ← Finset.sum_erase_add _ _ hA, ← Finset.sum_erase_add (A.erase t) (fun a => a) hz]
    simp [t]
  have ker : halfMap M ((∑ a ∈ T, (m a : ZMod (2 * M)) * a) - ∑ a ∈ T, a) = 0 := by
    rw [map_sub, weighted, sub_self]
  rcases project_kernel M hM _ ker with e | e
  · exact sub_eq_zero.mp e
  · have hw : (∑ a ∈ A, (w a : ZMod (2 * M)) * a) = ∑ a ∈ A, a := by
      rw [sum, ← allsum]; change _ = t at e; linear_combination e
    have false_at_zero := valid w count hw 0 zA
    simp [w, hn] at false_at_zero

lemma balance_merge (M : ℕ) (ev : 2 ∣ M) (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (bal : balancedEven (dvd_mul_right 2 M) A) (more : 3 ≤ #(fiberEven (dvd_mul_right 2 M) A 0))
    (inj : Set.InjOn (halfMap M) ((A.erase (M : ZMod (2 * M))) : Set (ZMod (2 * M)))) :
    balancedEven ev ((A.erase (M : ZMod (2 * M))).image (halfMap M)) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  let t : ZMod (2 * M) := M
  let E := A.erase t
  let src := bitEven (dvd_mul_right 2 M)
  have comp (x : ZMod (2 * M)) : bitEven ev (halfMap M x) = src x := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have ht : src t = 0 := by
    change src (M : ZMod (2 * M)) = 0; rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr ev
  intro r
  have ee : fiberEven ev (E.image (halfMap M)) r =
      ((fiberEven (dvd_mul_right 2 M) A r).erase t).image (halfMap M) := by
    ext y; simp only [fiberEven, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, he⟩
      obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
      exact ⟨x, ⟨hxne, hxA, (comp x).symm.trans he⟩, rfl⟩
    · rintro ⟨x, ⟨hne, hA, he⟩, rfl⟩
      exact ⟨⟨x, Finset.mem_erase.mpr ⟨hne, hA⟩, rfl⟩, (comp x).trans he⟩
  have smaller : Set.InjOn (halfMap M) (((fiberEven (dvd_mul_right 2 M) A r).erase t) : Set (ZMod (2 * M))) :=
    inj.mono fun a ha => by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp ha
      exact Finset.mem_erase.mpr ⟨ne, (Finset.mem_filter.mp mem).1⟩
  rw [ee, Finset.card_image_of_injOn smaller]
  by_cases mem : t ∈ fiberEven (dvd_mul_right 2 M) A r
  · have er : r = 0 := (Finset.mem_filter.mp mem).2.symm.trans ht
    rw [Finset.card_erase_of_mem mem, er]; omega
  · rw [Finset.erase_eq_of_notMem mem]; exact bal r

lemma odd_projection_anti (M : ℕ) (hodd : M % 2 = 1) (A : Finset (ZMod (2 * M)))
    (zA : (0 : ZMod (2 * M)) ∈ A) (hA : (M : ZMod (2 * M)) ∈ A) (valid : IsValidMod A)
    (bal : balancedEven (dvd_mul_right 2 M) A) :
    ∃ (C : Finset (ZMod M)) (label : ZMod M → ZMod 2),
      #C + 2 = #A ∧ (0 : ZMod M) ∉ C ∧ IsValidMod (insert 0 C) ∧
      (∃ x ∈ C, label x = 0) ∧ (∃ x ∈ C, label x = 1) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, 2 * x + y = z → label y = label z) ∧
      (∀ m : ZMod M → ℕ, (∑ x ∈ C, m x) = #C + 2 →
        (∑ x ∈ C, (m x : ZMod M) * x) = ∑ x ∈ C, x →
        (∑ x ∈ C, (m x : ZMod 2) * label x) = ∑ x ∈ C, label x) := by
  classical
  have hM : 0 < M := by omega
  have : NeZero (2 * M) := ⟨by omega⟩
  let f := halfMap M
  let t : ZMod (2 * M) := M
  let g := bitEven (dvd_mul_right 2 M)
  let E := A.erase t
  let T := E.erase 0
  let C := T.image f
  have tne : t ≠ 0 := by
    have h : t.val = M := ZMod.val_cast_of_lt (by omega)
    intro e; rw [e, ZMod.val_zero] at h; omega
  have gt : g t = 1 := by
    change g (M : ZMod (2 * M)) = 1; rw [map_natCast]
    apply ZMod.val_injective (n := 2)
    rw [ZMod.val_natCast, hodd]; decide
  have zE : 0 ∈ E := Finset.mem_erase.mpr ⟨Ne.symm tne, zA⟩
  obtain ⟨iE, _, bvalid⟩ := merge_pair M hM A zA hA valid
  have iT : Set.InjOn f (T : Set (ZMod (2 * M))) := iE.mono (Finset.erase_subset _ _)
  have siz : #C + 2 = #A := by
    have s := Finset.card_erase_of_mem zE
    have e := Finset.card_erase_of_mem hA
    have non0 := Finset.card_pos.mpr ⟨0, zE⟩
    have non1 := Finset.card_pos.mpr ⟨0, zA⟩
    change #T = #E - 1 at s; change #E = #A - 1 at e
    change #(T.image f) + 2 = _
    rw [Finset.card_image_of_injOn iT]; omega
  have zC : (0 : ZMod M) ∉ C := by
    intro hz; obtain ⟨a, ha, e⟩ := Finset.mem_image.mp hz
    have eq0 := iE (Finset.mem_of_mem_erase ha) zE (e.trans (map_zero f).symm)
    exact Finset.ne_of_mem_erase ha eq0
  have eqC : insert 0 C = E.image f := by
    change insert 0 (T.image f) = E.image f
    rw [← map_zero f, ← Finset.image_insert, Finset.insert_erase zE]
  let label (y : ZMod M) : ZMod 2 :=
    if h : ∃ a ∈ T, f a = y then g h.choose else 0
  have tag (a : ZMod (2 * M)) (ha : a ∈ T) : label (f a) = g a := by
    have ex : ∃ b ∈ T, f b = f a := ⟨a, ha, rfl⟩
    simp only [label, dif_pos ex]
    exact congrArg g (iT ex.choose_spec.1 ha ex.choose_spec.2)
  have both (r : ZMod 2) : ∃ y ∈ C, label y = r := by
    by_contra! no
    have small : fiberEven (dvd_mul_right 2 M) A r ⊆ {if r = 0 then (0 : ZMod (2 * M)) else t} := by
      intro a ha
      obtain ⟨mem, eqn⟩ := Finset.mem_filter.mp ha
      change g a = r at eqn
      by_cases zz : a = 0
      · subst a; rw [map_zero] at eqn; subst r; simp
      by_cases tt : a = t
      · subst a; rw [gt] at eqn; subst r; simp
      have aT : a ∈ T := Finset.mem_erase.mpr ⟨zz, Finset.mem_erase.mpr ⟨tt, mem⟩⟩
      exact (no (f a) (Finset.mem_image_of_mem f aT) ((tag a aT).trans eqn)).elim
    have ct := Finset.card_le_card small
    rw [Finset.card_singleton] at ct
    have lb := bal r; omega
  have hdeg : ∀ m : ZMod M → ℕ, (∑ x ∈ C, m x) = #C + 2 →
      (∑ x ∈ C, (m x : ZMod M) * x) = ∑ x ∈ C, x →
      (∑ x ∈ C, (m x : ZMod 2) * label x) = ∑ x ∈ C, label x := by
    intro m count wsum
    change (∑ x ∈ T.image f, m x) = _ at count
    change (∑ x ∈ T.image f, (m x : ZMod M) * x) = ∑ x ∈ T.image f, x at wsum
    rw [Finset.sum_image iT] at count
    rw [Finset.sum_image iT, Finset.sum_image iT] at wsum
    have lifted := lift_sum_anti M hM A zA hA valid T rfl (fun a => m (f a)) (by rw [count, siz])
      (by simp only [map_sum, map_mul, map_natCast]; exact wsum)
    have hpar := congrArg g lifted
    simp only [map_sum, map_mul, map_natCast] at hpar
    change (∑ x ∈ T.image f, (m x : ZMod 2) * label x) = ∑ x ∈ T.image f, label x
    rw [Finset.sum_image iT, Finset.sum_image iT]
    calc ∑ a ∈ T, (m (f a) : ZMod 2) * label (f a)
        = ∑ a ∈ T, (m (f a) : ZMod 2) * g a := Finset.sum_congr rfl fun a ha => by rw [tag a ha]
      _ = ∑ a ∈ T, g a := hpar
      _ = ∑ a ∈ T, label (f a) := Finset.sum_congr rfl fun a ha => (tag a ha).symm
  have hedge : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, 2 * x + y = z → label y = label z := by
    intro x hx y hy z hz heq
    let m : ZMod M → ℕ := fun w => (if w = z then 0 else 1) + (if w = x then 2 else 0) + (if w = y then 1 else 0)
    have hmc : ∑ w ∈ C, m w = #C + 2 := by
      simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', hx, hy, if_true]
      have hz1 : ∑ w ∈ C, (if w = z then 0 else 1 : ℕ) = #C - 1 := by
        rw [← Finset.sum_erase_add _ _ hz, if_pos rfl, add_zero]
        have : ∑ w ∈ C.erase z, (if w = z then 0 else 1 : ℕ) = #(C.erase z) := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_congr rfl fun w hw => if_neg (Finset.ne_of_mem_erase hw)
        rw [this, Finset.card_erase_of_mem hz]
      have hpos : 1 ≤ #C := Finset.card_pos.2 ⟨z, hz⟩
      omega
    have hms : ∑ w ∈ C, (m w : ZMod M) * w = ∑ w ∈ C, w := by
      simp only [m, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', hx, hy, if_true]
      have hz2 : ∑ w ∈ C, (if w = z then (0 : ZMod M) else w) = (∑ w ∈ C, w) - z := by
        rw [← Finset.sum_erase_add _ _ hz, if_pos rfl, add_zero, ← Finset.sum_erase_add C (fun w => w) hz]
        have : ∑ w ∈ C.erase z, (if w = z then (0 : ZMod M) else w) = ∑ w ∈ C.erase z, w :=
          Finset.sum_congr rfl fun w hw => if_neg (Finset.ne_of_mem_erase hw)
        rw [this]; ring
      rw [hz2]; linear_combination heq
    have hmp := hdeg m hmc hms
    simp only [m, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', hx, hy, if_true] at hmp
    have hz3 : ∑ w ∈ C, (if w = z then (0 : ZMod 2) else label w) = (∑ w ∈ C, label w) - label z := by
      rw [← Finset.sum_erase_add _ _ hz, if_pos rfl, add_zero, ← Finset.sum_erase_add C label hz]
      have : ∑ w ∈ C.erase z, (if w = z then (0 : ZMod 2) else label w) = ∑ w ∈ C.erase z, label w :=
        Finset.sum_congr rfl fun w hw => if_neg (Finset.ne_of_mem_erase hw)
      rw [this]; ring
    rw [hz3] at hmp
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul, add_zero] at hmp
    linear_combination hmp
  exact ⟨C, label, siz, zC, eqC.symm ▸ bvalid, both 0, both 1, hedge, hdeg⟩

/-- Bounded-modulus 2-adic descent: given `H1` (up to `nmax`) and `H2` (for moduli `≤ Nmax` and
sizes `≤ nmax`), every valid `n`-set modulo `N ≤ Nmax` (`n ≤ nmax`) satisfies `2^n ≤ N + 2^v`
for some `2^v ∣ N`. -/
lemma descent_bounded {nmax Nmax : ℕ}
    (h1 : ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1)
    (h2 : ∀ n N : ℕ, n ≤ nmax → 0 < N → N ≤ Nmax → N % 2 = 0 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) → 2 ≤ #(A.filter fun a => a.val % 2 = 1) → 2 ^ n ≤ N) :
    ∀ N : ℕ, 0 < N → N ≤ Nmax → ∀ (n : ℕ) (A : Finset (ZMod N)),
      n ≤ nmax → #A = n → IsValidMod A → ∃ v : ℕ, 2 ^ v ∣ N ∧ 2 ^ n ≤ N + 2 ^ v := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hNle n A hnmax hA hvalid
    rcases Nat.mod_two_eq_zero_or_one N with hpar | hpar
    · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
      have hM : 0 < M := by omega
      by_cases hbal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧ 2 ≤ #(A.filter fun a => a.val % 2 = 1)
      · refine ⟨0, one_dvd _, ?_⟩
        have := h2 n (2 * M) hnmax hN hNle hpar A hA hvalid hbal.1 hbal.2
        omega
      · have hsplit : #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = n := by
          have h := Finset.card_filter_add_card_filter_not (s := A) (fun a : ZMod (2 * M) => a.val % 2 = 0)
          have e : (A.filter fun a => ¬ a.val % 2 = 0) = A.filter fun a => a.val % 2 = 1 :=
            Finset.filter_congr fun a _ => by omega
          rw [e] at h; omega
        obtain ⟨C, p, hCA, hCp, hCn⟩ : ∃ (C : Finset (ZMod (2 * M))) (p : ℕ),
            C ⊆ A ∧ (∀ a ∈ C, a.val % 2 = p) ∧ n ≤ #C + 1 := by
          rcases Nat.lt_or_ge (#(A.filter fun a => a.val % 2 = 1)) 2 with hO | hO
          · exact ⟨_, 0, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2, by omega⟩
          · have hE : #(A.filter fun a => a.val % 2 = 0) < 2 := by
              by_contra hcon; exact hbal ⟨by omega, hO⟩
            exact ⟨_, 1, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2, by omega⟩
        obtain ⟨hinj, hC'valid⟩ := halve_valid hM C p hCp (isValidMod_subset hCA hvalid)
        have hCle : #C ≤ n := by rw [← hA]; exact Finset.card_le_card hCA
        obtain ⟨v, hv, hle⟩ := ih M (by omega) hM (by omega) (#C) _ (by omega)
          (Finset.card_image_of_injOn hinj) hC'valid
        refine ⟨v + 1, ?_, ?_⟩
        · rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 hv
        · have hpow : 2 ^ n ≤ 2 ^ (#C + 1) := Nat.pow_le_pow_right (by norm_num) hCn
          rw [pow_succ] at hpow ⊢; omega
    · exact ⟨0, one_dvd _, by simpa using h1 n N hnmax hpar A hA hvalid⟩

/-- **Dyadic Binary Representation Lemma in `ZMod (2^v)`:**
Given `d ≤ v`, elements `u : Fin d → ZMod (2^v)` with exact 2-adic valuation `v_2(u i) = i`,
and any `X : ZMod (2^v)` divisible by `2^k` (`k ≤ l ≤ d`), there is a subset `S ⊆ {i : k ≤ i < l}`
such that `2^l ∣ (X - ∑ i ∈ S, u i).val`! -/
lemma dyadic_repr_mod {v d : ℕ} (hdv : d ≤ v) (u : Fin d → ZMod (2 ^ v))
    (hu : ∀ i : Fin d, (u i).val % 2 ^ (i.1 + 1) = 2 ^ i.1)
    (k : ℕ) :
    ∀ l : ℕ, k ≤ l → l ≤ d → ∀ X : ZMod (2 ^ v), 2 ^ k ∣ X.val →
      ∃ S : Finset (Fin d), (∀ i ∈ S, k ≤ i.1 ∧ i.1 < l) ∧
        2 ^ l ∣ (X - ∑ i ∈ S, u i).val := by
  classical
  have : NeZero (2 ^ v) := ⟨by positivity⟩
  intro l hkl hld
  induction l with
  | zero =>
    intro X hX
    have hk0 : k = 0 := by omega
    refine ⟨∅, fun i hi => by simp at hi, ?_⟩
    simp
  | succ l ih =>
    intro X hX
    by_cases hkl' : k ≤ l
    · obtain ⟨S, hSrange, hSdiv⟩ := ih hkl' (by omega) X hX
      let R : ZMod (2 ^ v) := X - ∑ i ∈ S, u i
      have hRdiv : 2 ^ l ∣ R.val := hSdiv
      by_cases hdiv1 : 2 ^ (l + 1) ∣ R.val
      · exact ⟨S, fun i hi => ⟨(hSrange i hi).1, by have := (hSrange i hi).2; omega⟩, hdiv1⟩
      · let il : Fin d := ⟨l, by omega⟩
        have hil_not : il ∉ S := fun h => by have := (hSrange il h).2; simp [il] at this
        refine ⟨insert il S, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hiS
          · exact ⟨hkl', Nat.lt_succ_self l⟩
          · exact ⟨(hSrange i hiS).1, by have := (hSrange i hiS).2; omega⟩
        · rw [Finset.sum_insert hil_not, show X - (u il + ∑ i ∈ S, u i) = R - u il by dsimp [R]; ring]
          have hpow_dvd : 2 ^ (l + 1) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
          let π := ZMod.castHom hpow_dvd (ZMod (2 ^ (l + 1)))
          have hRmod : R.val % 2 ^ (l + 1) = 2 ^ l := by
            obtain ⟨q, hq⟩ := hRdiv
            have hqodd : q % 2 = 1 := by
              by_contra hq0
              have : q % 2 = 0 := by omega
              obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
              apply hdiv1; exact ⟨r, by rw [hq, hr, pow_succ]; ring⟩
            rw [hq, pow_succ]
            have : (2 ^ l * q) % (2 ^ l * 2) = 2 ^ l * (q % 2) := Nat.mul_mod_mul_left (2 ^ l) q 2
            rw [this, hqodd, mul_one]
          have humod : (u il).val % 2 ^ (l + 1) = 2 ^ l := hu il
          have hπeq : π R = π (u il) := by
            have h1 : π R = ((R.val : ℕ) : ZMod (2 ^ (l + 1))) := by
              have := congrArg π (ZMod.natCast_zmod_val R); rw [map_natCast] at this; exact this.symm
            have h2 : π (u il) = (((u il).val : ℕ) : ZMod (2 ^ (l + 1))) := by
              have := congrArg π (ZMod.natCast_zmod_val (u il)); rw [map_natCast] at this; exact this.symm
            rw [h1, h2, ZMod.natCast_eq_natCast_iff']; exact hRmod.trans humod.symm
          have hπ0 : π (R - u il) = 0 := by rw [map_sub, hπeq, sub_self]
          have hcast0 : (((R - u il).val : ℕ) : ZMod (2 ^ (l + 1))) = 0 := by
            have := congrArg π (ZMod.natCast_zmod_val (R - u il)); rw [map_natCast] at this; exact this.trans hπ0
          exact (ZMod.natCast_eq_zero_iff _ _).1 hcast0
    · have hkeq : k = l + 1 := by omega
      subst hkeq
      refine ⟨∅, fun i hi => by simp at hi, ?_⟩
      simpa using hX

lemma coprime_pow2_mersenne (v m : ℕ) (hm : 1 ≤ m) : Nat.Coprime (2 ^ v) (2 ^ m - 1) := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_two_left, Nat.odd_iff]
  have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hpos : 2 ≤ 2 ^ m := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
  omega

lemma crt_val_pair {a b : ℕ} [NeZero (a * b)] (h : a.Coprime b) (x : ZMod (a * b)) :
    ZMod.chineseRemainder h x = ((x.val : ZMod a), (x.val : ZMod b)) := by
  have := congrArg (ZMod.chineseRemainder h) (ZMod.natCast_zmod_val x)
  rw [map_natCast] at this
  exact this.symm

/-- **CRT Singleton-Chain Decomposition (`singleton_chain_crt`):**
For any `m ≥ 1`, `v ≥ 0`, `m + v ≤ nmax`, given `H1` up to `nmax` and `H2` up to modulus
`2^v * (2^m - 1)` (and size `nmax`), EVERY valid `(m + v)`-set `A ⊂ ZMod (2^v * (2^m - 1))`
translates so that under `ZMod.chineseRemainder` into `ZMod (2^v) × ZMod (2^m - 1)` it is the
exact union of a tight odd core `{(0, b) : b ∈ B}` (`#B = m, 0 ∈ B, IsValidMod B`) and `v`
singletons `(u i, t i)` with exact 2-adic valuations `v_2(u i) = i`! -/
lemma singleton_chain_crt {nmax m : ℕ} (hm : 1 ≤ m)
    (h1 : ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1) :
    ∀ (v : ℕ), m + v ≤ nmax →
      (∀ n N : ℕ, n ≤ nmax → 0 < N → N ≤ 2 ^ v * (2 ^ m - 1) → N % 2 = 0 →
        ∀ A : Finset (ZMod N), #A = n → IsValidMod A →
        2 ≤ #(A.filter fun a => a.val % 2 = 0) → 2 ≤ #(A.filter fun a => a.val % 2 = 1) → 2 ^ n ≤ N) →
      ∀ A : Finset (ZMod (2 ^ v * (2 ^ m - 1))), #A = m + v → IsValidMod A →
        ∃ (c : ZMod (2 ^ v * (2 ^ m - 1))) (B : Finset (ZMod (2 ^ m - 1)))
          (u : Fin v → ZMod (2 ^ v)) (t : Fin v → ZMod (2 ^ m - 1)),
          #B = m ∧ (0 : ZMod (2 ^ m - 1)) ∈ B ∧ IsValidMod B ∧
          (∀ i : Fin v, (u i).val % 2 ^ (i.1 + 1) = 2 ^ i.1) ∧
          (A.image (· + c)).image (ZMod.chineseRemainder (coprime_pow2_mersenne v m hm)) =
            (B.image fun b => ((0 : ZMod (2 ^ v)), b)) ∪ (Finset.univ.image fun i : Fin v => (u i, t i)) := by
  classical
  have hm_pos : 0 < 2 ^ m - 1 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
  have hm_odd : (2 ^ m - 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  intro v
  induction v with
  | zero =>
    intro _ _ A hA hvalid
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a₀, ha₀⟩ := hAne
    have hsub1 : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.2 rfl
    let e := ZMod.chineseRemainder (coprime_pow2_mersenne 0 m hm)
    let π₂ : ZMod (2 ^ 0 * (2 ^ m - 1)) →+* ZMod (2 ^ m - 1) :=
      (RingHom.snd (ZMod (2 ^ 0)) (ZMod (2 ^ m - 1))).comp e.toRingHom
    let B := (A.image (· + (-a₀))).image π₂
    have hπ₂_inj : Function.Injective π₂ := by
      intro x y hxy
      exact e.injective (Prod.ext (Subsingleton.elim _ _) hxy)
    have hBcard : #B = m := by
      rw [Finset.card_image_of_injective _ hπ₂_inj, Finset.card_image_of_injective _ (add_left_injective _), hA, add_zero]
    have hB0 : (0 : ZMod (2 ^ m - 1)) ∈ B :=
      Finset.mem_image.2 ⟨0, Finset.mem_image.2 ⟨a₀, ha₀, add_neg_cancel a₀⟩, map_zero π₂⟩
    have hBvalid : IsValidMod B := by
      have htr := isValidMod_translate (-a₀) hvalid
      intro μ hμc hμs b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      rw [Finset.sum_image (fun _ _ _ _ h => hπ₂_inj h),
        Finset.card_image_of_injOn (fun _ _ _ _ h => hπ₂_inj h)] at hμc
      rw [Finset.sum_image (fun _ _ _ _ h => hπ₂_inj h),
        Finset.sum_image (fun _ _ _ _ h => hπ₂_inj h)] at hμs
      apply htr (fun z => μ (π₂ z)) hμc ?_ x hx
      apply hπ₂_inj
      simp only [map_sum, map_mul, map_natCast]
      exact hμs
    refine ⟨-a₀, B, Fin.elim0, Fin.elim0, hBcard, hB0, hBvalid, fun i => Fin.elim0 i, ?_⟩
    ext ⟨z1, z2⟩
    constructor
    · intro hz
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hz
      have hz1 : z1 = 0 := Subsingleton.elim z1 0
      have hz2 : π₂ x = z2 := congrArg Prod.snd hxe
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨z2, Finset.mem_image.2 ⟨x, hx, hz2⟩, Prod.ext hz1.symm rfl⟩)
    · intro hz
      rcases Finset.mem_union.1 hz with hzB | hzU
      · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hzB
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        refine Finset.mem_image.2 ⟨x, hx, ?_⟩
        apply Prod.ext
        · exact Subsingleton.elim _ _
        · exact congrArg Prod.snd hbe.symm |>.symm
      · obtain ⟨i, _, _⟩ := Finset.mem_image.1 hzU
        exact Fin.elim0 i
  | succ v ih =>
    intro hmv h2 A hA hvalid
    let M := 2 ^ v * (2 ^ m - 1)
    have hMpos : 0 < M := Nat.mul_pos (by positivity) hm_pos
    have hNeq : 2 ^ (v + 1) * (2 ^ m - 1) = 2 * M := by dsimp [M]; ring
    have hNpos : 0 < 2 ^ (v + 1) * (2 ^ m - 1) := by omega
    have : NeZero (2 ^ (v + 1) * (2 ^ m - 1)) := ⟨by omega⟩
    have : NeZero (2 * M) := ⟨by omega⟩
    have : NeZero M := ⟨by omega⟩
    have : NeZero (2 ^ (v + 1)) := ⟨by positivity⟩
    have : NeZero (2 ^ v) := ⟨by positivity⟩
    have hnotbal : ¬ (2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧ 2 ≤ #(A.filter fun a => a.val % 2 = 1)) := by
      intro ⟨he, ho⟩
      have hge := h2 (m + (v + 1)) (2 ^ (v + 1) * (2 ^ m - 1)) hmv hNpos le_rfl
        (by rw [hNeq]; omega) A hA hvalid he ho
      have hlt : 2 ^ (v + 1) * (2 ^ m - 1) < 2 ^ (m + (v + 1)) := by
        have h1' : 2 ^ m - 1 < 2 ^ m := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
        have h2' : 2 ^ (v + 1) * (2 ^ m - 1) < 2 ^ (v + 1) * 2 ^ m := Nat.mul_lt_mul_of_pos_left h1' (by positivity)
        have h3' : 2 ^ (v + 1) * 2 ^ m = 2 ^ (m + (v + 1)) := by rw [← pow_add, add_comm]
        omega
      omega
    have hsplit : #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = m + (v + 1) := by
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun a : ZMod (2 ^ (v + 1) * (2 ^ m - 1)) => a.val % 2 = 0)
      have e : (A.filter fun a => ¬ a.val % 2 = 0) = A.filter fun a => a.val % 2 = 1 :=
        Finset.filter_congr fun a _ => by omega
      rw [e, hA] at h; omega
    obtain ⟨C, p, hCA, hCp, hCge, hppar⟩ :
        ∃ (C : Finset (ZMod (2 ^ (v + 1) * (2 ^ m - 1)))) (p : ℕ),
          C ⊆ A ∧ (∀ a ∈ C, a.val % 2 = p) ∧ m + v ≤ #C ∧ (p = 0 ∨ p = 1) := by
      rcases Nat.lt_or_ge (#(A.filter fun a => a.val % 2 = 1)) 2 with hO | hO
      · exact ⟨_, 0, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2, by omega, Or.inl rfl⟩
      · have hE : #(A.filter fun a => a.val % 2 = 0) < 2 := by
          by_contra hcon; exact hnotbal ⟨by omega, hO⟩
        exact ⟨_, 1, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2, by omega, Or.inr rfl⟩
    let eqN : ZMod (2 ^ (v + 1) * (2 ^ m - 1)) ≃+* ZMod (2 * M) := ZMod.ringEquivCongr hNeq
    have heqN_val : ∀ x : ZMod (2 ^ (v + 1) * (2 ^ m - 1)), (eqN x).val = x.val :=
      fun x => ZMod.ringEquivCongr_val hNeq x
    have h2M : ∀ n N : ℕ, n ≤ nmax → 0 < N → N ≤ M → N % 2 = 0 → ∀ X : Finset (ZMod N), #X = n →
        IsValidMod X → 2 ≤ #(X.filter fun a => a.val % 2 = 0) →
        2 ≤ #(X.filter fun a => a.val % 2 = 1) → 2 ^ n ≤ N :=
      fun n N hn hNp hNle => h2 n N hn hNp (by omega)
    have hno_all_same : ∀ D : Finset (ZMod (2 ^ (v + 1) * (2 ^ m - 1))),
        #D = m + (v + 1) → IsValidMod D → (∀ a ∈ D, a.val % 2 = p) → False := by
      intro D hDcard hDv hDp
      let D2 := D.image eqN
      have hD2p : ∀ y ∈ D2, y.val % 2 = p := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [heqN_val]; exact hDp x hx
      have hD2v : IsValidMod D2 := by
        intro μ hμc hμs y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.sum_image (fun _ _ _ _ h => eqN.injective h),
          Finset.card_image_of_injOn (fun _ _ _ _ h => eqN.injective h)] at hμc
        rw [Finset.sum_image (fun _ _ _ _ h => eqN.injective h),
          Finset.sum_image (fun _ _ _ _ h => eqN.injective h)] at hμs
        apply hDv (fun z => μ (eqN z)) hμc ?_ x hx
        apply eqN.injective; simp only [map_sum, map_mul, map_natCast]; exact hμs
      obtain ⟨hinj, hDhv⟩ := halve_valid hMpos D2 p hD2p hD2v
      obtain ⟨w, hwdvd, hwle⟩ := descent_bounded h1 h2M M hMpos le_rfl (m + (v + 1)) _ hmv
        ((Finset.card_image_of_injOn hinj).trans ((Finset.card_image_of_injective _ eqN.injective).trans hDcard)) hDhv
      have hwdvd2 : 2 ^ w ∣ 2 ^ v := (coprime_pow2_mersenne w m hm).dvd_of_dvd_mul_right hwdvd
      have hwle2v : 2 ^ w ≤ 2 ^ v := Nat.le_of_dvd (by positivity) hwdvd2
      have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have hMplus : M + 2 ^ w ≤ 2 ^ (m + v) := by
        dsimp [M]; rw [pow_add, mul_comm (2 ^ m)]
        have : 2 ^ v * (2 ^ m - 1) + 2 ^ v = 2 ^ v * 2 ^ m := by zify [h1le]; ring
        omega
      have : 2 ^ (m + (v + 1)) = 2 * 2 ^ (m + v) := by
        rw [show m + (v + 1) = (m + v) + 1 by omega, pow_succ, mul_comm]
      have : 0 < 2 ^ (m + v) := by positivity
      omega
    have hCcard : #C = m + v := by
      have hCle : #C ≤ m + (v + 1) := by rw [← hA]; exact Finset.card_le_card hCA
      by_contra hne
      exact hno_all_same C (by omega) (isValidMod_subset hCA hvalid) hCp
    have hdiff_card : #(A \ C) = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hCA; omega
    obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.1 hdiff_card
    have hs₀_mem : s₀ ∈ A \ C := by rw [hs₀_eq]; simp
    have hA_eq : A = insert s₀ C := by
      rw [← Finset.sdiff_union_of_subset hCA, hs₀_eq, Finset.singleton_union]
    have hs₀_par : s₀.val % 2 ≠ p := by
      intro hpeq
      refine hno_all_same A hA hvalid fun a ha => ?_
      rw [hA_eq] at ha
      rcases Finset.mem_insert.1 ha with rfl | haC
      · exact hpeq
      · exact hCp a haC
    let pZ : ZMod (2 ^ (v + 1) * (2 ^ m - 1)) := -(p : ZMod (2 ^ (v + 1) * (2 ^ m - 1)))
    let C1 := C.image (· + pZ)
    let s1 := s₀ + pZ
    have hval_add_pZ : ∀ x : ZMod (2 ^ (v + 1) * (2 ^ m - 1)), (x + pZ).val % 2 = (x.val + p) % 2 := by
      intro x
      have h2dvd : 2 ∣ 2 ^ (v + 1) * (2 ^ m - 1) := by rw [hNeq]; exact dvd_mul_right 2 M
      have hb := congrArg (bitEven h2dvd) (show x + pZ = x - (p : ZMod (2 ^ (v + 1) * (2 ^ m - 1))) by dsimp [pZ]; ring)
      rw [map_sub, map_natCast] at hb
      have hv := congrArg ZMod.val hb
      rw [bitEven_val] at hv
      have hsub2 : ∀ a b : ZMod 2, (a - b).val = (a.val + b.val) % 2 := by decide
      rw [hsub2, bitEven_val, ZMod.val_natCast] at hv
      simpa [Nat.add_mod] using hv
    have hC1ev : ∀ y ∈ C1, y.val % 2 = 0 := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hpx := hCp x hx; rw [hval_add_pZ]; omega
    have hs1odd : s1.val % 2 = 1 := by
      change (s₀ + pZ).val % 2 = 1; rw [hval_add_pZ]; omega
    let C1_2 := C1.image eqN
    have hC1_2valid : IsValidMod C1_2 := by
      have hC1v : IsValidMod C1 := isValidMod_translate pZ (isValidMod_subset hCA hvalid)
      intro μ hμc hμs y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.sum_image (fun _ _ _ _ h => eqN.injective h),
        Finset.card_image_of_injOn (fun _ _ _ _ h => eqN.injective h)] at hμc
      rw [Finset.sum_image (fun _ _ _ _ h => eqN.injective h),
        Finset.sum_image (fun _ _ _ _ h => eqN.injective h)] at hμs
      apply hC1v (fun z => μ (eqN z)) hμc ?_ x hx
      apply eqN.injective; simp only [map_sum, map_mul, map_natCast]; exact hμs
    have hC1_2ev : ∀ y ∈ C1_2, y.val % 2 = 0 := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [heqN_val]; exact hC1ev x hx
    obtain ⟨hinj_half, hCh_valid⟩ := halve_valid hMpos C1_2 0 hC1_2ev hC1_2valid
    let Ch : Finset (ZMod M) := C1_2.image fun a => ((a.val / 2 : ℕ) : ZMod M)
    have hCh_card : #Ch = m + v := by
      rw [Finset.card_image_of_injOn hinj_half, Finset.card_image_of_injective _ eqN.injective,
        Finset.card_image_of_injective _ (add_left_injective _), hCcard]
    obtain ⟨c', B', u', t', hB'card, hB'0, hB'valid, hu', hCh_img⟩ :=
      ih (by omega) h2M Ch hCh_card hCh_valid
    let c : ZMod (2 ^ (v + 1) * (2 ^ m - 1)) := pZ + ((2 * c'.val : ℕ) : ZMod (2 ^ (v + 1) * (2 ^ m - 1)))
    have h2inj_odd : Function.Injective (fun x : ZMod (2 ^ m - 1) => 2 * x) := by
      have hcop : Nat.Coprime 2 (2 ^ m - 1) := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hm_odd
      intro x y hxy; exact ((ZMod.isUnit_iff_coprime 2 (2 ^ m - 1)).2 hcop).mul_left_cancel hxy
    let B : Finset (ZMod (2 ^ m - 1)) := B'.image fun b => 2 * b
    have hBcard : #B = m := by rw [Finset.card_image_of_injective _ h2inj_odd, hB'card]
    have hB0 : (0 : ZMod (2 ^ m - 1)) ∈ B := Finset.mem_image.2 ⟨0, hB'0, mul_zero 2⟩
    have hBvalid : IsValidMod B := by simpa using isValidMod_affine 2 0 h2inj_odd hB'valid
    let e := ZMod.chineseRemainder (coprime_pow2_mersenne (v + 1) m hm)
    let e' := ZMod.chineseRemainder (coprime_pow2_mersenne v m hm)
    let s2 := s₀ + c
    let u : Fin (v + 1) → ZMod (2 ^ (v + 1)) :=
      Fin.cases (e s2).1 (fun k => ((2 * (u' k).val : ℕ) : ZMod (2 ^ (v + 1))))
    let t : Fin (v + 1) → ZMod (2 ^ m - 1) :=
      Fin.cases (e s2).2 (fun k => 2 * t' k)
    have hu_val : ∀ i : Fin (v + 1), (u i).val % 2 ^ (i.1 + 1) = 2 ^ i.1 := by
      refine Fin.cases ?_ ?_
      · change (e s2).1.val % 2 = 1
        have hs2_odd : s2.val % 2 = 1 := by
          have h2dvd : 2 ∣ 2 ^ (v + 1) * (2 ^ m - 1) := by rw [hNeq]; exact dvd_mul_right 2 M
          have hs2_eq : s2 = s1 + ((2 * c'.val : ℕ) : ZMod _) := by dsimp [s2, s1, c]; ring
          have hb : bitEven h2dvd s2 = bitEven h2dvd s1 + bitEven h2dvd ((2 * c'.val : ℕ) : ZMod _) := by
            rw [hs2_eq, map_add]
          rw [map_natCast] at hb
          have h2e : ((2 * c'.val : ℕ) : ZMod 2) = 0 := by
            simp [show (2 : ZMod 2) = 0 by decide]
          rw [h2e, add_zero] at hb
          have hv := congrArg ZMod.val hb
          rw [bitEven_val, bitEven_val] at hv; omega
        have he1 : (e s2).1 = (s2.val : ZMod (2 ^ (v + 1))) := congrArg Prod.fst (crt_val_pair _ s2)
        rw [he1, ZMod.val_natCast]
        have h2dvd1 : 2 ∣ 2 ^ (v + 1) := dvd_pow_self 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ h2dvd1]; exact hs2_odd
      · intro k
        change (((2 * (u' k).val : ℕ) : ZMod (2 ^ (v + 1))).val) % 2 ^ (k.1 + 2) = 2 ^ (k.1 + 1)
        have hlt : 2 * (u' k).val < 2 ^ (v + 1) := by
          have := ZMod.val_lt (u' k); rw [pow_succ]; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          show 2 ^ (k.1 + 2) = 2 * 2 ^ (k.1 + 1) by rw [pow_succ, mul_comm],
          Nat.mul_mod_mul_left, hu' k, pow_succ, mul_comm]
    have hlift_C : ∀ a ∈ C,
        e (a + c) = (((2 * (e' ((((a + pZ).val / 2 : ℕ) : ZMod M) + c')).1.val : ℕ) : ZMod (2 ^ (v + 1))),
          2 * (e' ((((a + pZ).val / 2 : ℕ) : ZMod M) + c')).2) := by
      intro a ha
      let x1 := a + pZ
      have hx1ev : x1.val % 2 = 0 := hC1ev x1 (Finset.mem_image_of_mem _ ha)
      have hx1eq : x1 = ((2 * (x1.val / 2) : ℕ) : ZMod (2 ^ (v + 1) * (2 ^ m - 1))) := by
        have h2 : 2 * (x1.val / 2) = x1.val := by omega
        rw [h2, ZMod.natCast_zmod_val]
      have hac : a + c = ((2 * (x1.val / 2 + c'.val) : ℕ) : ZMod (2 ^ (v + 1) * (2 ^ m - 1))) := by
        calc a + c = x1 + ((2 * c'.val : ℕ) : ZMod _) := by dsimp [x1, c]; ring
          _ = ((2 * (x1.val / 2) : ℕ) : ZMod _) + ((2 * c'.val : ℕ) : ZMod _) := by rw [← hx1eq]
          _ = ((2 * (x1.val / 2 + c'.val) : ℕ) : ZMod _) := by push_cast; ring
      let y : ZMod M := (((x1.val / 2 : ℕ) : ZMod M) + c')
      have hy_cast : y = ((x1.val / 2 + c'.val : ℕ) : ZMod M) := by
        dsimp [y]; rw [Nat.cast_add, ZMod.natCast_zmod_val]
      have he_lhs : e (a + c) = (((2 * (x1.val / 2 + c'.val) : ℕ) : ZMod (2 ^ (v + 1))),
          ((2 * (x1.val / 2 + c'.val) : ℕ) : ZMod (2 ^ m - 1))) := by
        rw [hac, map_natCast]; rfl
      have he'_y : e' y = (((x1.val / 2 + c'.val : ℕ) : ZMod (2 ^ v)),
          ((x1.val / 2 + c'.val : ℕ) : ZMod (2 ^ m - 1))) := by
        rw [hy_cast, map_natCast]; rfl
      change e (a + c) = (((2 * (e' y).1.val : ℕ) : ZMod (2 ^ (v + 1))), 2 * (e' y).2)
      rw [he_lhs, he'_y]
      ext
      · dsimp only
        rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
        have hmod : ∀ k : ℕ, 2 * k % 2 ^ (v + 1) = 2 * (k % 2 ^ v) % 2 ^ (v + 1) := fun k => by
          rw [show 2 ^ (v + 1) = 2 * 2 ^ v by rw [pow_succ, mul_comm],
            Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        exact hmod _
      · dsimp only; push_cast; ring
    refine ⟨c, B, u, t, hBcard, hB0, hBvalid, hu_val, ?_⟩
    have hCh_eq : ∀ y : ZMod M, y ∈ Ch.image (· + c') ↔
        ∃ a ∈ C, (((a + pZ).val / 2 : ℕ) : ZMod M) + c' = y := by
      intro y; constructor
      · rintro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx1
        exact ⟨a, ha, by rw [heqN_val]⟩
      · rintro ⟨a, ha, rfl⟩
        refine Finset.mem_image.2 ⟨(((a + pZ).val / 2 : ℕ) : ZMod M), ?_, rfl⟩
        refine Finset.mem_image.2 ⟨eqN (a + pZ), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha), ?_⟩
        rw [heqN_val]
    ext ⟨z1, z2⟩
    constructor
    · intro hz
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rw [← hxe]
      rw [hA_eq] at ha
      rcases Finset.mem_insert.1 ha with rfl | haC
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
      · change e (a + c) ∈ _
        rw [hlift_C a haC]
        let y : ZMod M := (((a + pZ).val / 2 : ℕ) : ZMod M) + c'
        have hy : e' y ∈ (Ch.image (· + c')).image e' :=
          Finset.mem_image_of_mem _ ((hCh_eq y).2 ⟨a, haC, rfl⟩)
        rw [hCh_img] at hy
        rcases Finset.mem_union.1 hy with hyB | hyU
        · obtain ⟨b', hb', hbe⟩ := Finset.mem_image.1 hyB
          have h1' : (e' y).1 = 0 := (congrArg Prod.fst hbe).symm
          have h2' : (e' y).2 = b' := (congrArg Prod.snd hbe).symm
          change (((2 * (e' y).1.val : ℕ) : ZMod (2 ^ (v + 1))), 2 * (e' y).2) ∈ _
          rw [h1', ZMod.val_zero, mul_zero, Nat.cast_zero, h2']
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨2 * b', Finset.mem_image_of_mem _ hb', rfl⟩)
        · obtain ⟨k, _, hke⟩ := Finset.mem_image.1 hyU
          have h1' : (e' y).1 = u' k := (congrArg Prod.fst hke).symm
          have h2' : (e' y).2 = t' k := (congrArg Prod.snd hke).symm
          change (((2 * (e' y).1.val : ℕ) : ZMod (2 ^ (v + 1))), 2 * (e' y).2) ∈ _
          rw [h1', h2']
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k.succ, Finset.mem_univ _, rfl⟩)
    · intro hz
      rcases Finset.mem_union.1 hz with hzB | hzU
      · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hzB
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        have hmem : ((0 : ZMod (2 ^ v)), b') ∈ (Ch.image (· + c')).image e' := by
          rw [hCh_img]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨b', hb', rfl⟩)
        obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hmem
        obtain ⟨a, haC, hay⟩ := (hCh_eq y).1 hy
        refine Finset.mem_image.2 ⟨a + c, Finset.mem_image_of_mem _ (hA_eq ▸ Finset.mem_insert_of_mem haC), ?_⟩
        change e (a + c) = (z1, z2)
        rw [hlift_C a haC, hay, hye, ZMod.val_zero, mul_zero, Nat.cast_zero]; exact hbe
      · obtain ⟨i, _, hie⟩ := Finset.mem_image.1 hzU
        refine Fin.cases ?_ ?_ i hie
        · intro h0e
          exact Finset.mem_image.2 ⟨s2, Finset.mem_image_of_mem _ (hA_eq ▸ Finset.mem_insert_self s₀ C), h0e⟩
        · intro k hke
          have hmem : (u' k, t' k) ∈ (Ch.image (· + c')).image e' := by
            rw [hCh_img]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
          obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hmem
          obtain ⟨a, haC, hay⟩ := (hCh_eq y).1 hy
          refine Finset.mem_image.2 ⟨a + c, Finset.mem_image_of_mem _ (hA_eq ▸ Finset.mem_insert_of_mem haC), ?_⟩
          change e (a + c) = (z1, z2)
          rw [hlift_C a haC, hay, hye]; exact hke

lemma isValidMod_ringEquivCongr {N₁ N₂ : ℕ} (h : N₁ = N₂) {A : Finset (ZMod N₁)}
    (hA : IsValidMod A) : IsValidMod (A.image (ZMod.ringEquivCongr h)) := by
  classical
  let eqN := ZMod.ringEquivCongr h
  intro μ hμc hμs y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.sum_image (fun _ _ _ _ he => eqN.injective he),
    Finset.card_image_of_injOn (fun _ _ _ _ he => eqN.injective he)] at hμc
  rw [Finset.sum_image (fun _ _ _ _ he => eqN.injective he),
    Finset.sum_image (fun _ _ _ _ he => eqN.injective he)] at hμs
  apply hA (fun z => μ (eqN z)) hμc ?_ x hx
  apply eqN.injective; simp only [map_sum, map_mul, map_natCast]; exact hμs

lemma isValidMod_crt_contra {v m : ℕ} (hm : 1 ≤ m)
    {A : Finset (ZMod (2 ^ v * (2 ^ m - 1)))} (hA : IsValidMod A)
    (w : ZMod (2 ^ v) × ZMod (2 ^ m - 1) → ℕ)
    (P : Finset (ZMod (2 ^ v) × ZMod (2 ^ m - 1)))
    (hP : P = A.image (ZMod.chineseRemainder (coprime_pow2_mersenne v m hm)))
    (hcnt : ∑ x ∈ P, w x = #P)
    (h1 : ∑ x ∈ P, (w x : ZMod (2 ^ v)) * x.1 = ∑ x ∈ P, x.1)
    (h2 : ∑ x ∈ P, (w x : ZMod (2 ^ m - 1)) * x.2 = ∑ x ∈ P, x.2)
    (x₀ : ZMod (2 ^ v) × ZMod (2 ^ m - 1)) (hx₀ : x₀ ∈ P) (hne : w x₀ ≠ 1) : False := by
  classical
  let e := ZMod.chineseRemainder (coprime_pow2_mersenne v m hm)
  subst hP
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hx₀
  rw [Finset.sum_image (fun _ _ _ _ h => e.injective h),
    Finset.card_image_of_injOn (fun _ _ _ _ h => e.injective h)] at hcnt
  rw [Finset.sum_image (fun _ _ _ _ h => e.injective h),
    Finset.sum_image (fun _ _ _ _ h => e.injective h)] at h1 h2
  have hsum : ∑ a ∈ A, (w (e a) : ZMod (2 ^ v * (2 ^ m - 1))) * a = ∑ a ∈ A, a := by
    apply e.injective
    apply Prod.ext
    · have hl : (e (∑ a ∈ A, (w (e a) : ZMod (2 ^ v * (2 ^ m - 1))) * a)).1 =
          ∑ a ∈ A, (w (e a) : ZMod (2 ^ v)) * (e a).1 := by
        simp only [map_sum, map_mul, map_natCast, Prod.fst_sum, Prod.fst_mul, Prod.fst_natCast]
      have hr : (e (∑ a ∈ A, a)).1 = ∑ a ∈ A, (e a).1 := by simp only [map_sum, Prod.fst_sum]
      rw [hl, hr]; exact h1
    · have hl : (e (∑ a ∈ A, (w (e a) : ZMod (2 ^ v * (2 ^ m - 1))) * a)).2 =
          ∑ a ∈ A, (w (e a) : ZMod (2 ^ m - 1)) * (e a).2 := by
        simp only [map_sum, map_mul, map_natCast, Prod.snd_sum, Prod.snd_mul, Prod.snd_natCast]
      have hr : (e (∑ a ∈ A, a)).2 = ∑ a ∈ A, (e a).2 := by simp only [map_sum, Prod.snd_sum]
      rw [hl, hr]; exact h2
  exact hne (hA (fun a => w (e a)) hcnt hsum a₀ ha₀)

/-- Helper: in `ZMod (2^v)` (`v ≥ 1`), an element `x` with `2^(v-1) ∣ x.val` equals
`((2^(v-1) * r.val : ℕ) : ZMod (2^v))` for a unique `r : ZMod 2`. -/
lemma zmod_pow2_top_bit {v : ℕ} (hv : 1 ≤ v) (x : ZMod (2 ^ v)) (hdiv : 2 ^ (v - 1) ∣ x.val) :
    ∃ r : ZMod 2, x = ((2 ^ (v - 1) * r.val : ℕ) : ZMod (2 ^ v)) := by
  have : NeZero (2 ^ v) := ⟨by positivity⟩
  obtain ⟨q, hq⟩ := hdiv
  have hlt : x.val < 2 ^ v := ZMod.val_lt x
  have h2v : 2 ^ v = 2 ^ (v - 1) * 2 := by rw [← pow_succ, show v - 1 + 1 = v by omega]
  have hqlt : q < 2 := by nlinarith [Nat.pos_of_ne_zero (show 2 ^ (v - 1) ≠ 0 by positivity)]
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · refine ⟨0, ?_⟩
    rw [ZMod.val_zero, mul_zero, Nat.cast_zero]
    exact (ZMod.val_eq_zero x).1 (by omega)
  · refine ⟨1, ?_⟩
    rw [show (1 : ZMod 2).val = 1 by decide, mul_one]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 ^ (v - 1) < 2 ^ v)]; omega

/-- **3-Bucket CRT Refutation for Even-Half `R1.H2` (`m ≥ 2, v ≥ 2, m ≥ 3 ∨ v ≥ 3`):**
Refutes any valid `(m + v)`-set in `ZMod (2^v * (2^m - 1))` whose CRT image splits into:
- `m` core points `(2^(v-1)*(ε b).val, b)` (`b ∈ B`, `#B = m, 0 ∈ B, IsValidMod B`),
- `v - 2` singletons `(u i, t i)` (`1 ≤ i < v - 1`, `v_2(u i) = i`),
- `2` antipodal odd singletons `(u₀, t₀)` and `(u₀ + 2^(v-1), t₀)` (`u₀` odd). -/
lemma bal_even_anti_crt_contra {v m : ℕ} (hMLG : MLG_upto m) (hv : 2 ≤ v) (hm : 2 ≤ m)
    (hnot22 : 3 ≤ m ∨ 3 ≤ v)
    {A : Finset (ZMod (2 ^ v * (2 ^ m - 1)))} (hA : IsValidMod A)
    (B : Finset (ZMod (2 ^ m - 1))) (hBcard : #B = m) (hB0 : (0 : ZMod (2 ^ m - 1)) ∈ B)
    (hBvalid : IsValidMod B) (ε : ZMod (2 ^ m - 1) → ZMod 2)
    (u : Fin (v - 1) → ZMod (2 ^ v)) (t : Fin (v - 1) → ZMod (2 ^ m - 1))
    (hu : ∀ i : Fin (v - 1), (u i).val % 2 ^ (i.1 + 1) = 2 ^ i.1)
    (hP_eq : A.image (ZMod.chineseRemainder (coprime_pow2_mersenne v m (by omega))) =
      (B.image fun b => (((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)), b)) ∪
      ((Finset.univ.filter fun i : Fin (v - 1) => 1 ≤ i.1).image fun i => (u i, t i)) ∪
      {(u ⟨0, by omega⟩, t ⟨0, by omega⟩),
        (u ⟨0, by omega⟩ + ((2 ^ (v - 1) : ℕ) : ZMod (2 ^ v)), t ⟨0, by omega⟩)}) : False := by
  classical
  have : NeZero (2 ^ v) := ⟨by positivity⟩
  have hm_pos : 0 < 2 ^ m - 1 := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m); omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  let e := ZMod.chineseRemainder (coprime_pow2_mersenne v m (by omega))
  let htop : ZMod (2 ^ v) := ((2 ^ (v - 1) : ℕ) : ZMod (2 ^ v))
  let fC : ZMod (2 ^ m - 1) → ZMod (2 ^ v) × ZMod (2 ^ m - 1) :=
    fun b => (((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)), b)
  let I_sing : Finset (Fin (v - 1)) := Finset.univ.filter fun i => 1 ≤ i.1
  let fS : Fin (v - 1) → ZMod (2 ^ v) × ZMod (2 ^ m - 1) := fun i => (u i, t i)
  let i0 : Fin (v - 1) := ⟨0, by omega⟩
  let pA : ZMod (2 ^ v) × ZMod (2 ^ m - 1) := (u i0, t i0)
  let qA : ZMod (2 ^ v) × ZMod (2 ^ m - 1) := (u i0 + htop, t i0)
  let P_core := B.image fC
  let P_sing := I_sing.image fS
  let P_anti : Finset (ZMod (2 ^ v) × ZMod (2 ^ m - 1)) := {pA, qA}
  let P := P_core ∪ P_sing ∪ P_anti
  have hPdef : P = A.image e := hP_eq.symm
  -- Pairwise disjointness & injectivity via the 3-bucket 2-adic valuation partition!
  have h2top_val : htop.val = 2 ^ (v - 1) := by
    have hlt : 2 ^ (v - 1) < 2 ^ v := Nat.pow_lt_pow_right (by omega) (by omega)
    dsimp [htop]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hpq_ne : pA ≠ qA := by
    intro h
    have h1 : htop = 0 := by have := congrArg Prod.fst h; dsimp [pA, qA] at this; linear_combination -this
    have hpos : 0 < 2 ^ (v - 1) := by positivity
    rw [h1, ZMod.val_zero] at h2top_val; omega
  have hfC_inj : Function.Injective fC := fun b₁ b₂ h => congrArg Prod.snd h
  have hfS_inj : Function.Injective fS := by
    intro i j hij
    have huij : u i = u j := congrArg Prod.fst hij
    by_contra hne
    have hneq : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
    · have hi := hu i; have hj := hu j
      have hdvd : 2 ^ (i.1 + 1) ∣ 2 ^ j.1 := Nat.pow_dvd_pow 2 (by omega)
      have hdvd2 : 2 ^ (i.1 + 1) ∣ 2 ^ (j.1 + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hj0 : (u j).val % 2 ^ (i.1 + 1) = 0 := by
        rw [← Nat.mod_mod_of_dvd _ hdvd2, hj]; exact Nat.mod_eq_zero_of_dvd hdvd
      rw [huij, hj0] at hi
      have : 0 < 2 ^ i.1 := by positivity
      omega
    · have hi := hu i; have hj := hu j
      have hdvd : 2 ^ (j.1 + 1) ∣ 2 ^ i.1 := Nat.pow_dvd_pow 2 (by omega)
      have hdvd2 : 2 ^ (j.1 + 1) ∣ 2 ^ (i.1 + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hi0 : (u i).val % 2 ^ (j.1 + 1) = 0 := by
        rw [← Nat.mod_mod_of_dvd _ hdvd2, hi]; exact Nat.mod_eq_zero_of_dvd hdvd
      rw [← huij, hi0] at hj
      have : 0 < 2 ^ j.1 := by positivity
      omega
  have hval_core : ∀ x ∈ P_core, 2 ^ (v - 1) ∣ x.1.val := by
    intro x hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx
    dsimp [fC]
    have hlt2 : (ε b).val < 2 := ZMod.val_lt (ε b)
    have h2v : 2 ^ v = 2 ^ (v - 1) * 2 := by rw [← pow_succ, show v - 1 + 1 = v by omega]
    rcases (show (ε b).val = 0 ∨ (ε b).val = 1 by omega) with h0 | h1
    · rw [h0, mul_zero, Nat.cast_zero, ZMod.val_zero]; exact dvd_zero _
    · rw [h1, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith [Nat.pos_of_ne_zero (show 2 ^ (v - 1) ≠ 0 by positivity)])]
  have hval_sing : ∀ x ∈ P_sing, x.1.val % 2 = 0 ∧ ¬ (2 ^ (v - 1) ∣ x.1.val) := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi1 : 1 ≤ i.1 := (Finset.mem_filter.1 hi).2
    have hil : i.1 + 1 ≤ v - 1 := by omega
    have hui := hu i
    constructor
    · have hd1 : 2 ∣ 2 ^ (i.1 + 1) := dvd_pow_self 2 (by omega)
      have hd2 : 2 ∣ 2 ^ i.1 := dvd_pow_self 2 (by omega)
      rw [← Nat.mod_mod_of_dvd _ hd1, hui]; exact Nat.mod_eq_zero_of_dvd hd2
    · intro hdiv
      have hd3 : 2 ^ (i.1 + 1) ∣ 2 ^ (v - 1) := Nat.pow_dvd_pow 2 hil
      have h0 : (u i).val % 2 ^ (i.1 + 1) = 0 := Nat.mod_eq_zero_of_dvd (hd3.trans hdiv)
      have : 0 < 2 ^ i.1 := by positivity
      omega
  have hval_anti : ∀ x ∈ P_anti, x.1.val % 2 = 1 := by
    have hu0_odd : (u i0).val % 2 = 1 := by simpa [i0] using hu i0
    have htop_ev : htop.val % 2 = 0 := by
      rw [h2top_val]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    intro x hx; simp only [P_anti, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu0_odd
    · dsimp [qA]
      have h2dvd : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
      have hb : bitEven h2dvd (u i0 + htop) = bitEven h2dvd (u i0) + bitEven h2dvd htop := map_add _ _ _
      have hadd2 : ∀ a b : ZMod 2, (a + b).val = (a.val + b.val) % 2 := by decide
      have hv := congrArg ZMod.val hb
      rw [hadd2, bitEven_val, bitEven_val, bitEven_val] at hv
      omega
  have hdisj_CS : Disjoint P_core P_sing := Finset.disjoint_left.2 fun x hC hS => (hval_sing x hS).2 (hval_core x hC)
  have hdisj_CA : Disjoint P_core P_anti := Finset.disjoint_left.2 fun x hC hAn => by
    have h1 := hval_anti x hAn
    have h2 : 2 ∣ x.1.val := (dvd_pow_self 2 (by omega : v - 1 ≠ 0)).trans (hval_core x hC)
    omega
  have hdisj_SA : Disjoint P_sing P_anti := Finset.disjoint_left.2 fun x hS hAn => by
    have h1 := (hval_sing x hS).1; have h2 := hval_anti x hAn; omega
  have hdisj_CSA : Disjoint (P_core ∪ P_sing) P_anti := Finset.disjoint_union_left.2 ⟨hdisj_CA, hdisj_SA⟩
  have hIcard : #I_sing = v - 2 := by
    have h0mem : i0 ∈ (Finset.univ : Finset (Fin (v - 1))) := Finset.mem_univ _
    have heq : I_sing = Finset.univ.erase i0 := by
      ext i; simp only [I_sing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor <;> intro h
      · intro he; subst he; simp [i0] at h
      · by_contra h0; exact h (Fin.ext (by dsimp [i0]; omega))
    rw [heq, Finset.card_erase_of_mem h0mem, Finset.card_fin]; omega
  have hPcard : #P = m + v := by
    dsimp [P]
    rw [Finset.card_union_of_disjoint hdisj_CSA, Finset.card_union_of_disjoint hdisj_CS,
      Finset.card_image_of_injective _ hfC_inj, Finset.card_image_of_injective _ hfS_inj,
      Finset.card_pair hpq_ne, hBcard, hIcard]; omega
  -- Helper: compute the 3-bucket sums cleanly!
  have hP_sum1 : ∑ x ∈ P, x.1 =
      (∑ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v))) +
      (∑ i ∈ I_sing, u i) + (u i0 + (u i0 + htop)) := by
    dsimp [P]
    rw [Finset.sum_union hdisj_CSA, Finset.sum_union hdisj_CS,
      Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
      Finset.sum_image (fun _ _ _ _ h => hfS_inj h),
      Finset.sum_pair hpq_ne]
  have hP_sum2 : ∑ x ∈ P, x.2 = (∑ b ∈ B, b) + (∑ i ∈ I_sing, t i) + (t i0 + t i0) := by
    dsimp [P]
    rw [Finset.sum_union hdisj_CSA, Finset.sum_union hdisj_CS,
      Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
      Finset.sum_image (fun _ _ _ _ h => hfS_inj h),
      Finset.sum_pair hpq_ne]
  -- Define `U_sum := (u i0 + (u i0 + htop)) + ∑ i ∈ I_sing, u i` and prove `4 ∣ U_sum.val` (for `v ≥ 3`) or `U_sum = 0` (for `v = 2`)!
  let U_sum : ZMod (2 ^ v) := (u i0 + (u i0 + htop)) + ∑ i ∈ I_sing, u i
  -- Key helper: construct a contradiction from ANY `wS : Fin (v - 1) → ℕ` (supported on `I_sing`) and
  -- `wC : ZMod (2^m - 1) → ℕ` (supported on `B`) with `w = 0` on `P_anti`!
  have hbuild_contra : ∀ (wS : Fin (v - 1) → ℕ) (wC : ZMod (2 ^ m - 1) → ℕ),
      (∑ b ∈ B, wC b) + (∑ i ∈ I_sing, wS i) = m + v →
      (∑ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v))) +
        (∑ i ∈ I_sing, (wS i : ZMod (2 ^ v)) * u i) = ∑ x ∈ P, x.1 →
      (∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * b) +
        (∑ i ∈ I_sing, (wS i : ZMod (2 ^ m - 1)) * t i) = ∑ x ∈ P, x.2 → False := by
    intro wS wC htot hs1 hs2
    let w : ZMod (2 ^ v) × ZMod (2 ^ m - 1) → ℕ := fun x =>
      if x ∈ P_core then wC x.2
      else if h : ∃ i ∈ I_sing, fS i = x then wS h.choose
      else 0
    have hwC : ∀ b ∈ B, w (fC b) = wC b := fun b hb => by
      dsimp only [w]; rw [if_pos (Finset.mem_image_of_mem _ hb)]
    have hwS : ∀ i ∈ I_sing, w (fS i) = wS i := fun i hi => by
      have hnotC : fS i ∉ P_core := Finset.disjoint_right.1 hdisj_CS (Finset.mem_image_of_mem _ hi)
      have hex : ∃ j ∈ I_sing, fS j = fS i := ⟨i, hi, rfl⟩
      dsimp only [w]; rw [if_neg hnotC, dif_pos hex]
      exact congrArg wS (hfS_inj hex.choose_spec.2)
    have hwA : ∀ x ∈ P_anti, w x = 0 := fun x hx => by
      have hnotC : x ∉ P_core := Finset.disjoint_right.1 hdisj_CA hx
      have hnotS : ¬ ∃ i ∈ I_sing, fS i = x := by
        rintro ⟨i, hi, rfl⟩
        exact Finset.disjoint_right.1 hdisj_SA hx (Finset.mem_image_of_mem _ hi)
      dsimp only [w]; rw [if_neg hnotC, dif_neg hnotS]
    have hcnt : ∑ x ∈ P, w x = #P := by
      dsimp [P]
      rw [Finset.sum_union hdisj_CSA, Finset.sum_union hdisj_CS,
        Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
        Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
      have h1 : ∑ b ∈ B, w (fC b) = ∑ b ∈ B, wC b := Finset.sum_congr rfl hwC
      have h2 : ∑ i ∈ I_sing, w (fS i) = ∑ i ∈ I_sing, wS i := Finset.sum_congr rfl hwS
      have h3 : ∑ x ∈ P_anti, w x = 0 := Finset.sum_eq_zero hwA
      rw [h1, h2, h3, add_zero, hPcard]; exact htot
    have hsum1 : ∑ x ∈ P, (w x : ZMod (2 ^ v)) * x.1 = ∑ x ∈ P, x.1 := by
      dsimp [P]
      rw [Finset.sum_union hdisj_CSA, Finset.sum_union hdisj_CS,
        Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
        Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
      have h1 : ∑ b ∈ B, (w (fC b) : ZMod (2 ^ v)) * (fC b).1 =
          ∑ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) :=
        Finset.sum_congr rfl fun b hb => by rw [hwC b hb]
      have h2 : ∑ i ∈ I_sing, (w (fS i) : ZMod (2 ^ v)) * (fS i).1 =
          ∑ i ∈ I_sing, (wS i : ZMod (2 ^ v)) * u i :=
        Finset.sum_congr rfl fun i hi => by rw [hwS i hi]
      have h3 : ∑ x ∈ P_anti, (w x : ZMod (2 ^ v)) * x.1 = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hwA x hx, Nat.cast_zero, zero_mul]
      rw [h1, h2, h3, add_zero]; exact hs1
    have hsum2 : ∑ x ∈ P, (w x : ZMod (2 ^ m - 1)) * x.2 = ∑ x ∈ P, x.2 := by
      dsimp [P]
      rw [Finset.sum_union hdisj_CSA, Finset.sum_union hdisj_CS,
        Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
        Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
      have h1 : ∑ b ∈ B, (w (fC b) : ZMod (2 ^ m - 1)) * (fC b).2 =
          ∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * b :=
        Finset.sum_congr rfl fun b hb => by rw [hwC b hb]
      have h2 : ∑ i ∈ I_sing, (w (fS i) : ZMod (2 ^ m - 1)) * (fS i).2 =
          ∑ i ∈ I_sing, (wS i : ZMod (2 ^ m - 1)) * t i :=
        Finset.sum_congr rfl fun i hi => by rw [hwS i hi]
      have h3 : ∑ x ∈ P_anti, (w x : ZMod (2 ^ m - 1)) * x.2 = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hwA x hx, Nat.cast_zero, zero_mul]
      rw [h1, h2, h3, add_zero]; exact hs2
    have hpAmem : pA ∈ P := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hwpA : w pA ≠ 1 := by rw [hwA pA (Finset.mem_insert_self _ _)]; omega
    exact isValidMod_crt_contra (by omega) hA w P hPdef hcnt hsum1 hsum2 pA hpAmem hwpA
  -- Compute a subset `S_sing ⊆ I_sing` (`#S_sing ≤ v - 3` if `v ≥ 3`, `∅` if `v = 2`) such that
  -- `2^(v-1) ∣ (U_sum - ∑ i ∈ S_sing, u i).val`!
  have hex_S : ∃ (S_sing : Finset (Fin (v - 1))),
      S_sing ⊆ I_sing ∧ (v = 2 → S_sing = ∅) ∧ (3 ≤ v → #S_sing ≤ v - 3) ∧
      2 ^ (v - 1) ∣ (U_sum - ∑ i ∈ S_sing, u i).val := by
    by_cases hv2 : v = 2
    · refine ⟨∅, Finset.empty_subset _, fun _ => rfl, fun h => by omega, ?_⟩
      subst hv2
      have hIempty : I_sing = ∅ := Finset.card_eq_zero.1 (by omega)
      have hU0 : U_sum = 0 := by
        dsimp [U_sum]; rw [hIempty, Finset.sum_empty, add_zero]
        have hu0 : (u i0).val % 2 = 1 := by simpa [i0] using hu i0
        have hlt : (u i0).val < 4 := ZMod.val_lt (u i0)
        have h1 : u i0 = 1 ∨ u i0 = 3 := by
          rcases (show (u i0).val = 1 ∨ (u i0).val = 3 by omega) with h | h
          · left; apply ZMod.val_injective; rw [h]; decide
          · right; apply ZMod.val_injective; rw [h]; decide
        rcases h1 with h | h <;> (rw [h]; dsimp [htop]; decide)
      rw [Finset.sum_empty, sub_zero, hU0, ZMod.val_zero]; exact dvd_zero _
    · have hv3 : 3 ≤ v := by omega
      have h4dvd_U : 2 ^ 2 ∣ U_sum.val := by
        have h4dvd2v : 4 ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega : 2 ≤ v)
        let π4 := ZMod.castHom h4dvd2v (ZMod 4)
        have hπ_val : ∀ x : ZMod (2 ^ v), (π4 x).val = x.val % 4 := fun x => by
          have := congrArg π4 (ZMod.natCast_zmod_val x)
          rw [map_natCast] at this
          rw [← this, ZMod.val_natCast]
        have hπ_top : π4 htop = 0 := by
          dsimp [htop]; rw [map_natCast, ZMod.natCast_eq_zero_iff]
          exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ v - 1)
        have hπ_2u0 : π4 (u i0 + u i0) = 2 := by
          have hu0 : (u i0).val % 2 = 1 := by simpa [i0] using hu i0
          have hv4 := hπ_val (u i0)
          have hlt4 := ZMod.val_lt (π4 (u i0))
          have h13 : π4 (u i0) = 1 ∨ π4 (u i0) = 3 := by
            rcases (show (π4 (u i0)).val = 1 ∨ (π4 (u i0)).val = 3 by omega) with h | h
            · left; apply ZMod.val_injective; rw [h]; decide
            · right; apply ZMod.val_injective; rw [h]; decide
          rw [map_add]; rcases h13 with h | h <;> (rw [h]; decide)
        let i1 : Fin (v - 1) := ⟨1, by omega⟩
        have hi1_mem : i1 ∈ I_sing := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
        have hπ_u1 : π4 (u i1) = 2 := by
          have hu1 : (u i1).val % 4 = 2 := by simpa [i1] using hu i1
          apply ZMod.val_injective; rw [hπ_val, hu1]; decide
        have hπ_rest : ∑ i ∈ I_sing.erase i1, π4 (u i) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have hi1' : 1 ≤ i.1 := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
          have hine : i ≠ i1 := Finset.ne_of_mem_erase hi
          have hi2 : 2 ≤ i.1 := by have : i.1 ≠ 1 := fun h => hine (Fin.ext h); omega
          have hd1 : 4 ∣ 2 ^ (i.1 + 1) := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ i.1 + 1)
          have hd2 : 4 ∣ 2 ^ i.1 := by simpa using Nat.pow_dvd_pow 2 hi2
          have h0 : (u i).val % 4 = 0 := by rw [← Nat.mod_mod_of_dvd _ hd1, hu i]; exact Nat.mod_eq_zero_of_dvd hd2
          apply ZMod.val_injective; rw [hπ_val, h0, ZMod.val_zero]
        have hπU : π4 U_sum = 0 := by
          dsimp [U_sum]
          rw [show u i0 + (u i0 + htop) = (u i0 + u i0) + htop by ring, map_add, map_add,
            hπ_2u0, hπ_top, add_zero, map_sum, ← Finset.add_sum_erase _ _ hi1_mem,
            hπ_u1, hπ_rest, add_zero]; decide
        have hcast0 : (U_sum.val : ZMod 4) = 0 := by
          have := congrArg π4 (ZMod.natCast_zmod_val U_sum)
          rw [map_natCast] at this; exact this.trans hπU
        exact (ZMod.natCast_eq_zero_iff _ _).1 hcast0
      obtain ⟨S_sing, hSrange, hSdiv⟩ := dyadic_repr_mod (by omega : v - 1 ≤ v) u hu 2 (v - 1) (by omega) le_rfl U_sum h4dvd_U
      have hSsub : S_sing ⊆ I_sing := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := (hSrange i hi).1; omega⟩
      have hScard : #S_sing ≤ v - 3 := by
        have hsub : S_sing ⊆ (I_sing.erase ⟨1, by omega⟩) := fun i hi =>
          Finset.mem_erase.2 ⟨fun he => by have := (hSrange i hi).1; subst he; simp at this, hSsub hi⟩
        have h1mem : (⟨1, by omega⟩ : Fin (v - 1)) ∈ I_sing := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h1mem, hIcard] at hle
        omega
      exact ⟨S_sing, hSsub, fun h => by omega, fun _ => hScard, hSdiv⟩
  obtain ⟨S_sing, hSsub, hSv2, hSv3, hSdiv⟩ := hex_S
  -- Helper: given a `μ` on `B` of size `L ≤ L_tot`, pad with `L_tot - L` copies of `0 ∈ B`!
  -- Now split on whether `ε` is constant or nonconstant on `B`!
  by_cases hconst : ∀ b ∈ B, ε b = ε 0
  · -- **Case A (`ε` is constant on `B`):**
    -- Notice `∑_{b ∈ B} htop * (ε b).val` + `(U_sum - ∑_{i ∈ S_sing} u i)` is divisible by `2^(v-1)`!
    -- Wait: if `ε 0 = 0`, core points have `x.1 = 0`! If `ε 0 = 1`, core points have `x.1 = htop` (`2 * htop = 0`)!
    -- Even better: handle BOTH `ε 0 = 0` and `ε 0 = 1` uniformly!
    let r_rem_elem : ZMod (2 ^ v) := U_sum - ∑ i ∈ S_sing, u i
    obtain ⟨r_U, hr_U⟩ := zmod_pow2_top_bit (by omega) r_rem_elem hSdiv
    -- Target top bit needed from `S_sing` extra term `β * 2 * u_{v-2}` + core `L_core * htop * (ε 0).val`:
    -- Wait: if `v = 2`, `r_rem_elem = 0` (`U_sum = 0`, `S_sing = ∅`) AND `L_core = m + 2`,
    -- and `(m + 2) * htop * (ε 0).val = m * htop * (ε 0).val` (since `2 * htop = 0` in `ZMod (2^v)`)!!
    -- So for `v = 2`: `β = 0` ALREADY matches the top bit for BOTH `ε 0 = 0` and `ε 0 = 1`!!
    -- And for `v ≥ 3`: `#S_sing ≤ v - 3`, so for `β ∈ {0, 1}`, adding `2 * β` copies of `u_{v-2}` changes
    -- the top bit by `β * (2 * u_{v-2}) = β * htop` while changing `L_core` by `-2*β` (preserving `L_core mod 2`!)!!
    -- SO FOR BOTH `ε 0 = 0` AND `ε 0 = 1`, `β` toggles the top bit cleanly with `L_core ≥ m`!!
    have h2htop : (2 : ZMod (2 ^ v)) * htop = 0 := by
      dsimp [htop]
      have : ((2 * 2 ^ (v - 1) : ℕ) : ZMod (2 ^ v)) = 0 := by
        rw [show 2 * 2 ^ (v - 1) = 2 ^ v by rw [mul_comm, ← pow_succ, show v - 1 + 1 = v by omega]]
        exact ZMod.natCast_self (2 ^ v)
      simpa [Nat.cast_mul] using this
    by_cases hv2 : v = 2
    · -- `v = 2`: `S_sing = ∅`, `U_sum = 0`, use `wS = 0` and `L_core = m + 2` via `tight_odd_full_of_MLG_upto`!
      have hSe : S_sing = ∅ := hSv2 hv2
      have hU0 : U_sum = 0 := by
        subst hv2
        have hIempty : I_sing = ∅ := Finset.card_eq_zero.1 (by omega)
        dsimp [U_sum]; rw [hIempty, Finset.sum_empty, add_zero]
        have hu0 : (u i0).val % 2 = 1 := by simpa [i0] using hu i0
        have hlt : (u i0).val < 4 := ZMod.val_lt (u i0)
        rcases (show (u i0).val = 1 ∨ (u i0).val = 3 by omega) with h | h
        · have : u i0 = 1 := ZMod.val_injective _ (by rw [h]; decide); rw [this]; dsimp [htop]; decide
        · have : u i0 = 3 := ZMod.val_injective _ (by rw [h]; decide); rw [this]; dsimp [htop]; decide
      have hfull := tight_odd_full_of_MLG_upto hMLG hm hBcard hB0 hBvalid (∑ x ∈ P, x.2)
      obtain ⟨μ, hμc, hμs⟩ := (mem_S_iff B m (∑ x ∈ P, x.2)).1 hfull
      let wC : ZMod (2 ^ m - 1) → ℕ := fun b => μ b + if b = 0 then 2 else 0
      refine hbuild_contra (fun _ => 0) wC ?_ ?_ ?_
      · simp only [wC, Finset.sum_add_distrib, Finset.sum_ite_eq', hB0, if_true, hμc, Finset.sum_const_zero, add_zero]; omega
      · rw [hP_sum1, show (∑ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v))) +
          (∑ i ∈ I_sing, u i) + (u i0 + (u i0 + htop)) =
          (∑ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v))) + U_sum by dsimp [U_sum]; ring,
          hU0, add_zero]
        simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hL : ∑ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
            ((m + 2 : ℕ) : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε 0).val : ℕ) : ZMod (2 ^ v)) := by
          have h1 : ∀ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
              (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε 0).val : ℕ) : ZMod (2 ^ v)) := fun b hb => by rw [hconst b hb]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum]
          congr 1; simp only [wC, Finset.sum_add_distrib, Finset.sum_ite_eq', hB0, if_true, hμc]
        have hR : ∑ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
            (m : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε 0).val : ℕ) : ZMod (2 ^ v)) := by
          rw [Finset.sum_congr rfl (fun b hb => by rw [hconst b hb]), Finset.sum_const, nsmul_eq_mul, hBcard]
        rw [hL, hR, Nat.cast_add, Nat.cast_ofNat, add_mul, Nat.cast_mul]
        change (m : ZMod (2 ^ v)) * (htop * ((ε 0).val : ZMod (2 ^ v))) +
          (2 : ZMod (2 ^ v)) * (htop * ((ε 0).val : ZMod (2 ^ v))) =
          (m : ZMod (2 ^ v)) * (htop * ((ε 0).val : ZMod (2 ^ v)))
        rw [show (2 : ZMod (2 ^ v)) * (htop * ((ε 0).val : ZMod (2 ^ v))) =
          ((2 : ZMod (2 ^ v)) * htop) * ((ε 0).val : ZMod (2 ^ v)) by ring, h2htop, zero_mul, add_zero]
      · simp only [wC, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
          Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', hB0, if_true, mul_zero, add_zero,
          Finset.sum_const_zero]
        exact hμs
    · -- `v ≥ 3`: `#S_sing ≤ v - 3`! Pick `β ∈ {0, 1}` so adding `2 * β` copies of `i_top = ⟨v - 2, _⟩` matches the top bit!
      have hv3 : 3 ≤ v := by omega
      have hScard : #S_sing ≤ v - 3 := hSv3 hv3
      let i_top : Fin (v - 1) := ⟨v - 2, by omega⟩
      have hi_top_mem : i_top ∈ I_sing := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [i_top]; omega⟩
      have h2utop : (2 : ZMod (2 ^ v)) * u i_top = htop := by
        have hut : (u i_top).val % 2 ^ (v - 1) = 2 ^ (v - 2) := by
          simpa [i_top, show v - 2 + 1 = v - 1 by omega] using hu i_top
        have hlt : (u i_top).val < 2 ^ v := ZMod.val_lt (u i_top)
        have h1 : (2 * (u i_top).val) % 2 ^ v = 2 ^ (v - 1) := by
          have hmod : ∀ x : ℕ, x % 2 ^ (v - 1) = 2 ^ (v - 2) → (2 * x) % 2 ^ v = 2 ^ (v - 1) := fun x hx => by
            have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [mul_comm, ← pow_succ, show v - 1 + 1 = v by omega]
            have h2v1 : 2 ^ (v - 1) = 2 * 2 ^ (v - 2) := by rw [mul_comm, ← pow_succ, show v - 2 + 1 = v - 1 by omega]
            rw [h2v, Nat.mul_mod_mul_left, hx, ← h2v1]
          exact hmod _ hut
        apply ZMod.val_injective
        rw [h2top_val, show (2 : ZMod (2 ^ v)) * u i_top = ((2 * (u i_top).val : ℕ) : ZMod (2 ^ v)) by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val], ZMod.val_natCast, h1]
      -- Compute the required bit `β_bit : ZMod 2`:
      -- `r_rem_elem + (m - (m + v - #S_sing)) * htop * ε 0` mod `2^v`!
      -- Specifically: RHS_1 - ∑_{i ∈ S_sing} u i = m * htop * ε 0 + r_U * htop.
      -- With `β ∈ {0, 1}` copies of `2 * u i_top` (= `β * htop`), `L_core = m + v - #S_sing - 2 * β ≥ m + 1 ≥ m`,
      -- and LHS_1 - ∑_{i ∈ S_sing} u i = (m + v - #S_sing) * htop * ε 0 + β * htop!
      -- So choose `β_z : ZMod 2 := r_U + (((v - #S_sing : ℕ) : ZMod 2) * ε 0)`!
      let β_z : ZMod 2 := r_U + (((v - #S_sing : ℕ) : ZMod 2) * ε 0)
      let β : ℕ := β_z.val
      have hβle : β ≤ 1 := by have := ZMod.val_lt β_z; omega
      let wS : Fin (v - 1) → ℕ := fun i => (if i ∈ S_sing then 1 else 0) + (if i = i_top then 2 * β else 0)
      have hwS_sum : ∑ i ∈ I_sing, wS i = #S_sing + 2 * β := by
        simp only [wS, Finset.sum_add_distrib, Finset.sum_ite_eq', hi_top_mem, if_true]
        have : ∑ i ∈ I_sing, (if i ∈ S_sing then 1 else 0 : ℕ) = #S_sing := by
          rw [← Finset.sum_filter]
          have : I_sing.filter (· ∈ S_sing) = S_sing := by ext i; simp [and_iff_right_of_imp (fun h => hSsub h)]
          simp [this]
        rw [this]
      have hLge : m ≤ m + v - (#S_sing + 2 * β) := by omega
      let target2 : ZMod (2 ^ m - 1) := (∑ x ∈ P, x.2) - ∑ i ∈ I_sing, (wS i : ZMod (2 ^ m - 1)) * t i
      have hfull := tight_odd_full_of_MLG_upto hMLG hm hBcard hB0 hBvalid target2
      obtain ⟨μ, hμc, hμs⟩ := (mem_S_iff B m target2).1 hfull
      let pad := (m + v - (#S_sing + 2 * β)) - m
      let wC : ZMod (2 ^ m - 1) → ℕ := fun b => μ b + if b = 0 then pad else 0
      have hwC_sum : ∑ b ∈ B, wC b = m + v - (#S_sing + 2 * β) := by
        simp only [wC, Finset.sum_add_distrib, Finset.sum_ite_eq', hB0, if_true, hμc, pad]; omega
      refine hbuild_contra wS wC (by omega) ?_ ?_
      · -- First coordinate check:
        have hmul_htop : ∀ k : ℕ, (k : ZMod (2 ^ v)) * htop = ((k : ZMod 2).val : ZMod (2 ^ v)) * htop := by
          intro k
          calc (k : ZMod (2 ^ v)) * htop
              = ((2 * (k / 2) + k % 2 : ℕ) : ZMod (2 ^ v)) * htop := by rw [Nat.div_add_mod]
            _ = ((k / 2 : ℕ) : ZMod (2 ^ v)) * ((2 : ZMod (2 ^ v)) * htop) + ((k % 2 : ℕ) : ZMod (2 ^ v)) * htop := by
                push_cast; ring
            _ = ((k : ZMod 2).val : ZMod (2 ^ v)) * htop := by rw [h2htop, mul_zero, zero_add, ZMod.val_natCast]
        have hL_core : ∑ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
            ((m + v - (#S_sing + 2 * β) : ℕ) : ZMod (2 ^ v)) * htop * ((ε 0).val : ZMod (2 ^ v)) := by
          have h1 : ∀ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
              (wC b : ZMod (2 ^ v)) * (htop * ((ε 0).val : ZMod (2 ^ v))) := fun b hb => by
            rw [hconst b hb, Nat.cast_mul]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum, hwC_sum, mul_assoc]
        have hR_core : ∑ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
            (m : ZMod (2 ^ v)) * htop * ((ε 0).val : ZMod (2 ^ v)) := by
          have h1 : ∀ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
              htop * ((ε 0).val : ZMod (2 ^ v)) := fun b hb => by rw [hconst b hb, Nat.cast_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hBcard, mul_assoc]
        have hL_sing : ∑ i ∈ I_sing, (wS i : ZMod (2 ^ v)) * u i =
            (∑ i ∈ S_sing, u i) + (β : ZMod (2 ^ v)) * htop := by
          simp only [wS, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hi_top_mem, if_true]
          have h1 : ∑ i ∈ I_sing, (if i ∈ S_sing then u i else 0) = ∑ i ∈ S_sing, u i := by
            rw [← Finset.sum_filter]
            have : I_sing.filter (· ∈ S_sing) = S_sing := by ext i; simp [and_iff_right_of_imp (fun h => hSsub h)]
            rw [this]
          rw [h1, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ZMod (2 ^ v)), mul_assoc, h2utop]
        rw [hL_core, hL_sing, hP_sum1, hR_core]
        have hUeq : (∑ i ∈ I_sing, u i) + (u i0 + (u i0 + htop)) =
            (∑ i ∈ S_sing, u i) + (r_U.val : ZMod (2 ^ v)) * htop := by
          have h1 : U_sum = (∑ i ∈ S_sing, u i) + r_rem_elem := by dsimp [r_rem_elem]; ring
          have h2 : r_rem_elem = (r_U.val : ZMod (2 ^ v)) * htop := by
            rw [hr_U, Nat.cast_mul, mul_comm]
          calc (∑ i ∈ I_sing, u i) + (u i0 + (u i0 + htop)) = U_sum := by dsimp [U_sum]; ring
            _ = (∑ i ∈ S_sing, u i) + (r_U.val : ZMod (2 ^ v)) * htop := by rw [h1, h2]
        rw [add_assoc, hUeq]
        have hdiff_eq : (m + v - (#S_sing + 2 * β) : ℕ) * (ε 0).val + β ≡ m * (ε 0).val + r_U.val [MOD 2] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast
          have hsub : ((m + v - (#S_sing + 2 * β) : ℕ) : ZMod 2) =
              (m : ZMod 2) + ((v - #S_sing : ℕ) : ZMod 2) := by
            have heq : m + v - (#S_sing + 2 * β) + 2 * β = m + (v - #S_sing) := by omega
            have := congrArg (fun k : ℕ => (k : ZMod 2)) heq
            push_cast at this
            have h2z : (2 : ZMod 2) = 0 := by decide
            rw [h2z, zero_mul, add_zero] at this
            exact this
          have hβc : (β : ZMod 2) = β_z := ZMod.natCast_zmod_val β_z
          have hεc : ((ε 0).val : ZMod 2) = ε 0 := ZMod.natCast_zmod_val (ε 0)
          have hrUc : (r_U.val : ZMod 2) = r_U := ZMod.natCast_zmod_val r_U
          rw [hsub, hβc, hεc, hrUc]
          dsimp [β_z]
          have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
          calc ((m : ZMod 2) + ((v - #S_sing : ℕ) : ZMod 2)) * ε 0 + (r_U + ((v - #S_sing : ℕ) : ZMod 2) * ε 0)
              = (m : ZMod 2) * ε 0 + r_U + (((v - #S_sing : ℕ) : ZMod 2) * ε 0 + ((v - #S_sing : ℕ) : ZMod 2) * ε 0) := by ring
            _ = (m : ZMod 2) * ε 0 + r_U := by rw [h2z, add_zero]
        have hhtop_eq : (((m + v - (#S_sing + 2 * β) : ℕ) * (ε 0).val + β : ℕ) : ZMod (2 ^ v)) * htop =
            ((m * (ε 0).val + r_U.val : ℕ) : ZMod (2 ^ v)) * htop := by
          rw [hmul_htop ((m + v - (#S_sing + 2 * β) : ℕ) * (ε 0).val + β),
            hmul_htop (m * (ε 0).val + r_U.val), (ZMod.natCast_eq_natCast_iff _ _ 2).2 hdiff_eq]
        push_cast at hhtop_eq
        linear_combination hhtop_eq
      · -- Second coordinate check:
        simp only [wC, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', hB0, if_true, mul_zero, add_zero, hμs]
        dsimp [target2]; ring
  · -- **Case B (`ε` is NONCONSTANT on `B`):**
    push Not at hconst
    obtain ⟨b₁, hb₁B, hεne⟩ := hconst
    have hε01 : (∃ x ∈ B, ε x = 0) ∧ (∃ y ∈ B, ε y = 1) := by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (ε 0) with h0 | h1
      · exact ⟨⟨0, hB0, h0⟩, ⟨b₁, hb₁B, (by decide : ∀ p q : ZMod 2, p = 0 → q ≠ p → q = 1) _ _ h0 hεne⟩⟩
      · exact ⟨⟨b₁, hb₁B, (by decide : ∀ p q : ZMod 2, p = 1 → q ≠ p → q = 0) _ _ h1 hεne⟩, ⟨0, hB0, h1⟩⟩
    -- Use `wS i = if i ∈ S_sing then 1 else 0` (`0` on `P_anti`!), leaving `L_core = m + v - #S_sing` slots!
    -- Notice: if `v = 2`, `S_sing = ∅`, `L_core = m + 2` (and `m ≥ 3` by `hnot22`)!
    -- If `v ≥ 3`, `#S_sing ≤ v - 3`, `L_core ≥ m + 3` (`≥ 5` if `m = 2`, `≥ m + 2` if `m ≥ 3`)!
    let wS : Fin (v - 1) → ℕ := fun i => if i ∈ S_sing then 1 else 0
    have hwS_sum : ∑ i ∈ I_sing, wS i = #S_sing := by
      simp only [wS, ← Finset.sum_filter]
      have : I_sing.filter (· ∈ S_sing) = S_sing := by ext i; simp [and_iff_right_of_imp (fun h => hSsub h)]
      simp [this]
    let L_core := m + v - #S_sing
    have hLcore_ge : (m = 2 → 5 ≤ L_core) ∧ (3 ≤ m → m + 2 ≤ L_core) := by
      constructor
      · intro hm2; have hv3 : 3 ≤ v := by omega
        have := hSv3 hv3; dsimp [L_core]; omega
      · intro hm3
        by_cases hv2 : v = 2
        · have hSe := hSv2 hv2; dsimp [L_core]; rw [hSe, Finset.card_empty]; omega
        · have := hSv3 (by omega); dsimp [L_core]; omega
    let r_rem_elem : ZMod (2 ^ v) := U_sum - ∑ i ∈ S_sing, u i
    obtain ⟨r_U, hr_U⟩ := zmod_pow2_top_bit (by omega) r_rem_elem hSdiv
    let target_r : ZMod 2 := (∑ b ∈ B, ε b) + r_U
    let target2 : ZMod (2 ^ m - 1) := (∑ x ∈ P, x.2) - ∑ i ∈ I_sing, (wS i : ZMod (2 ^ m - 1)) * t i
    have hex_wC : ∃ wC : ZMod (2 ^ m - 1) → ℕ,
        (∑ b ∈ B, wC b) = L_core ∧
        (∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * b) = target2 ∧
        (∑ b ∈ B, (wC b : ZMod 2) * ε b) = target_r := by
      by_cases hm2 : m = 2
      · subst hm2
        have h5le : 5 ≤ L_core := hLcore_ge.1 rfl
        let pad := L_core - 5
        obtain ⟨μ, hμc, hμs, hμp⟩ := tight_odd_parity_cover_m2 hBcard hB0 ε hε01.1 hε01.2
          target2 (target_r - (pad : ZMod 2) * ε 0)
        have hμc' : ∑ b ∈ B, μ b = 5 := hμc
        have hμs' : ∑ b ∈ B, (μ b : ZMod (2 ^ 2 - 1)) * b = target2 := hμs
        have hμp' : ∑ b ∈ B, (μ b : ZMod 2) * ε b = target_r - (pad : ZMod 2) * ε 0 := hμp
        refine ⟨fun b => μ b + if b = 0 then pad else 0, ?_, ?_, ?_⟩
        · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hB0, hμc']; dsimp [pad]; omega
        · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero,
            ite_mul, zero_mul]
          rw [Finset.sum_ite_eq', if_pos hB0, mul_zero, add_zero, hμs']
        · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero,
            ite_mul, zero_mul]
          rw [Finset.sum_ite_eq', if_pos hB0, hμp']; ring
      · have hm3 : 3 ≤ m := by omega
        have hm2le : m + 2 ≤ L_core := hLcore_ge.2 hm3
        let pad := L_core - (m + 2)
        obtain ⟨μ, hμc, hμs, hμp⟩ := tight_odd_parity_cover_of_MLG_upto hMLG hm3 hBcard hB0 hBvalid
          ε hε01.1 hε01.2 target2 (target_r - (pad : ZMod 2) * ε 0)
        refine ⟨fun b => μ b + if b = 0 then pad else 0, ?_, ?_, ?_⟩
        · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hB0, if_true, hμc]; dsimp [pad]; omega
        · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq', hB0, if_true, mul_zero, add_zero, hμs]
        · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq', hB0, if_true, hμp]; ring
    obtain ⟨wC, hwCc, hwCs, hwCp⟩ := hex_wC
    have h2htop : (2 : ZMod (2 ^ v)) * htop = 0 := by
      dsimp [htop]
      have : ((2 * 2 ^ (v - 1) : ℕ) : ZMod (2 ^ v)) = 0 := by
        rw [show 2 * 2 ^ (v - 1) = 2 ^ v by rw [mul_comm, ← pow_succ, show v - 1 + 1 = v by omega]]
        exact ZMod.natCast_self (2 ^ v)
      simpa [Nat.cast_mul] using this
    have hmul_htop : ∀ k : ℕ, (k : ZMod (2 ^ v)) * htop = ((k : ZMod 2).val : ZMod (2 ^ v)) * htop := by
      intro k
      calc (k : ZMod (2 ^ v)) * htop
          = ((2 * (k / 2) + k % 2 : ℕ) : ZMod (2 ^ v)) * htop := by rw [Nat.div_add_mod]
        _ = ((k / 2 : ℕ) : ZMod (2 ^ v)) * ((2 : ZMod (2 ^ v)) * htop) + ((k % 2 : ℕ) : ZMod (2 ^ v)) * htop := by
            push_cast; ring
        _ = ((k : ZMod 2).val : ZMod (2 ^ v)) * htop := by rw [h2htop, mul_zero, zero_add, ZMod.val_natCast]
    have hSbound : #S_sing ≤ v := by
      by_cases hv2 : v = 2
      · rw [hSv2 hv2]; simp
      · have := hSv3 (by omega); omega
    refine hbuild_contra wS wC (by dsimp [L_core] at hwCc; omega) ?_ ?_
    · have hL_sing : ∑ i ∈ I_sing, (wS i : ZMod (2 ^ v)) * u i = ∑ i ∈ S_sing, u i := by
        simp only [wS, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        have : I_sing.filter (· ∈ S_sing) = S_sing := by ext i; simp [and_iff_right_of_imp (fun h => hSsub h)]
        rw [this]
      have hL_core : ∑ b ∈ B, (wC b : ZMod (2 ^ v)) * ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
          ((∑ b ∈ B, wC b * (ε b).val : ℕ) : ZMod (2 ^ v)) * htop := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, Nat.cast_mul]; dsimp [htop]; ring
      have hR_core : ∑ b ∈ B, ((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)) =
          ((∑ b ∈ B, (ε b).val : ℕ) : ZMod (2 ^ v)) * htop := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul]; dsimp [htop]; ring
      have hUeq : (∑ i ∈ I_sing, u i) + (u i0 + (u i0 + htop)) =
          (∑ i ∈ S_sing, u i) + (r_U.val : ZMod (2 ^ v)) * htop := by
        have h1 : U_sum = (∑ i ∈ S_sing, u i) + r_rem_elem := by dsimp [r_rem_elem]; ring
        have h2 : r_rem_elem = (r_U.val : ZMod (2 ^ v)) * htop := by rw [hr_U, Nat.cast_mul, mul_comm]
        calc (∑ i ∈ I_sing, u i) + (u i0 + (u i0 + htop)) = U_sum := by dsimp [U_sum]; ring
          _ = (∑ i ∈ S_sing, u i) + (r_U.val : ZMod (2 ^ v)) * htop := by rw [h1, h2]
      rw [hL_core, hL_sing, hP_sum1, hR_core, add_assoc, hUeq]
      have hmod2 : (∑ b ∈ B, wC b * (ε b).val) ≡ (∑ b ∈ B, (ε b).val) + r_U.val [MOD 2] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        exact hwCp
      have hhtop_eq : ((∑ b ∈ B, wC b * (ε b).val : ℕ) : ZMod (2 ^ v)) * htop =
          (((∑ b ∈ B, (ε b).val) + r_U.val : ℕ) : ZMod (2 ^ v)) * htop := by
        rw [hmul_htop (∑ b ∈ B, wC b * (ε b).val),
          hmul_htop ((∑ b ∈ B, (ε b).val) + r_U.val), (ZMod.natCast_eq_natCast_iff _ _ 2).2 hmod2]
      have hsum_push : (((∑ b ∈ B, (ε b).val) + r_U.val : ℕ) : ZMod (2 ^ v)) * htop =
          ((∑ b ∈ B, (ε b).val : ℕ) : ZMod (2 ^ v)) * htop + (r_U.val : ZMod (2 ^ v)) * htop := by
        push_cast; ring
      rw [hhtop_eq, hsum_push]; ring
    · rw [hwCs]; dsimp [target2]; ring

/-- **Balanced Even Moduli `R1.H2` from `MLG_upto (nmax - 2)` + `K_3 = S_2` up to `nmax - 1` + Odd + Balanced-No-Anti at `nmax`:** -/
theorem bal_even_of_components {nmax : ℕ}
    (hMLG_sub2 : MLG_upto (nmax - 2))
    (hK3_sub1 : ∀ m : ℕ, 5 ≤ m → m ≤ nmax - 1 → ∀ B : Finset (ZMod (2 ^ m - 1)),
      #B = m → (0 : ZMod (2 ^ m - 1)) ∈ B → IsValidMod B → #(K B 3) = #(S B 2))
    (hodd : ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1)
    (hbal0 : ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      #A ≤ nmax → 4 ≤ #A → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M) :
    ∀ N : ℕ, 0 < N → N % 2 = 0 → ∀ (n : ℕ) (A : Finset (ZMod N)),
      n ≤ nmax → #A = n → IsValidMod A →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) → 2 ^ n ≤ N := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hpar n A hnmax hcard hvalid he ho
    obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    have : NeZero (2 * M) := ⟨by omega⟩
    have : NeZero M := ⟨by omega⟩
    have hn4 : 4 ≤ n := by
      have hdisj : Disjoint (A.filter fun a => a.val % 2 = 0) (A.filter fun a => a.val % 2 = 1) :=
        Finset.disjoint_filter.2 fun a _ h0 h1 => by omega
      have hsub : (A.filter fun a => a.val % 2 = 0) ∪ (A.filter fun a => a.val % 2 = 1) ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcard] at this; omega
    have hbalA : balancedEven (dvd_mul_right 2 M) A := (balancedEven_iff (dvd_mul_right 2 M) A).2 ⟨he, ho⟩
    obtain ⟨c, h0A1, hnorm⟩ := normalized_even M hM A (Finset.card_pos.1 (by omega))
    let A1 := A.image (· + c)
    have hA1card : #A1 = n := by rw [Finset.card_image_of_injective _ (add_left_injective c), hcard]
    have hA1valid : IsValidMod A1 := isValidMod_translate c hvalid
    have hA1bal : balancedEven (dvd_mul_right 2 M) A1 := balancedEven_translate (dvd_mul_right 2 M) A c hbalA
    have hA1eh := (balancedEven_iff (dvd_mul_right 2 M) A1).1 hA1bal
    rcases hnorm with h2inj | hMA1
    · -- Case 1: Doubling injective on `A1` -> `hbal0`!
      have := hbal0 M hM A1 (by omega) (by omega) h0A1 h2inj hA1eh.1 hA1eh.2 hA1valid
      rwa [hA1card] at this
    · -- Case 2: Antipodal pair `0, M ∈ A1`!
      rcases Nat.mod_two_eq_zero_or_one M with hMev | hModd
      · -- Subcase 2b/2c: `M` is even!
        have h2dvdM : 2 ∣ M := Nat.dvd_of_mod_eq_zero hMev
        by_cases h3ev : 3 ≤ #(fiberEven (dvd_mul_right 2 M) A1 0)
        · -- Subcase 2b: `≥ 3` evens -> `merge_pair` + `balance_merge` + IH on `M`!
          obtain ⟨hinj, hBcard, hBvalid⟩ := merge_pair M hM A1 h0A1 hMA1 hA1valid
          have hBbal := balance_merge M h2dvdM hM A1 hA1bal h3ev hinj
          have hBeh := (balancedEven_iff h2dvdM _).1 hBbal
          have hge := ih M (by omega) hM hMev (n - 1) _ (by omega) (by rw [hBcard, hA1card]) hBvalid hBeh.1 hBeh.2
          have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
          omega
        · -- Subcase 2c: `= 2` evens (`0, M`), all other `n - 2` elements odd!
          by_contra hlt
          push Not at hlt
          obtain ⟨hinj_mp, hBhcard, hBhvalid⟩ := merge_pair M hM A1 h0A1 hMA1 hA1valid
          let E1 := A1.erase (M : ZMod (2 * M))
          let B_half := E1.image (halfMap M)
          have h2_le_M : ∀ n' N' : ℕ, n' ≤ nmax → 0 < N' → N' ≤ M → N' % 2 = 0 →
              ∀ X : Finset (ZMod N'), #X = n' → IsValidMod X →
              2 ≤ #(X.filter fun a => a.val % 2 = 0) →
              2 ≤ #(X.filter fun a => a.val % 2 = 1) → 2 ^ n' ≤ N' :=
            fun n' N' hn' hN'p hN'le hN'ev X hXc hXv hXe hXo =>
              ih N' (by omega) hN'p hN'ev n' X hn' hXc hXv hXe hXo
          obtain ⟨w, hwdvd, hwle⟩ := descent_bounded hodd h2_le_M M hM le_rfl
            (n - 1) B_half (by omega) (by rw [hBhcard, hA1card]) hBhvalid
          obtain ⟨k, hk⟩ := hwdvd
          have hMlt : M < 2 ^ (n - 1) := by
            have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
            omega
          have hkpos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h; omega; exact h
          have hwlt : w < n - 1 := by
            by_contra hcon
            have : 2 ^ (n - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 ^ w ≤ 2 ^ w * k := Nat.le_mul_of_pos_right _ hkpos
            omega
          let m := n - 1 - w
          have hm1 : 1 ≤ m := by omega
          have hpow : 2 ^ (n - 1) = 2 ^ w * 2 ^ m := by rw [← pow_add]; congr 1; omega
          have hkeq : k = 2 ^ m - 1 := by
            have h1' : 2 ^ m ≤ k + 1 := Nat.le_of_mul_le_mul_left (by rw [← hpow, mul_add, mul_one, ← hk]; exact hwle) (by positivity)
            have h2' : k < 2 ^ m := Nat.lt_of_mul_lt_mul_left (a := 2 ^ w) (by rw [← hpow, ← hk]; exact hMlt)
            omega
          have hMeq : M = 2 ^ w * (2 ^ m - 1) := by rw [hk, hkeq]
          have hm_odd : (2 ^ m - 1) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
            have h2l : 2 ≤ 2 ^ m := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm1; omega
            omega
          have hw1 : 1 ≤ w := by
            by_contra hw0
            have hwz : w = 0 := by omega
            rw [hwz, pow_zero, one_mul] at hMeq; omega
          let v := w + 1
          have hv2 : 2 ≤ v := by omega
          have hmv : m + v = n := by omega
          have hMeqv : M = 2 ^ (v - 1) * (2 ^ m - 1) := by simpa [v] using hMeq
          have h2Meq : 2 * M = 2 ^ v * (2 ^ m - 1) := by
            rw [hMeq]; dsimp [v]; rw [pow_succ]; ring
          -- Case `m = 1`: killed immediately by `pack_even_small`!
          by_cases hm_one : m = 1
          · have hpack := pack_even_small M hM A1 h0A1 (by omega) hA1valid (Or.inr hMA1)
            have hnv1 : n - 1 = v := by omega
            rw [hA1card, h2Meq, hm_one, hnv1] at hpack
            norm_num at hpack; omega
          · have hm2 : 2 ≤ m := by omega
            -- Case `m = 2 ∧ v = 2`: killed immediately by `no_valid_12_anti`!
            by_cases h22 : m = 2 ∧ v = 2
            · have h12 : 2 * M = 12 := by rw [h2Meq, h22.1, h22.2]; norm_num
              let eq12 := ZMod.ringEquivCongr h12
              let A12 := A1.image eq12
              have hA12card : #A12 = 4 := by
                rw [Finset.card_image_of_injective _ eq12.injective, hA1card]; omega
              have hA120 : (0 : ZMod 12) ∈ A12 := Finset.mem_image.2 ⟨0, h0A1, map_zero eq12⟩
              have hA126 : (6 : ZMod 12) ∈ A12 := by
                refine Finset.mem_image.2 ⟨(M : ZMod (2 * M)), hMA1, ?_⟩
                rw [map_natCast]; have hM6 : M = 6 := by omega
                rw [hM6]; rfl
              have hA12ev : #(A12.filter fun a => a.val % 2 = 0) = 2 := by
                have hfeq : A12.filter (fun a => a.val % 2 = 0) = (A1.filter fun a => a.val % 2 = 0).image eq12 := by
                  ext y; simp only [A12, Finset.mem_filter, Finset.mem_image]
                  constructor
                  · rintro ⟨⟨a, ha, rfl⟩, hy⟩
                    exact ⟨a, ⟨ha, by rwa [ZMod.ringEquivCongr_val] at hy⟩, rfl⟩
                  · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
                    exact ⟨⟨a, ha, rfl⟩, by rw [ZMod.ringEquivCongr_val]; exact ha0⟩
                have hfib0_card : #(A1.filter fun a => a.val % 2 = 0) = #(fiberEven (dvd_mul_right 2 M) A1 0) := by
                  congr 1; ext a; simp only [fiberEven, Finset.mem_filter]
                  exact and_congr_right fun _ => by
                    rw [← bitEven_val (dvd_mul_right 2 M) a]; exact ZMod.val_eq_zero _
                have hge2 : 2 ≤ #(fiberEven (dvd_mul_right 2 M) A1 0) := hA1bal 0
                rw [hfeq, Finset.card_image_of_injective _ eq12.injective, hfib0_card]; omega
              exact no_valid_12_anti A12 hA12card hA120 hA126 hA12ev (isValidMod_ringEquivCongr h12 hA1valid)
            · -- General case: `m ≥ 2`, `v ≥ 2`, `m ≥ 3 ∨ v ≥ 3`!
              have hnot22 : 3 ≤ m ∨ 3 ≤ v := by omega
              -- Transport `B_half` to `ZMod (2^(v-1) * (2^m - 1))` and apply `singleton_chain_crt`!
              let eqM := ZMod.ringEquivCongr hMeqv
              let eqN := ZMod.ringEquivCongr h2Meq
              let Bh' := B_half.image eqM
              have hBh'card : #Bh' = m + (v - 1) := by
                rw [Finset.card_image_of_injective _ eqM.injective, hBhcard, hA1card]; omega
              have hBh'valid : IsValidMod Bh' := isValidMod_ringEquivCongr hMeqv hBhvalid
              have h2_le_v1 : ∀ n' N' : ℕ, n' ≤ nmax → 0 < N' → N' ≤ 2 ^ (v - 1) * (2 ^ m - 1) →
                  N' % 2 = 0 → ∀ X : Finset (ZMod N'), #X = n' → IsValidMod X →
                  2 ≤ #(X.filter fun a => a.val % 2 = 0) →
                  2 ≤ #(X.filter fun a => a.val % 2 = 1) → 2 ^ n' ≤ N' :=
                fun n' N' hn' hN'p hN'le => h2_le_M n' N' hn' hN'p (by omega)
              obtain ⟨cB, B_core, uB, tB, hBccard, hBc0, hBcvalid, huB, hBh_img⟩ :=
                singleton_chain_crt (by omega : 1 ≤ m) hodd (v - 1) (by omega)
                  h2_le_v1 Bh' hBh'card hBh'valid
              -- Establish `0` is the UNIQUE even element of `B_half` (hence `cB` is ODD and `0 + cB` maps to `(uB 0, tB 0)`)!
              have : NeZero (2 ^ v * (2 ^ m - 1)) := ⟨by omega⟩
              have : NeZero (2 ^ (v - 1) * (2 ^ m - 1)) := ⟨by omega⟩
              have : NeZero (2 ^ v) := ⟨by positivity⟩
              have : NeZero (2 ^ (v - 1)) := ⟨by positivity⟩
              have hm_pos : 0 < 2 ^ m - 1 := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m); omega
              have : NeZero (2 ^ m - 1) := ⟨by omega⟩
              have h0_fib : (0 : ZMod (2 * M)) ∈ fiberEven (dvd_mul_right 2 M) A1 0 :=
                Finset.mem_filter.2 ⟨h0A1, map_zero _⟩
              have hM_fib : (M : ZMod (2 * M)) ∈ fiberEven (dvd_mul_right 2 M) A1 0 := by
                refine Finset.mem_filter.2 ⟨hMA1, ?_⟩
                rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 h2dvdM
              have hMne0 : (M : ZMod (2 * M)) ≠ 0 := by
                intro he; have := ZMod.val_cast_of_lt (n := 2 * M) (a := M) (by omega)
                rw [he, ZMod.val_zero] at this; omega
              have hfib0_eq : fiberEven (dvd_mul_right 2 M) A1 0 = {0, (M : ZMod (2 * M))} := by
                have hsub : ({0, (M : ZMod (2 * M))} : Finset _) ⊆ fiberEven (dvd_mul_right 2 M) A1 0 := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl; exact h0_fib; exact hM_fib
                have hcard_le : #(fiberEven (dvd_mul_right 2 M) A1 0) ≤ #({0, (M : ZMod (2 * M))} : Finset _) := by
                  rw [Finset.card_pair hMne0.symm]; omega
                exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
              -- Every element `y ∈ Bh'` other than `0` is ODD!
              have hBh'_odd : ∀ y ∈ Bh', y ≠ 0 → y.val % 2 = 1 := by
                intro y hy hyne
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
                obtain ⟨a, haE, rfl⟩ := Finset.mem_image.1 hz
                have haA1 : a ∈ A1 := Finset.mem_of_mem_erase haE
                have haM : a ≠ (M : ZMod (2 * M)) := Finset.ne_of_mem_erase haE
                have ha0 : a ≠ 0 := by rintro rfl; exact hyne (by simp [map_zero])
                have hanot0 : bitEven (dvd_mul_right 2 M) a ≠ 0 := by
                  intro h0
                  have : a ∈ fiberEven (dvd_mul_right 2 M) A1 0 := Finset.mem_filter.2 ⟨haA1, h0⟩
                  rw [hfib0_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl; exact ha0 rfl; exact haM rfl
                have hcomp : bitEven (show 2 ∣ 2 ^ (v - 1) * (2 ^ m - 1) by rw [← hMeqv]; exact h2dvdM) (eqM (halfMap M a)) =
                    bitEven (dvd_mul_right 2 M) a := by
                  rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast, map_natCast]
                have hbv := congrArg ZMod.val hcomp
                rw [bitEven_val, bitEven_val] at hbv
                have hne0 : (bitEven (dvd_mul_right 2 M) a).val ≠ 0 := fun h0 => hanot0 ((ZMod.val_eq_zero _).1 h0)
                rw [bitEven_val] at hne0
                omega
              have h0Bh' : (0 : ZMod (2 ^ (v - 1) * (2 ^ m - 1))) ∈ Bh' :=
                Finset.mem_image.2 ⟨0, Finset.mem_image.2 ⟨0, Finset.mem_erase.2 ⟨hMne0.symm, h0A1⟩, map_zero _⟩, map_zero _⟩
              -- Under `e_half := ZMod.chineseRemainder ...`, the ONLY odd element of `Bh' + cB` is `(uB 0, tB 0)`!
              let e_half := ZMod.chineseRemainder (coprime_pow2_mersenne (v - 1) m (by omega))
              let e_full := ZMod.chineseRemainder (coprime_pow2_mersenne v m (by omega))
              let i0 : Fin (v - 1) := ⟨0, by omega⟩
              have he_half_mod2 : ∀ x : ZMod (2 ^ (v - 1) * (2 ^ m - 1)), (e_half x).1.val % 2 = x.val % 2 := fun x => by
                have h1 : (e_half x).1 = (x.val : ZMod (2 ^ (v - 1))) := congrArg Prod.fst (crt_val_pair _ x)
                rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
              have huniq_odd : ∀ y ∈ Bh', (y + cB).val % 2 = 1 → e_half (y + cB) = (uB i0, tB i0) := by
                intro y hy hyodd
                have hmem : e_half (y + cB) ∈ (Bh'.image (· + cB)).image e_half :=
                  Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)
                rw [hBh_img] at hmem
                have he1_odd : (e_half (y + cB)).1.val % 2 = 1 := (he_half_mod2 _).trans hyodd
                rcases Finset.mem_union.1 hmem with hB' | hU'
                · obtain ⟨b, _, hbe⟩ := Finset.mem_image.1 hB'
                  have : (e_half (y + cB)).1 = 0 := (congrArg Prod.fst hbe).symm
                  rw [this, ZMod.val_zero] at he1_odd; omega
                · obtain ⟨i, _, hie⟩ := Finset.mem_image.1 hU'
                  have hi0 : i = i0 := by
                    by_contra hne
                    have hi1 : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h => hne (Fin.ext h); omega
                    have hui := huB i
                    have hd1 : 2 ∣ 2 ^ (i.1 + 1) := dvd_pow_self 2 (by omega)
                    have hd2 : 2 ∣ 2 ^ i.1 := dvd_pow_self 2 (by omega)
                    have h0 : (uB i).val % 2 = 0 := by rw [← Nat.mod_mod_of_dvd _ hd1, hui]; exact Nat.mod_eq_zero_of_dvd hd2
                    have : (e_half (y + cB)).1 = uB i := (congrArg Prod.fst hie).symm
                    rw [this, h0] at he1_odd; omega
                  rw [← hie, hi0]
              -- Since `#(Bh'.erase 0) = n - 2 ≥ 2`, `cB` MUST be odd (otherwise ≥ 2 odd elements in `Bh' + cB`!),
              -- so `e_half (0 + cB) = (uB i0, tB i0)`!
              have h2dvd_Mh : 2 ∣ 2 ^ (v - 1) * (2 ^ m - 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
              have hval_add_mod2 : ∀ a b : ZMod (2 ^ (v - 1) * (2 ^ m - 1)), (a + b).val % 2 = (a.val + b.val) % 2 := fun a b => by
                have hb : bitEven h2dvd_Mh (a + b) = bitEven h2dvd_Mh a + bitEven h2dvd_Mh b := map_add _ a b
                have hadd2 : ∀ x y : ZMod 2, (x + y).val = (x.val + y.val) % 2 := by decide
                have hv := congrArg ZMod.val hb
                rw [hadd2, bitEven_val, bitEven_val, bitEven_val] at hv
                simpa [Nat.add_mod] using hv
              have hcB_odd : cB.val % 2 = 1 := by
                by_contra hnot
                have hcB_ev : cB.val % 2 = 0 := by omega
                have hcard_er : #(Bh'.erase 0) = n - 2 := by rw [Finset.card_erase_of_mem h0Bh', hBh'card]; omega
                obtain ⟨y₁, hy₁⟩ := Finset.card_pos.1 (by omega : 0 < #(Bh'.erase 0))
                obtain ⟨y₂, hy₂⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy₁]; omega : 0 < #((Bh'.erase 0).erase y₁))
                have hy₁B := Finset.mem_of_mem_erase hy₁
                have hy₂B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy₂)
                have hy₁0 := Finset.ne_of_mem_erase hy₁
                have hy₂0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy₂)
                have h12 : y₁ ≠ y₂ := (Finset.ne_of_mem_erase hy₂).symm
                have he1 := huniq_odd y₁ hy₁B (by have := hBh'_odd y₁ hy₁B hy₁0; rw [hval_add_mod2]; omega)
                have he2 := huniq_odd y₂ hy₂B (by have := hBh'_odd y₂ hy₂B hy₂0; rw [hval_add_mod2]; omega)
                have := add_right_cancel (e_half.injective (he1.trans he2.symm))
                exact h12 this
              have he_cB : e_half cB = (uB i0, tB i0) := by
                have h := huniq_odd 0 h0Bh' (by rw [zero_add]; exact hcB_odd)
                rwa [zero_add] at h
              let A1' := A1.image eqN
              have hA1'valid : IsValidMod A1' := isValidMod_ringEquivCongr h2Meq hA1valid
              let cLift : ZMod (2 ^ v * (2 ^ m - 1)) := (cB.val : ZMod (2 ^ v * (2 ^ m - 1)))
              let A2 := A1'.image (· + cLift)
              have hA2valid : IsValidMod A2 := isValidMod_translate cLift hA1'valid
              let π_half : ZMod (2 ^ v * (2 ^ m - 1)) →+* ZMod (2 ^ (v - 1) * (2 ^ m - 1)) :=
                ZMod.castHom (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega : v - 1 ≤ v)) _) _
              have hπ_eqM : ∀ a : ZMod (2 * M), π_half (eqN a) = eqM (halfMap M a) := fun a => by
                rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast, map_natCast]
              have hπ_cLift : π_half cLift = cB := by
                dsimp [cLift]; rw [map_natCast, ZMod.natCast_zmod_val]
              have hπ_e : ∀ x : ZMod (2 ^ v * (2 ^ m - 1)),
                  e_half (π_half x) = (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : v - 1 ≤ v)) (ZMod (2 ^ (v - 1))) (e_full x).1, (e_full x).2) := fun x => by
                have h1 := crt_val_pair (coprime_pow2_mersenne v m (by omega)) x
                have hπv : π_half x = (x.val : ZMod (2 ^ (v - 1) * (2 ^ m - 1))) := by
                  have := congrArg π_half (ZMod.natCast_zmod_val x); rw [map_natCast] at this; exact this.symm
                rw [hπv, map_natCast, h1]
                apply Prod.ext
                · rw [Prod.fst_natCast]; exact (map_natCast _ x.val).symm
                · rfl
              have hM_crt : e_full (eqN (M : ZMod (2 * M))) = (((2 ^ (v - 1) : ℕ) : ZMod (2 ^ v)), 0) := by
                rw [map_natCast, map_natCast]
                apply Prod.ext
                · rw [Prod.fst_natCast, hMeqv, ZMod.natCast_eq_natCast_iff']
                  have hodd_m : 2 ^ (v - 1) * (2 ^ m - 1) % 2 ^ v = 2 ^ (v - 1) % 2 ^ v := by
                    have h2v : 2 ^ v = 2 ^ (v - 1) * 2 := by rw [← pow_succ, show v - 1 + 1 = v by omega]
                    have hpos : 0 < 2 ^ (v - 1) := by positivity
                    rw [h2v, Nat.mul_mod_mul_left, hm_odd, mul_one, Nat.mod_eq_of_lt (by omega : 2 ^ (v - 1) < 2 ^ (v - 1) * 2)]
                  exact hodd_m
                · rw [Prod.snd_natCast, hMeqv, Nat.cast_mul, ZMod.natCast_self, mul_zero]
              let E1' := E1.image eqN
              have hπ_bij : Set.InjOn π_half (E1' : Set (ZMod (2 ^ v * (2 ^ m - 1)))) ∧ E1'.image π_half = Bh' := by
                constructor
                · intro x₁ hx₁ x₂ hx₂ hpeq
                  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 hx₁
                  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 hx₂
                  rw [hπ_eqM, hπ_eqM] at hpeq
                  exact congrArg eqN (hinj_mp ha₁ ha₂ (eqM.injective hpeq))
                · ext y; simp only [Finset.mem_image, Bh', B_half, E1']
                  constructor
                  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                    exact ⟨halfMap M a, ⟨a, ha, rfl⟩, (hπ_eqM a).symm⟩
                  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                    exact ⟨eqN a, ⟨a, ha, rfl⟩, hπ_eqM a⟩
              have hex_lift : ∀ z ∈ (Bh'.image (· + cB)).image e_half,
                  ∃ x ∈ E1', e_half (π_half (x + cLift)) = z := by
                intro z hz
                obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.1 hz
                obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw1
                rw [← hπ_bij.2] at hy
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
                exact ⟨x, hx, by rw [map_add, hπ_cLift]⟩
              have h0_lift : ∀ i : Fin (v - 1), ∃ x ∈ E1', e_half (π_half (x + cLift)) = (uB i, tB i) := fun i =>
                hex_lift (uB i, tB i) (hBh_img.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
              have hb_lift : ∀ b ∈ B_core, ∃ x ∈ E1', e_half (π_half (x + cLift)) = (0, b) := fun b hb =>
                hex_lift (0, b) (hBh_img.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
              let x_sing (i : Fin (v - 1)) : ZMod (2 ^ v * (2 ^ m - 1)) := (h0_lift i).choose
              have hx_sing_mem (i : Fin (v - 1)) : x_sing i ∈ E1' := (h0_lift i).choose_spec.1
              have hx_sing_eq (i : Fin (v - 1)) : e_half (π_half (x_sing i + cLift)) = (uB i, tB i) := (h0_lift i).choose_spec.2
              have hx_sing0 : x_sing i0 = 0 := by
                have h0E1' : (0 : ZMod (2 ^ v * (2 ^ m - 1))) ∈ E1' :=
                  Finset.mem_image.2 ⟨0, Finset.mem_erase.2 ⟨hMne0.symm, h0A1⟩, map_zero eqN⟩
                have h1 : π_half (x_sing i0) = 0 := by
                  have h := hx_sing_eq i0
                  rw [map_add, hπ_cLift] at h
                  have h2 := e_half.injective (h.trans he_cB.symm)
                  have : π_half (x_sing i0) + cB = 0 + cB := by rwa [zero_add]
                  exact add_right_cancel this
                exact hπ_bij.1 (hx_sing_mem i0) h0E1' (h1.trans (map_zero _).symm)
              let u_lift (i : Fin (v - 1)) : ZMod (2 ^ v) := (e_full (x_sing i + cLift)).1
              have ht_lift (i : Fin (v - 1)) : (e_full (x_sing i + cLift)).2 = tB i := by
                have := congrArg Prod.snd ((hπ_e _).symm.trans (hx_sing_eq i)); exact this
              have hu_lift_val : ∀ i : Fin (v - 1), (u_lift i).val % 2 ^ (i.1 + 1) = 2 ^ i.1 := by
                intro i
                have h1 := congrArg Prod.fst ((hπ_e _).symm.trans (hx_sing_eq i))
                dsimp only at h1
                have hcast_val : (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : v - 1 ≤ v)) (ZMod (2 ^ (v - 1))) (u_lift i)).val =
                    (u_lift i).val % 2 ^ (v - 1) := by
                  have := congrArg (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : v - 1 ≤ v)) (ZMod (2 ^ (v - 1)))) (ZMod.natCast_zmod_val (u_lift i))
                  rw [map_natCast] at this; rw [← this, ZMod.val_natCast]
                have hmod : (u_lift i).val % 2 ^ (v - 1) = (uB i).val := hcast_val.symm.trans (congrArg ZMod.val h1)
                have hdvd : 2 ^ (i.1 + 1) ∣ 2 ^ (v - 1) := Nat.pow_dvd_pow 2 (by omega)
                rw [← Nat.mod_mod_of_dvd _ hdvd, hmod]; exact huB i
              have hcore_bit : ∀ b (hb : b ∈ B_core),
                  ∃ r : ZMod 2, (e_full ((hb_lift b hb).choose + cLift)).1 = ((2 ^ (v - 1) * r.val : ℕ) : ZMod (2 ^ v)) := by
                intro b hb
                let x := (hb_lift b hb).choose
                have h1 := congrArg Prod.fst ((hπ_e (x + cLift)).symm.trans (hb_lift b hb).choose_spec.2)
                dsimp only at h1
                have hdiv : 2 ^ (v - 1) ∣ (e_full (x + cLift)).1.val := by
                  have := congrArg (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : v - 1 ≤ v)) (ZMod (2 ^ (v - 1))))
                    (ZMod.natCast_zmod_val (e_full (x + cLift)).1)
                  rw [map_natCast] at this
                  exact (ZMod.natCast_eq_zero_iff _ _).1 (this.trans h1)
                exact zmod_pow2_top_bit (by omega) _ hdiv
              let ε : ZMod (2 ^ m - 1) → ZMod 2 := fun b =>
                if hb : b ∈ B_core then (hcore_bit b hb).choose else 0
              have hcore_e : ∀ b (hb : b ∈ B_core),
                  e_full ((hb_lift b hb).choose + cLift) = (((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)), b) := by
                intro b hb
                apply Prod.ext
                · dsimp only [ε]; rw [dif_pos hb]; exact (hcore_bit b hb).choose_spec
                · have h2 : (e_full ((hb_lift b hb).choose + cLift)).2 = b :=
                    congrArg Prod.snd ((hπ_e _).symm.trans (hb_lift b hb).choose_spec.2)
                  exact h2
              have hA1'_eq : A1' = insert (eqN (M : ZMod (2 * M))) E1' := by
                dsimp [A1', E1', E1]
                rw [← Finset.image_insert, Finset.insert_erase hMA1]
              have hA2_img : A2.image e_full =
                  (B_core.image fun b => (((2 ^ (v - 1) * (ε b).val : ℕ) : ZMod (2 ^ v)), b)) ∪
                  ((Finset.univ.filter fun i : Fin (v - 1) => 1 ≤ i.1).image fun i => (u_lift i, tB i)) ∪
                  {(u_lift i0, tB i0), (u_lift i0 + ((2 ^ (v - 1) : ℕ) : ZMod (2 ^ v)), tB i0)} := by
                ext z; constructor
                · intro hz
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
                  rw [hA1'_eq] at hx
                  rcases Finset.mem_insert.1 hx with rfl | hxE
                  · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_))
                    rw [map_add, hM_crt]
                    have hcLift_eq : e_full cLift = (u_lift i0, tB i0) := by
                      have h0 : x_sing i0 + cLift = cLift := by rw [hx_sing0, zero_add]
                      ext
                      · dsimp [u_lift]; rw [h0]
                      · rw [← ht_lift i0, h0]
                    rw [hcLift_eq]; ext <;> simp [add_comm]
                  · have hmem : e_half (π_half (x + cLift)) ∈ (Bh'.image (· + cB)).image e_half := by
                      rw [map_add, hπ_cLift]
                      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hπ_bij.2 ▸ Finset.mem_image_of_mem _ hxE))
                    rw [hBh_img] at hmem
                    rcases Finset.mem_union.1 hmem with hB' | hU'
                    · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hB'
                      have hxeq : x = (hb_lift b hb).choose := by
                        have h1 : π_half (x + cLift) = π_half ((hb_lift b hb).choose + cLift) :=
                          e_half.injective (hbe.symm.trans (hb_lift b hb).choose_spec.2.symm)
                        rw [map_add, map_add] at h1
                        exact hπ_bij.1 hxE (hb_lift b hb).choose_spec.1 (add_right_cancel h1)
                      rw [hxeq, hcore_e b hb]
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
                    · obtain ⟨i, _, hie⟩ := Finset.mem_image.1 hU'
                      have hxeq : x = x_sing i := by
                        have h1 : π_half (x + cLift) = π_half (x_sing i + cLift) :=
                          e_half.injective (hie.symm.trans (hx_sing_eq i).symm)
                        rw [map_add, map_add] at h1
                        exact hπ_bij.1 hxE (hx_sing_mem i) (add_right_cancel h1)
                      have hfeq : e_full (x + cLift) = (u_lift i, tB i) := by
                        rw [hxeq]; exact Prod.ext rfl (ht_lift i)
                      rw [hfeq]
                      by_cases hi0 : i = i0
                      · subst hi0; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                      · have hi1 : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h); omega
                        exact Finset.mem_union_left _ (Finset.mem_union_right _
                          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩)))
                · intro hz
                  rcases Finset.mem_union.1 hz with hzCS | hzA
                  · rcases Finset.mem_union.1 hzCS with hzC | hzS
                    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hzC
                      refine Finset.mem_image.2 ⟨(hb_lift b hb).choose + cLift,
                        Finset.mem_image_of_mem _ (hA1'_eq ▸ Finset.mem_insert_of_mem (hb_lift b hb).choose_spec.1),
                        hcore_e b hb⟩
                    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hzS
                      refine Finset.mem_image.2 ⟨x_sing i + cLift,
                        Finset.mem_image_of_mem _ (hA1'_eq ▸ Finset.mem_insert_of_mem (hx_sing_mem i)),
                        Prod.ext rfl (ht_lift i)⟩
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
                    rcases hzA with rfl | rfl
                    · refine Finset.mem_image.2 ⟨x_sing i0 + cLift,
                        Finset.mem_image_of_mem _ (hA1'_eq ▸ Finset.mem_insert_of_mem (hx_sing_mem i0)),
                        Prod.ext rfl (ht_lift i0)⟩
                    · refine Finset.mem_image.2 ⟨eqN (M : ZMod (2 * M)) + cLift,
                        Finset.mem_image_of_mem _ (hA1'_eq ▸ Finset.mem_insert_self _ _), ?_⟩
                      rw [map_add, hM_crt]
                      have hcLift_eq : e_full cLift = (u_lift i0, tB i0) := by
                        have h0 : x_sing i0 + cLift = cLift := by rw [hx_sing0, zero_add]
                        ext
                        · dsimp [u_lift]; rw [h0]
                        · rw [← ht_lift i0, h0]
                      rw [hcLift_eq]; ext <;> simp [add_comm]
              exact bal_even_anti_crt_contra (MLG_upto_mono (by omega) hMLG_sub2) hv2 hm2 hnot22
                hA2valid B_core hBccard hBc0 hBcvalid ε u_lift tB hu_lift_val hA2_img
      · -- Subcase 2a: `M` is odd -> `odd_projection_anti` + `odd_half_anti_of_K3_eq`!
        obtain ⟨C, label, hCsz, h0C, hCval, hl0, hl1, hedge, hdeg⟩ :=
          odd_projection_anti M hModd A1 h0A1 hMA1 hA1valid hA1bal
        have hC2 : 2 ≤ #C := by omega
        have hge := odd_half_anti_of_K3_eq (nmax := nmax - 1)
          (fun n' N' hn' => hodd n' N' (by omega)) hK3_sub1
          M hModd C label (by omega) hC2 h0C hCval hl0 hl1 hedge hdeg
        have : 2 ^ n = 2 * 2 ^ (#C + 1) := by rw [← pow_succ', show #C + 1 + 1 = n by omega]
        omega

/-- **Balanced Even Moduli `R1.H2` under `MLG_upto nmax` (Wrapper around `bal_even_of_components`):** -/
theorem bal_even_of_MLG_upto {nmax : ℕ} (hMLG : MLG_upto nmax) :
    ∀ N : ℕ, 0 < N → N % 2 = 0 → ∀ (n : ℕ) (A : Finset (ZMod N)),
      n ≤ nmax → #A = n → IsValidMod A →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) → 2 ^ n ≤ N :=
  bal_even_of_components (MLG_upto_mono (by omega) hMLG)
    (fun m hm5 hmn B hBm h0B hB => tight_odd_K3_eq_S2_upto (MLG_upto_mono (by omega) hMLG) hm5 hBm h0B hB)
    (odd_of_MLG_upto hMLG) (bal_no_anti_of_MLG_upto hMLG)

lemma sum_fin_pow2 (v : ℕ) : (∑ i : Fin v, 2 ^ i.1) = 2 ^ v - 1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
    rw [pow_succ]; omega

/-- **Singleton Binary-Split Lemma (`R1.H3`):**
For any `v ≥ 1` and any length `L` with `v ≤ L ≤ 2^v - 1`, there exist multiplicities
`c : Fin v → ℕ` with `∑ i, c i = L` and `∑ i, c i * 2^i = 2^v - 1`! -/
lemma singleton_split_len (v : ℕ) :
    ∀ L : ℕ, v ≤ L → L ≤ 2 ^ v - 1 →
      ∃ c : Fin v → ℕ, (∑ i : Fin v, c i) = L ∧ (∑ i : Fin v, c i * 2 ^ i.1) = 2 ^ v - 1 := by
  classical
  intro L hLv hLmax
  obtain ⟨k, rfl⟩ : ∃ k, L = v + k := ⟨L - v, by omega⟩
  induction k with
  | zero =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    simp only [one_mul]; exact sum_fin_pow2 v
  | succ k ih =>
    obtain ⟨c, hc_sum, hc_wt⟩ := ih (by omega) (by omega)
    have hex_i : ∃ i₀ : Fin v, 1 ≤ i₀.1 ∧ 1 ≤ c i₀ := by
      by_contra hno
      push Not at hno
      have hle : ∑ i : Fin v, c i * 2 ^ i.1 ≤ ∑ i : Fin v, c i := by
        apply Finset.sum_le_sum; intro i _
        by_cases hi0 : i.1 = 0
        · rw [hi0, pow_zero, mul_one]
        · have : c i = 0 := by have := hno i (by omega); omega
          rw [this, zero_mul]
      omega
    obtain ⟨i₀, hi₀1, hci₀⟩ := hex_i
    let i_prev : Fin v := ⟨i₀.1 - 1, by omega⟩
    have hne : i_prev ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp [i_prev] at this; omega
    let c' : Fin v → ℕ := fun i =>
      if i = i₀ then c i₀ - 1 else if i = i_prev then c i_prev + 2 else c i
    refine ⟨c', ?_, ?_⟩
    · have hsum : ∑ i : Fin v, c' i + 1 = ∑ i : Fin v, c i + 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hpmem : i_prev ∈ (Finset.univ : Finset (Fin v)).erase i₀ :=
          Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hpmem, ← Finset.add_sum_erase _ _ hpmem]
        have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin v)).erase i₀).erase i_prev, c' i =
            ∑ i ∈ ((Finset.univ : Finset (Fin v)).erase i₀).erase i_prev, c i :=
          Finset.sum_congr rfl fun i hi => by
            have h1 := Finset.ne_of_mem_erase hi
            have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [c', h1, h2]
        rw [hrest]; simp only [c', if_neg hne, if_pos rfl, if_true]; omega
      omega
    · rw [← hc_wt]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hpmem : i_prev ∈ (Finset.univ : Finset (Fin v)).erase i₀ :=
        Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hpmem, ← Finset.add_sum_erase _ _ hpmem]
      have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin v)).erase i₀).erase i_prev, c' i * 2 ^ i.1 =
          ∑ i ∈ ((Finset.univ : Finset (Fin v)).erase i₀).erase i_prev, c i * 2 ^ i.1 :=
        Finset.sum_congr rfl fun i hi => by
          have h1 := Finset.ne_of_mem_erase hi
          have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [c', h1, h2]
      rw [hrest]; simp only [c', if_neg hne, if_pos rfl, if_true]
      have h2pow : 2 ^ i₀.1 = 2 * 2 ^ i_prev.1 := by
        dsimp [i_prev]; rw [← pow_succ', show i₀.1 - 1 + 1 = i₀.1 by omega]
      rw [h2pow]
      have : (c i₀ - 1) * (2 * 2 ^ i_prev.1) + (c i_prev + 2) * 2 ^ i_prev.1 =
          c i₀ * (2 * 2 ^ i_prev.1) + c i_prev * 2 ^ i_prev.1 := by
        zify [hci₀]; ring
      omega

/-- **The Cap `R1.H3` from `MLG_upto (nmax - 2)` + `K_3 = S_2` up to `nmax - 1` + Odd + Balanced-No-Anti at `nmax`:** -/
theorem cap_of_components {nmax : ℕ}
    (hMLG_sub2 : MLG_upto (nmax - 2))
    (hK3_sub1 : ∀ m : ℕ, 5 ≤ m → m ≤ nmax - 1 → ∀ B : Finset (ZMod (2 ^ m - 1)),
      #B = m → (0 : ZMod (2 ^ m - 1)) ∈ B → IsValidMod B → #(K B 3) = #(S B 2))
    (hodd : ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1)
    (hbal0 : ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      #A ≤ nmax → 4 ≤ #A → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M) :
    ∀ n v : ℕ, n ≤ nmax → v < n → n < 2 ^ v →
      ∀ A : Finset (ZMod (2 ^ n - 2 ^ v)), #A = n → ¬ IsValidMod A := by
  classical
  intro n v hnmax hvn hnv A hcard hvalid
  have hv2 : 2 ≤ v := by
    by_contra hlt
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> norm_num at hnv <;> omega
  let m := n - v
  have hm1 : 1 ≤ m := by omega
  have hmv : m + v = n := by omega
  have hNeq : 2 ^ n - 2 ^ v = 2 ^ v * (2 ^ m - 1) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2 : 2 ^ n = 2 ^ v * 2 ^ m := by rw [← pow_add]; congr 1; omega
    have hle : 2 ^ v ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [h2] at hle ⊢
    zify [h1, hle]; ring
  -- Subcase `m = 1`: `2^n - 2^v = 2^v`, `#A = v + 1`, killed by `pack_even_small`!
  by_cases hm_one : m = 1
  · have h2M : 2 ^ n - 2 ^ v = 2 * 2 ^ (v - 1) := by
      rw [hNeq, hm_one]; norm_num; rw [← pow_succ', show v - 1 + 1 = v by omega]
    let eq2M := ZMod.ringEquivCongr h2M
    let A1 := A.image eq2M
    have hA1card : #A1 = v + 1 := by rw [Finset.card_image_of_injective _ eq2M.injective, hcard]; omega
    have hA1valid : IsValidMod A1 := isValidMod_ringEquivCongr h2M hvalid
    obtain ⟨c, h0, hnorm⟩ := normalized_even (2 ^ (v - 1)) (by positivity) A1 (Finset.card_pos.1 (by omega))
    have hpack := pack_even_small (2 ^ (v - 1)) (by positivity) (A1.image (· + c)) h0
      (by rw [Finset.card_image_of_injective _ (add_left_injective c), hA1card]; omega)
      (isValidMod_translate c hA1valid) hnorm
    rw [Finset.card_image_of_injective _ (add_left_injective c), hA1card] at hpack
    have h2v : 2 * 2 ^ (v - 1) = 2 ^ v := by rw [← pow_succ', show v - 1 + 1 = v by omega]
    have hsub1 : v + 1 - 1 = v := by omega
    rw [hsub1, h2v] at hpack; omega
  · -- Main case `m ≥ 2`!
    have hm2 : 2 ≤ m := by omega
    let eqN := ZMod.ringEquivCongr hNeq
    let A1 := A.image eqN
    have hA1card : #A1 = m + v := by rw [Finset.card_image_of_injective _ eqN.injective, hcard]; omega
    have hA1valid : IsValidMod A1 := isValidMod_ringEquivCongr hNeq hvalid
    have h2all : ∀ n' N' : ℕ, n' ≤ nmax → 0 < N' → N' ≤ 2 ^ v * (2 ^ m - 1) → N' % 2 = 0 →
        ∀ X : Finset (ZMod N'), #X = n' → IsValidMod X →
        2 ≤ #(X.filter fun a => a.val % 2 = 0) → 2 ≤ #(X.filter fun a => a.val % 2 = 1) → 2 ^ n' ≤ N' :=
      fun n' N' hn' hN'p _ hN'ev X hXc hXv hXe hXo =>
        bal_even_of_components hMLG_sub2 hK3_sub1 hodd hbal0 N' hN'p hN'ev n' X hn' hXc hXv hXe hXo
    obtain ⟨c_tr, B, u, t, hBcard, hB0, hBvalid, hu_val, hP_eq⟩ :=
      singleton_chain_crt hm1 hodd v (by omega) h2all A1 hA1card hA1valid
    have : NeZero (2 ^ v) := ⟨by positivity⟩
    have hm_pos : 0 < 2 ^ m - 1 := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hm1; omega
    have : NeZero (2 ^ m - 1) := ⟨by omega⟩
    let A2 := A1.image (· + c_tr)
    have hA2valid : IsValidMod A2 := isValidMod_translate c_tr hA1valid
    let e := ZMod.chineseRemainder (coprime_pow2_mersenne v m hm1)
    let fC : ZMod (2 ^ m - 1) → ZMod (2 ^ v) × ZMod (2 ^ m - 1) := fun b => (0, b)
    let fS : Fin v → ZMod (2 ^ v) × ZMod (2 ^ m - 1) := fun i => (u i, t i)
    let P_core := B.image fC
    let P_sing := Finset.univ.image fS
    let P := P_core ∪ P_sing
    have hPdef : P = A2.image e := hP_eq.symm
    have hfC_inj : Function.Injective fC := fun _ _ h => congrArg Prod.snd h
    have hfS_inj : Function.Injective fS := by
      intro i j hij
      have huij : u i = u j := congrArg Prod.fst hij
      by_contra hne
      have hneq : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
      · have hd1 : 2 ^ (i.1 + 1) ∣ 2 ^ j.1 := Nat.pow_dvd_pow 2 (by omega)
        have hd2 : 2 ^ (i.1 + 1) ∣ 2 ^ (j.1 + 1) := Nat.pow_dvd_pow 2 (by omega)
        have h0 : (u j).val % 2 ^ (i.1 + 1) = 0 := by rw [← Nat.mod_mod_of_dvd _ hd2, hu_val j]; exact Nat.mod_eq_zero_of_dvd hd1
        have := hu_val i; rw [huij, h0] at this; have : 0 < 2 ^ i.1 := by positivity
        omega
      · have hd1 : 2 ^ (j.1 + 1) ∣ 2 ^ i.1 := Nat.pow_dvd_pow 2 (by omega)
        have hd2 : 2 ^ (j.1 + 1) ∣ 2 ^ (i.1 + 1) := Nat.pow_dvd_pow 2 (by omega)
        have h0 : (u i).val % 2 ^ (j.1 + 1) = 0 := by rw [← Nat.mod_mod_of_dvd _ hd2, hu_val i]; exact Nat.mod_eq_zero_of_dvd hd1
        have := hu_val j; rw [← huij, h0] at this; have : 0 < 2 ^ j.1 := by positivity
        omega
    have hdisj : Disjoint P_core P_sing := by
      refine Finset.disjoint_left.2 fun x hC hS => ?_
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hS
      have h0 : u i = 0 := congrArg Prod.fst hi
      have := hu_val i; rw [h0, ZMod.val_zero, Nat.zero_mod] at this
      have : 0 < 2 ^ i.1 := by positivity
      omega
    have hPcard : #P = m + v := by
      dsimp [P]; rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfC_inj,
        Finset.card_image_of_injective _ hfS_inj, hBcard, Finset.card_fin]
    have hP_sum1 : ∑ x ∈ P, x.1 = ∑ i : Fin v, u i := by
      dsimp [P]; rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
        Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
      simp [fC, fS]
    have hP_sum2 : ∑ x ∈ P, x.2 = (∑ b ∈ B, b) + ∑ i : Fin v, t i := by
      dsimp [P]; rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
        Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
    have hcontra_pair : ∀ (wC : ZMod (2 ^ m - 1) → ℕ) (wS : Fin v → ℕ),
        (∑ b ∈ B, wC b) + (∑ i : Fin v, wS i) = m + v →
        (∑ i : Fin v, (wS i : ZMod (2 ^ v)) * u i) = ∑ i : Fin v, u i →
        (∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * b) + (∑ i : Fin v, (wS i : ZMod (2 ^ m - 1)) * t i) =
          (∑ b ∈ B, b) + ∑ i : Fin v, t i →
        ((∃ b ∈ B, wC b ≠ 1) ∨ (∃ i : Fin v, wS i ≠ 1)) → False := by
      intro wC wS htot hs1 hs2 hdiff
      let w : ZMod (2 ^ v) × ZMod (2 ^ m - 1) → ℕ := fun x =>
        if x ∈ P_core then wC x.2
        else if h : ∃ i : Fin v, fS i = x then wS h.choose
        else 0
      have hwC : ∀ b ∈ B, w (fC b) = wC b := fun b hb => by
        dsimp only [w]; rw [if_pos (Finset.mem_image_of_mem _ hb)]
      have hwS : ∀ i : Fin v, w (fS i) = wS i := fun i => by
        have hnotC : fS i ∉ P_core := Finset.disjoint_right.1 hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hex : ∃ j : Fin v, fS j = fS i := ⟨i, rfl⟩
        dsimp only [w]; rw [if_neg hnotC, dif_pos hex]
        exact congrArg wS (hfS_inj hex.choose_spec)
      have hcnt : ∑ x ∈ P, w x = #P := by
        dsimp [P]; rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
          Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
        have h1 : ∑ b ∈ B, w (fC b) = ∑ b ∈ B, wC b := Finset.sum_congr rfl hwC
        have h2 : ∑ i : Fin v, w (fS i) = ∑ i : Fin v, wS i := Finset.sum_congr rfl fun i _ => hwS i
        rw [h1, h2, hPcard]; exact htot
      have hsum1 : ∑ x ∈ P, (w x : ZMod (2 ^ v)) * x.1 = ∑ x ∈ P, x.1 := by
        dsimp [P]; rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
          Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
        have h1 : ∑ b ∈ B, (w (fC b) : ZMod (2 ^ v)) * (fC b).1 = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [fC]
        have h2 : ∑ i : Fin v, (w (fS i) : ZMod (2 ^ v)) * (fS i).1 = ∑ i : Fin v, (wS i : ZMod (2 ^ v)) * u i :=
          Finset.sum_congr rfl fun i _ => by rw [hwS i]
        rw [h1, h2, zero_add, hP_sum1]; exact hs1
      have hsum2 : ∑ x ∈ P, (w x : ZMod (2 ^ m - 1)) * x.2 = ∑ x ∈ P, x.2 := by
        dsimp [P]; rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hfC_inj h),
          Finset.sum_image (fun _ _ _ _ h => hfS_inj h)]
        have h1 : ∑ b ∈ B, (w (fC b) : ZMod (2 ^ m - 1)) * (fC b).2 = ∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * b :=
          Finset.sum_congr rfl fun b hb => by rw [hwC b hb]
        have h2 : ∑ i : Fin v, (w (fS i) : ZMod (2 ^ m - 1)) * (fS i).2 = ∑ i : Fin v, (wS i : ZMod (2 ^ m - 1)) * t i :=
          Finset.sum_congr rfl fun i _ => by rw [hwS i]
        rw [h1, h2, hP_sum2]; exact hs2
      rcases hdiff with ⟨b₀, hb₀, hne⟩ | ⟨i₀, hne⟩
      · exact isValidMod_crt_contra hm1 hA2valid w P hPdef hcnt hsum1 hsum2 (fC b₀)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb₀)) (by rw [hwC b₀ hb₀]; exact hne)
      · exact isValidMod_crt_contra hm1 hA2valid w P hPdef hcnt hsum1 hsum2 (fS i₀)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))) (by rw [hwS i₀]; exact hne)
    -- **Step 1 (`2 * u i = u (i + 1)` for all `i < v - 1`):**
    have h2u_eq : ∀ (i : ℕ) (hi : i + 1 < v), 2 * u ⟨i, by omega⟩ = u ⟨i + 1, hi⟩ := by
      intro i hi
      let ii : Fin v := ⟨i, by omega⟩
      let ii1 : Fin v := ⟨i + 1, hi⟩
      have h2u_mod : (2 * u ii).val % 2 ^ (i + 2) = 2 ^ (i + 1) := by
        have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [mul_comm, ← pow_succ, show v - 1 + 1 = v by omega]
        have hval_2u : (2 * u ii).val = (2 * (u ii).val) % 2 ^ v := by
          rw [show (2 : ZMod (2 ^ v)) * u ii = ((2 * (u ii).val : ℕ) : ZMod (2 ^ v)) by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val], ZMod.val_natCast]
        have hdvd : 2 ^ (i + 2) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
        rw [hval_2u, Nat.mod_mod_of_dvd _ hdvd,
          show 2 ^ (i + 2) = 2 * 2 ^ (i + 1) by rw [pow_succ, mul_comm],
          Nat.mul_mod_mul_left, hu_val ii, pow_succ, mul_comm]
      have h2u_div : 2 ^ (i + 1) ∣ (2 * u ii).val := by
        have hdvd : 2 ^ (i + 1) ∣ 2 ^ (i + 2) := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd _ hdvd, h2u_mod, Nat.mod_self])
      obtain ⟨I_rep, hIrange, hIdiv⟩ := dyadic_repr_mod le_rfl u hu_val (i + 1) v (by omega) le_rfl (2 * u ii) h2u_div
      have h2u_sum : 2 * u ii = ∑ k ∈ I_rep, u k := by
        have h0 := Nat.eq_zero_of_dvd_of_lt hIdiv (ZMod.val_lt _)
        exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)
      have hii_not : ii ∉ I_rep := fun h => by have := (hIrange ii h).1; dsimp [ii] at this; omega
      have hii1_mem : ii1 ∈ I_rep := by
        by_contra hnot
        have hd1 : 2 ^ (i + 2) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
        let π := ZMod.castHom hd1 (ZMod (2 ^ (i + 2)))
        have hπ_sum : π (∑ k ∈ I_rep, u k) = 0 := by
          rw [map_sum]; apply Finset.sum_eq_zero; intro k hk
          have hk1 := (hIrange k hk).1
          have hkne : k ≠ ii1 := fun h => hnot (h ▸ hk)
          have hk2 : i + 2 ≤ k.1 := by have : k.1 ≠ i + 1 := fun h => hkne (Fin.ext h); omega
          have h0 : (u k).val % 2 ^ (i + 2) = 0 := by
            rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : i + 2 ≤ k.1 + 1)), hu_val k]
            exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk2)
          have hcast : π (u k) = ((u k).val : ZMod (2 ^ (i + 2))) := by
            have := congrArg π (ZMod.natCast_zmod_val (u k)); rw [map_natCast] at this; exact this.symm
          rw [hcast, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
        have hπ_lhs : π (2 * u ii) = 0 := by rw [h2u_sum]; exact hπ_sum
        have hcast : ((2 * u ii).val : ZMod (2 ^ (i + 2))) = 0 := by
          have := congrArg π (ZMod.natCast_zmod_val (2 * u ii)); rw [map_natCast] at this; exact this.trans hπ_lhs
        have h0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hcast)
        have : 0 < 2 ^ (i + 1) := by positivity
        omega
      -- If `#I_rep ≥ 2`, replace `I_rep` by `2` copies of `ii` and fill `m + (#I_rep - 2) ≥ m` core slots!
      have hIcard1 : #I_rep = 1 := by
        have hpos : 1 ≤ #I_rep := Finset.card_pos.2 ⟨ii1, hii1_mem⟩
        by_contra hne1
        have h2le : 2 ≤ #I_rep := by omega
        let wS : Fin v → ℕ := fun k => (if k ∈ I_rep then 0 else 1) + (if k = ii then 2 else 0)
        have hleI : #I_rep ≤ v := by have := Finset.card_le_univ I_rep; rwa [Fintype.card_fin] at this
        have hwS_sum : ∑ k : Fin v, wS k = v - #I_rep + 2 := by
          simp only [wS, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have h1 : ∑ k : Fin v, (if k ∈ I_rep then 0 else 1 : ℕ) = #(Finset.univ \ I_rep) := by
            have heq : ∑ k : Fin v, (if k ∈ I_rep then 0 else 1 : ℕ) =
                ∑ k : Fin v, (if k ∉ I_rep then 1 else 0 : ℕ) :=
              Finset.sum_congr rfl fun k _ => by by_cases h : k ∈ I_rep <;> simp [h]
            rw [heq, ← Finset.sum_filter]
            have : (Finset.univ : Finset (Fin v)).filter (· ∉ I_rep) = Finset.univ \ I_rep := by ext k; simp
            rw [this]; simp
          have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_rep)
          rw [Finset.card_univ, Fintype.card_fin] at hsd
          rw [h1]; omega
        have hwS_u : ∑ k : Fin v, (wS k : ZMod (2 ^ v)) * u k = ∑ k : Fin v, u k := by
          simp only [wS, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
            Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have h1 : ∑ k : Fin v, (if k ∈ I_rep then (0 : ZMod (2 ^ v)) else u k) =
              (∑ k : Fin v, u k) - ∑ k ∈ I_rep, u k := by
            rw [← Finset.sum_sdiff (Finset.subset_univ I_rep)]
            have hA' : ∑ k ∈ Finset.univ \ I_rep, (if k ∈ I_rep then (0 : ZMod (2 ^ v)) else u k) =
                ∑ k ∈ Finset.univ \ I_rep, u k := Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_sdiff.1 hk).2
            have hB' : ∑ k ∈ I_rep, (if k ∈ I_rep then (0 : ZMod (2 ^ v)) else u k) = 0 :=
              Finset.sum_eq_zero fun k hk => if_pos hk
            rw [hA', hB', add_zero, ← Finset.sum_sdiff (Finset.subset_univ I_rep) (f := u)]; ring
          rw [h1, ← h2u_sum]; ring
        let target2 : ZMod (2 ^ m - 1) :=
          (∑ b ∈ B, b) + (∑ k : Fin v, t k) - ∑ k : Fin v, (wS k : ZMod (2 ^ m - 1)) * t k
        have hfull := tight_odd_full_of_MLG_upto (MLG_upto_mono (by omega) hMLG_sub2) hm2 hBcard hB0 hBvalid target2
        obtain ⟨μ, hμc, hμs⟩ := (mem_S_iff B m target2).1 hfull
        let pad := #I_rep - 2
        let wC : ZMod (2 ^ m - 1) → ℕ := fun b => μ b + if b = 0 then pad else 0
        have hwC_sum : ∑ b ∈ B, wC b = m + pad := by
          simp only [wC, Finset.sum_add_distrib, Finset.sum_ite_eq', hB0, if_true, hμc]
        refine hcontra_pair wC wS (by dsimp [pad] at hwC_sum; omega) hwS_u ?_
          (Or.inr ⟨ii, by simp [wS, hii_not]⟩)
        simp only [wC, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', hB0, if_true, mul_zero, add_zero, hμs]
        dsimp [target2]; ring
      have hIeq : I_rep = {ii1} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hii1_mem, fun k hk => by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hIcard1
          rw [hz] at hk hii1_mem; simp at hk hii1_mem; exact hk.trans hii1_mem.symm⟩
      rw [h2u_sum, hIeq, Finset.sum_singleton]
    -- **Step 2 (`2 * t i - t (i + 1)` is constant across all `i < v - 1`):**
    let pB : ZMod (2 ^ m - 1) := ∑ b ∈ B, b
    have hmiss : ∀ (i : ℕ) (hi : i + 1 < v),
        pB - (2 * t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩) ∉ S B (m - 1) := by
      intro i hi hmem
      let ii : Fin v := ⟨i, by omega⟩
      let ii1 : Fin v := ⟨i + 1, hi⟩
      have hne : ii ≠ ii1 := fun h => by have := congrArg Fin.val h; dsimp [ii, ii1] at this; omega
      obtain ⟨μ, hμc, hμs⟩ := (mem_S_iff B (m - 1) _).1 hmem
      let wS : Fin v → ℕ := fun k => (if k = ii1 then 0 else 1) + (if k = ii then 2 else 0)
      have hwS_sum : ∑ k : Fin v, wS k = v + 1 := by
        simp only [wS, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have h1 : ∑ k : Fin v, (if k = ii1 then 0 else 1 : ℕ) = v - 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ii1), if_pos rfl, zero_add]
          have : ∑ k ∈ Finset.univ.erase ii1, (if k = ii1 then 0 else 1 : ℕ) = #(Finset.univ.erase ii1) := by
            rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ ii1), Finset.card_fin]
        omega
      have hwS_u : ∑ k : Fin v, (wS k : ZMod (2 ^ v)) * u k = ∑ k : Fin v, u k := by
        simp only [wS, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
          Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have h1 : ∑ k : Fin v, (if k = ii1 then (0 : ZMod (2 ^ v)) else u k) = (∑ k : Fin v, u k) - u ii1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ii1), if_pos rfl, zero_add,
            ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ ii1)]
          have : ∑ k ∈ Finset.univ.erase ii1, (if k = ii1 then (0 : ZMod (2 ^ v)) else u k) =
              ∑ k ∈ Finset.univ.erase ii1, u k := Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
          rw [this]; ring
        rw [h1, ← h2u_eq i hi]; ring
      have hwS_t : ∑ k : Fin v, (wS k : ZMod (2 ^ m - 1)) * t k = (∑ k : Fin v, t k) - t ii1 + 2 * t ii := by
        simp only [wS, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
          Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have h1 : ∑ k : Fin v, (if k = ii1 then (0 : ZMod (2 ^ m - 1)) else t k) = (∑ k : Fin v, t k) - t ii1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ii1), if_pos rfl, zero_add,
            ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ ii1)]
          have : ∑ k ∈ Finset.univ.erase ii1, (if k = ii1 then (0 : ZMod (2 ^ m - 1)) else t k) =
              ∑ k ∈ Finset.univ.erase ii1, t k := Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
          rw [this]; ring
        rw [h1]
      refine hcontra_pair μ wS (by omega) hwS_u ?_ (Or.inr ⟨ii, by simp [wS, hne]⟩)
      rw [hμs, hwS_t]; dsimp [pB]; ring
    -- Since `#(S B (m - 1)) ≥ 2^m - 2 = |ZMod (2^m - 1)| - 1`, at most 1 element is missing!
    have htail := tight_odd_tail_of_MLG_upto (MLG_upto_mono (by omega) hMLG_sub2) hm2 hBcard hB0 hBvalid
    let c_h : ZMod (2 ^ m - 1) := 2 * t ⟨0, by omega⟩ - t ⟨1, by omega⟩
    have h2t_const : ∀ (i : ℕ) (hi : i + 1 < v), 2 * t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩ = c_h := by
      intro i hi
      by_contra hne
      have hne' : pB - (2 * t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩) ≠ pB - c_h := fun h => hne (sub_right_inj.1 h)
      have hdisj2 : Disjoint (S B (m - 1)) {pB - (2 * t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩), pB - c_h} := by
        rw [Finset.disjoint_right]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hmiss i hi
        · exact hmiss 0 (by omega)
      have hle := (S B (m - 1) ∪ {pB - (2 * t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩), pB - c_h}).card_le_univ
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_pair hne', ZMod.card] at hle
      omega
    -- **Step 3: Shift horizontally by `-c_h` so `u i = 2^i * u 0` AND `t' i = 2^i * t' 0`!**
    let t' : Fin v → ZMod (2 ^ m - 1) := fun i => t i - c_h
    have hu_pow : ∀ i : Fin v, u i = ((2 ^ i.1 : ℕ) : ZMod (2 ^ v)) * u ⟨0, by omega⟩ := by
      rintro ⟨i, hi⟩
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← h2u_eq i hi, ih (by omega), pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    have ht'_pow : ∀ i : Fin v, t' i = ((2 ^ i.1 : ℕ) : ZMod (2 ^ m - 1)) * t' ⟨0, by omega⟩ := by
      rintro ⟨i, hi⟩
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep : 2 * t' ⟨i, by omega⟩ = t' ⟨i + 1, hi⟩ := by
          dsimp [t']; have := h2t_const i hi; linear_combination this
        rw [← hstep, ih (by omega), pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    -- Pigeonhole on `2^m` subset sums of `B' := B.image (· - c_h)` inside `ZMod (2^m - 1)` (cardinality `2^m - 1`)!
    have hlt_card : Fintype.card (ZMod (2 ^ m - 1)) < Fintype.card (B.powerset) := by
      rw [ZMod.card, Fintype.card_coe, Finset.card_powerset, hBcard]; omega
    obtain ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩, hTne, hTsum⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun T : B.powerset => ∑ b ∈ T.1, (b - c_h)) hlt_card
    have hT₁B : T₁ ⊆ B := Finset.mem_powerset.1 hT₁
    have hT₂B : T₂ ⊆ B := Finset.mem_powerset.1 hT₂
    have hT₁₂ne : T₁ ≠ T₂ := fun h => hTne (Subtype.ext h)
    -- WLOG `#T₁ ≤ #T₂`!
    have hkill : ∀ (X₁ X₂ : Finset (ZMod (2 ^ m - 1))), X₁ ⊆ B → X₂ ⊆ B → X₁ ≠ X₂ →
        #X₁ ≤ #X₂ → (∑ b ∈ X₁, (b - c_h)) = ∑ b ∈ X₂, (b - c_h) → False := by
      intro X₁ X₂ hX₁ hX₂ hXne hXle hXsum
      let k := #X₂ - #X₁
      have hk_le : k ≤ m := by have := Finset.card_le_card hX₂; omega
      obtain ⟨c_s, hcs_sum, hcs_wt⟩ := singleton_split_len v (v + k) (by omega) (by omega)
      -- Core multiplicity: replace `X₂` by `X₁`!
      let wC : ZMod (2 ^ m - 1) → ℕ := fun b =>
        (if b ∈ B \ X₂ then 1 else 0) + (if b ∈ X₁ then 1 else 0)
      have hwC_sum : ∑ b ∈ B, wC b = m - k := by
        simp only [wC, Finset.sum_add_distrib]
        have h1 : ∑ b ∈ B, (if b ∈ B \ X₂ then 1 else 0 : ℕ) = #(B \ X₂) := by
          rw [← Finset.sum_filter]
          have : B.filter (· ∈ B \ X₂) = B \ X₂ := by ext b; simp
          rw [this]; simp
        have h2 : ∑ b ∈ B, (if b ∈ X₁ then 1 else 0 : ℕ) = #X₁ := by
          rw [← Finset.sum_filter]
          have : B.filter (· ∈ X₁) = X₁ := by ext b; simp [and_iff_right_of_imp (fun h => hX₁ h)]
          rw [this]; simp
        have hsd := Finset.card_sdiff_add_card_eq_card hX₂
        rw [h1, h2]; omega
      have hpow_sum : ∑ i : Fin v, (2 ^ i.1 : ℕ) = 2 ^ v - 1 := sum_fin_pow2 v
      have hcs_u : ∑ i : Fin v, (c_s i : ZMod (2 ^ v)) * u i = ∑ i : Fin v, u i := by
        calc ∑ i : Fin v, (c_s i : ZMod (2 ^ v)) * u i
            = (∑ i : Fin v, (c_s i : ZMod (2 ^ v)) * ((2 ^ i.1 : ℕ) : ZMod (2 ^ v))) * u ⟨0, by omega⟩ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hu_pow i, mul_assoc]
          _ = ((∑ i : Fin v, c_s i * 2 ^ i.1 : ℕ) : ZMod (2 ^ v)) * u ⟨0, by omega⟩ := by push_cast; rfl
          _ = ((2 ^ v - 1 : ℕ) : ZMod (2 ^ v)) * u ⟨0, by omega⟩ := by rw [hcs_wt]
          _ = ((∑ i : Fin v, 2 ^ i.1 : ℕ) : ZMod (2 ^ v)) * u ⟨0, by omega⟩ := by rw [hpow_sum]
          _ = ∑ i : Fin v, u i := by
              rw [Nat.cast_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (hu_pow i).symm
      have hcs_t' : ∑ i : Fin v, (c_s i : ZMod (2 ^ m - 1)) * t' i = ∑ i : Fin v, t' i := by
        calc ∑ i : Fin v, (c_s i : ZMod (2 ^ m - 1)) * t' i
            = (∑ i : Fin v, (c_s i : ZMod (2 ^ m - 1)) * ((2 ^ i.1 : ℕ) : ZMod (2 ^ m - 1))) * t' ⟨0, by omega⟩ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [ht'_pow i, mul_assoc]
          _ = ((∑ i : Fin v, c_s i * 2 ^ i.1 : ℕ) : ZMod (2 ^ m - 1)) * t' ⟨0, by omega⟩ := by push_cast; rfl
          _ = ((2 ^ v - 1 : ℕ) : ZMod (2 ^ m - 1)) * t' ⟨0, by omega⟩ := by rw [hcs_wt]
          _ = ((∑ i : Fin v, 2 ^ i.1 : ℕ) : ZMod (2 ^ m - 1)) * t' ⟨0, by omega⟩ := by rw [hpow_sum]
          _ = ∑ i : Fin v, t' i := by
              rw [Nat.cast_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (ht'_pow i).symm
      have hwC_s2 : ∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * (b - c_h) = ∑ b ∈ B, (b - c_h) := by
        simp only [wC, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, ite_mul, one_mul, zero_mul]
        have h1 : ∑ b ∈ B, (if b ∈ B \ X₂ then b - c_h else 0) = ∑ b ∈ B \ X₂, (b - c_h) := by
          rw [← Finset.sum_filter]; have : B.filter (· ∈ B \ X₂) = B \ X₂ := by ext b; simp
          rw [this]
        have h2 : ∑ b ∈ B, (if b ∈ X₁ then b - c_h else 0) = ∑ b ∈ X₁, (b - c_h) := by
          rw [← Finset.sum_filter]; have : B.filter (· ∈ X₁) = X₁ := by ext b; simp [and_iff_right_of_imp (fun h => hX₁ h)]
          rw [this]
        rw [h1, h2, hXsum, Finset.sum_sdiff hX₂]
      have htot_eq : (∑ b ∈ B, wC b) + (∑ i : Fin v, c_s i) = m + v := by omega
      have hsum2_eq : (∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * b) +
          (∑ i : Fin v, (c_s i : ZMod (2 ^ m - 1)) * t i) =
          (∑ b ∈ B, b) + ∑ i : Fin v, t i := by
        have hcomb : (∑ b ∈ B, (wC b : ZMod (2 ^ m - 1)) * (b - c_h)) +
            (∑ i : Fin v, (c_s i : ZMod (2 ^ m - 1)) * t' i) =
            (∑ b ∈ B, (b - c_h)) + ∑ i : Fin v, t' i := by rw [hwC_s2, hcs_t']
        simp only [t', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
          Finset.sum_const, nsmul_eq_mul, hBcard, Finset.card_fin] at hcomb
        have hcast_tot : ((∑ b ∈ B, wC b : ℕ) : ZMod (2 ^ m - 1)) + ((∑ i : Fin v, c_s i : ℕ) : ZMod (2 ^ m - 1)) =
            (m : ZMod (2 ^ m - 1)) + (v : ZMod (2 ^ m - 1)) := by
          rw [← Nat.cast_add, htot_eq, Nat.cast_add]
        linear_combination hcomb + hcast_tot * c_h
      have hdiff : (∃ b ∈ B, wC b ≠ 1) ∨ (∃ i : Fin v, c_s i ≠ 1) := by
        by_cases hk0 : k = 0
        · left
          have hcard_eq : #X₁ = #X₂ := by omega
          have hnot_sub : ¬ X₁ ⊆ X₂ := fun hsub => hXne (Finset.eq_of_subset_of_card_le hsub (by omega))
          obtain ⟨b₀, hb₀1, hb₀2⟩ := Finset.not_subset.1 hnot_sub
          refine ⟨b₀, hX₁ hb₀1, ?_⟩
          simp [wC, hX₁ hb₀1, hb₀1, hb₀2]
        · right
          by_contra hall1
          push Not at hall1
          have : ∑ i : Fin v, c_s i = v := by
            rw [Finset.sum_congr rfl (fun i _ => hall1 i), Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin]
          omega
      exact hcontra_pair wC c_s htot_eq hcs_u hsum2_eq hdiff
    rcases le_total #T₁ #T₂ with hle | hle
    · exact hkill T₁ T₂ hT₁B hT₂B hT₁₂ne hle hTsum
    · exact hkill T₂ T₁ hT₂B hT₁B hT₁₂ne.symm hle hTsum.symm

/-- **The Cap `R1.H3` under `MLG_upto nmax` (Wrapper around `cap_of_components`):** -/
theorem cap_of_MLG_upto {nmax : ℕ} (hMLG : MLG_upto nmax) :
    ∀ n v : ℕ, n ≤ nmax → v < n → n < 2 ^ v →
      ∀ A : Finset (ZMod (2 ^ n - 2 ^ v)), #A = n → ¬ IsValidMod A :=
  cap_of_components (MLG_upto_mono (by omega) hMLG)
    (fun m hm5 hmn B hBm h0B hB => tight_odd_K3_eq_S2_upto (MLG_upto_mono (by omega) hMLG) hm5 hBm h0B hB)
    (odd_of_MLG_upto hMLG) (bal_no_anti_of_MLG_upto hMLG)

/-- **Component-Level Full-Root Reduction (`root_of_components`):**
Closes ALL `n ≤ nmax` from `MLG_upto (nmax - 2)` + `K_3 = S_2` up to `nmax - 1` + Odd + Balanced-No-Anti at `nmax`! -/
theorem root_of_components {nmax : ℕ}
    (hMLG_sub2 : MLG_upto (nmax - 2))
    (hK3_sub1 : ∀ m : ℕ, 5 ≤ m → m ≤ nmax - 1 → ∀ B : Finset (ZMod (2 ^ m - 1)),
      #B = m → (0 : ZMod (2 ^ m - 1)) ∈ B → IsValidMod B → #(K B 3) = #(S B 2))
    (hodd : ∀ n N : ℕ, n ≤ nmax → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1)
    (hbal0 : ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      #A ≤ nmax → 4 ≤ #A → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M) :
    ∀ n N : ℕ, 2 ≤ n → n ≤ nmax → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A := by
  intro n N hn hnmax hN hlt A hcard hvalid
  have h2all : ∀ n' N' : ℕ, n' ≤ nmax → 0 < N' → N' ≤ N → N' % 2 = 0 →
      ∀ X : Finset (ZMod N'), #X = n' → IsValidMod X →
      2 ≤ #(X.filter fun a => a.val % 2 = 0) → 2 ≤ #(X.filter fun a => a.val % 2 = 1) → 2 ^ n' ≤ N' :=
    fun n' N' hn' hN'p _ hN'ev X hXc hXv hXe hXo =>
      bal_even_of_components hMLG_sub2 hK3_sub1 hodd hbal0 N' hN'p hN'ev n' X hn' hXc hXv hXe hXo
  obtain ⟨v, ⟨k, hk⟩, hle⟩ :=
    descent_bounded hodd h2all N hN le_rfl n A hnmax hcard hvalid
  have hlt' : N < 2 ^ n - 2 ^ Nat.log 2 n := hlt
  have hlogpos : 0 < 2 ^ Nat.log 2 n := by positivity
  have hnpos : 0 < 2 ^ n := by positivity
  have hNlt : N < 2 ^ n := by omega
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h; omega; exact h
  have hvpos : 0 < 2 ^ v := by positivity
  have hvn : v < n := by
    by_contra hcon
    have h2v : 2 ^ n ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ v ≤ 2 ^ v * k := Nat.le_mul_of_pos_right _ hkpos
    omega
  have hpow : 2 ^ n = 2 ^ v * 2 ^ (n - v) := by rw [← pow_add]; congr 1; omega
  have ha : 2 ^ (n - v) ≤ k + 1 :=
    Nat.le_of_mul_le_mul_left (by rw [← hpow, mul_add, mul_one, ← hk]; exact hle) hvpos
  have hb : k < 2 ^ (n - v) :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ v) (by rw [← hpow, ← hk]; exact hNlt)
  have hNeq : N = 2 ^ n - 2 ^ v := by
    have : 2 ^ v * (k + 1) = 2 ^ n := by rw [hpow]; congr 1; omega
    rw [mul_add, mul_one, ← hk] at this; omega
  have hlog : Nat.log 2 n < v :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
  have hnv : n < 2 ^ v := Nat.lt_pow_of_log_lt (by norm_num) hlog
  subst hNeq
  exact cap_of_components hMLG_sub2 hK3_sub1 hodd hbal0 n v hnmax hvn hnv A hcard hvalid

/-- **Bounded Conditional Full-Root Theorem (`root_of_MLG_upto`):**
`MLG_upto nmax` unconditionally proves Fonollosa's Conjecture 1 for ALL `n ≤ nmax`! -/
theorem root_of_MLG_upto {nmax : ℕ} (hMLG : MLG_upto nmax) :
    ∀ n N : ℕ, 2 ≤ n → n ≤ nmax → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  root_of_components (MLG_upto_mono (by omega) hMLG)
    (fun m hm5 hmn B hBm h0B hB => tight_odd_K3_eq_S2_upto (MLG_upto_mono (by omega) hMLG) hm5 hBm h0B hB)
    (odd_of_MLG_upto hMLG) (bal_no_anti_of_MLG_upto hMLG)

/-- **Unconditional Milestone (`n ≤ 4`, ZERO hypotheses, ZERO `sorry`):** -/
theorem min_modulus_uncond_le_4 :
    ∀ n N : ℕ, 2 ≤ n → n ≤ 4 → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  root_of_MLG_upto MLG_upto_four

/-- **MAIN CONDITIONAL REDUCTION (`root_of_MLG`):**
Fonollosa's Conjecture 1 (`Arxiv.2607.08366.min_modulus`) follows with ZERO `sorry`,
ZERO `native_decide`, and standard axioms ONLY from the single middle-layer growth
hypothesis `MLG` (`4 ≤ j < #A → |K_j| ≥ |S_{j-1}|`)! -/
theorem root_of_MLG (hMLG : MLG) :
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  fun n N hn hN hlt A hcard =>
    root_of_MLG_upto (MLG_to_upto hMLG n) n N hn le_rfl hN hlt A hcard

/- Bonus Unconditional Closure of `j = n - 1` (ALL `n ≥ 3`) & `n ≤ 5` via Elementary Sidon–Vosper -/

private lemma card_add_of_inter_le_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G)
    (hinter : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ →
      #((Y.image (· + x₁)) ∩ (Y.image (· + x₂))) ≤ 1) :
    2 * (#X * #Y) ≤ 2 * #(X.biUnion fun x => Y.image (· + x)) + #X * (#X - 1) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X' hx ih =>
    have hinter' : ∀ x₁ ∈ X', ∀ x₂ ∈ X', x₁ ≠ x₂ →
        #((Y.image (· + x₁)) ∩ (Y.image (· + x₂))) ≤ 1 :=
      fun x₁ h₁ x₂ h₂ => hinter x₁ (Finset.mem_insert_of_mem h₁) x₂ (Finset.mem_insert_of_mem h₂)
    have hIH := ih hinter'
    have hcard_ins : #(insert x X') = #X' + 1 := Finset.card_insert_of_notMem hx
    have hunion : (insert x X').biUnion (fun z => Y.image (· + z)) =
        (Y.image (· + x)) ∪ (X'.biUnion fun z => Y.image (· + z)) := by
      ext g; simp
    have hYcard : #(Y.image (· + x)) = #Y := Finset.card_image_of_injective _ (add_left_injective x)
    have hinter_le : #((Y.image (· + x)) ∩ (X'.biUnion fun z => Y.image (· + z))) ≤ #X' := by
      have hsub : (Y.image (· + x)) ∩ (X'.biUnion fun z => Y.image (· + z)) ⊆
          X'.biUnion (fun z => (Y.image (· + x)) ∩ (Y.image (· + z))) := by
        intro g hg
        obtain ⟨hg1, hg2⟩ := Finset.mem_inter.1 hg
        obtain ⟨z, hz, hgz⟩ := Finset.mem_biUnion.1 hg2
        exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_inter.2 ⟨hg1, hgz⟩⟩
      calc #((Y.image (· + x)) ∩ (X'.biUnion fun z => Y.image (· + z)))
          ≤ #(X'.biUnion (fun z => (Y.image (· + x)) ∩ (Y.image (· + z)))) := Finset.card_le_card hsub
        _ ≤ ∑ z ∈ X', #((Y.image (· + x)) ∩ (Y.image (· + z))) := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ X', 1 := Finset.sum_le_sum fun z hz =>
            hinter x (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) (fun he => hx (he ▸ hz))
        _ = #X' := by simp
    have hci := Finset.card_union_add_card_inter (Y.image (· + x)) (X'.biUnion fun z => Y.image (· + z))
    rw [← hunion, hYcard] at hci
    rw [hcard_ins]
    have hsub1 : #X' + 1 - 1 = #X' := by omega
    rw [hsub1]
    have halg : (#X' + 1) * #X' = #X' * (#X' - 1) + 2 * #X' := by
      rcases Nat.eq_zero_or_pos #X' with h0 | hpos
      · simp [h0]
      · zify [hpos]; ring
    nlinarith

private def sumset {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y : Finset G) : Finset G :=
  X.biUnion fun x => Y.image (· + x)

private lemma mem_sumset {G : Type*} [AddCommGroup G] [DecidableEq G] {X Y : Finset G} {g : G} :
    g ∈ sumset X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, y + x = g := by
  simp only [sumset, Finset.mem_biUnion, Finset.mem_image]

private lemma sumset_comm {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y : Finset G) :
    sumset X Y = sumset Y X := by
  ext g; simp only [mem_sumset]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, add_comm _ _⟩
  · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨x, hx, y, hy, add_comm _ _⟩

private lemma sumset_union_left {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y A : Finset G) :
    sumset (X ∪ Y) A = sumset X A ∪ sumset Y A := by
  ext g; simp only [mem_sumset, Finset.mem_union]
  constructor
  · rintro ⟨z, hz | hz, a, ha, rfl⟩
    · exact Or.inl ⟨z, hz, a, ha, rfl⟩
    · exact Or.inr ⟨z, hz, a, ha, rfl⟩
  · rintro (⟨z, hz, a, ha, rfl⟩ | ⟨z, hz, a, ha, rfl⟩)
    · exact ⟨z, Or.inl hz, a, ha, rfl⟩
    · exact ⟨z, Or.inr hz, a, ha, rfl⟩

private lemma sumset_inter_left_subset {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y A : Finset G) :
    sumset (X ∩ Y) A ⊆ sumset X A ∩ sumset Y A := by
  intro g hg
  obtain ⟨z, hz, a, ha, rfl⟩ := mem_sumset.1 hg
  obtain ⟨hzX, hzY⟩ := Finset.mem_inter.1 hz
  exact Finset.mem_inter.2 ⟨mem_sumset.2 ⟨z, hzX, a, ha, rfl⟩, mem_sumset.2 ⟨z, hzY, a, ha, rfl⟩⟩

private lemma sumset_translate_left {G : Type*} [AddCommGroup G] [DecidableEq G] (X A : Finset G) (g : G) :
    sumset (X.image (· + g)) A = (sumset X A).image (· + g) := by
  ext z; simp only [mem_sumset, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, a, ha, rfl⟩
    exact ⟨a + x, ⟨x, hx, a, ha, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, rfl⟩
    exact ⟨x + g, ⟨x, hx, rfl⟩, a, ha, by abel⟩

private lemma subset_sumset_left {G : Type*} [AddCommGroup G] [DecidableEq G] {X A : Finset G} (h0 : (0 : G) ∈ A) :
    X ⊆ sumset X A := fun x hx => mem_sumset.2 ⟨x, hx, 0, h0, zero_add x⟩

private lemma sumset_strict_growth_of_gen {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {A : Finset H} (h0 : (0 : H) ∈ A) (hgen : AddSubgroup.closure (A : Set H) = ⊤)
    {Z : Finset H} (hne : Z.Nonempty) (hlt : #Z < Fintype.card H) :
    #Z < #(sumset Z A) := by
  have hsub : Z ⊆ sumset Z A := subset_sumset_left h0
  have hle : #Z ≤ #(sumset Z A) := Finset.card_le_card hsub
  by_contra hnot
  have heq : sumset Z A = Z := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let L : AddSubgroup H :=
    { carrier := {g | ∀ z ∈ Z, z + g ∈ Z}
      add_mem' := fun {g₁ g₂} h₁ h₂ z hz => by rw [← add_assoc]; exact h₂ _ (h₁ z hz)
      zero_mem' := fun z hz => by simpa using hz
      neg_mem' := fun {g} hg => by
        have himg_sub : Z.image (· + g) ⊆ Z := by
          intro w hw; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw; exact hg z hz
        have himg_eq : Z.image (· + g) = Z :=
          Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective _ (add_left_injective g)])
        intro z hz; rw [← himg_eq] at hz; obtain ⟨w, hw, hwg⟩ := Finset.mem_image.1 hz
        have : z + (-g) = w := by rw [← hwg]; abel
        rwa [this] }
  have hA_sub : (A : Set H) ⊆ L := by
    intro a ha z hz
    have : a + z ∈ sumset Z A := mem_sumset.2 ⟨z, hz, a, ha, rfl⟩
    rw [heq, add_comm] at this; exact this
  have hLtop : L = ⊤ := eq_top_iff.2 (hgen ▸ (AddSubgroup.closure_le L).2 hA_sub)
  obtain ⟨z₀, hz₀⟩ := hne
  have hall : ∀ h : H, h ∈ Z := fun h => by
    have hmem : h - z₀ ∈ L := by rw [hLtop]; trivial
    simpa [add_sub_cancel] using hmem z₀ hz₀
  have hZuniv : Z = Finset.univ := Finset.eq_univ_iff_forall.2 hall
  rw [hZuniv, Finset.card_univ] at hlt; omega

private lemma sidon_inter_le_one {H : Type*} [AddCommGroup H] [DecidableEq H]
    {A : Finset H}
    (hsidon : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A, ∀ b₂ ∈ A,
      a₁ + a₂ = b₁ + b₂ → (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁))
    {d : H} (hd : d ≠ 0) :
    #(A ∩ (A.image (· + d))) ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨hxA, hxI⟩ := Finset.mem_inter.1 hx
  obtain ⟨hyA, hyI⟩ := Finset.mem_inter.1 hy
  obtain ⟨u, huA, hux⟩ := Finset.mem_image.1 hxI
  obtain ⟨v, hvA, hvy⟩ := Finset.mem_image.1 hyI
  have hsum : x + v = y + u := by rw [← hux, ← hvy]; abel
  rcases hsidon x hxA v hvA y hyA u huA hsum with ⟨hxy, _⟩ | ⟨hxu, _⟩
  · exact hxy
  · exfalso; apply hd; have : u + d = u := hux.trans hxu; simpa using this

/-- **Elementary Sidon–Vosper Theorem (self-contained via Hamidoune's atomic method):** -/
theorem sidon_vosper {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {A : Finset H} (h0 : (0 : H) ∈ A) (hgen : AddSubgroup.closure (A : Set H) = ⊤)
    (hn : 3 ≤ #A)
    (hsidon : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A, ∀ b₂ ∈ A,
      a₁ + a₂ = b₁ + b₂ → (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)) :
    ∀ U : Finset H, 2 ≤ #U → min (Fintype.card H - 1) (#U + #A) ≤ #(sumset U A) := by
  classical
  have hkill_atom : ∀ (A' : Finset H), (0 : H) ∈ A' → AddSubgroup.closure (A' : Set H) = ⊤ →
      3 ≤ #A' →
      (∀ a₁ ∈ A', ∀ a₂ ∈ A', ∀ b₁ ∈ A', ∀ b₂ ∈ A',
        a₁ + a₂ = b₁ + b₂ → (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)) →
      ∀ (κ : ℕ), κ ≤ #A' - 1 →
      (∀ Z : Finset H, 2 ≤ #Z → #(sumset Z A') ≤ Fintype.card H - 2 → #Z + κ ≤ #(sumset Z A')) →
      ∀ (X : Finset H), 2 ≤ #X → #(sumset X A') ≤ Fintype.card H - 2 →
      #(sumset X A') = #X + κ →
      (∀ Z : Finset H, 2 ≤ #Z → #(sumset Z A') ≤ Fintype.card H - 2 →
        #(sumset Z A') = #Z + κ → #X ≤ #Z) →
      2 * #X + κ ≤ Fintype.card H → False := by
    intro A' h0' hgen' hn' hsid' κ hκle hκmin X hX2 hXtop hXeq hXatom hXhalf
    have hκpos : 1 ≤ κ := by
      have hXleS : #X ≤ #(sumset X A') := Finset.card_le_card (subset_sumset_left h0')
      have hXltH : #X < Fintype.card H := by omega
      have hlt := sumset_strict_growth_of_gen h0' hgen' (Finset.card_pos.1 (by omega)) hXltH
      omega
    have hatom_inter : ∀ g : H, X.image (· + g) ≠ X → #(X ∩ X.image (· + g)) ≤ 1 := by
      intro g hne
      let Y := X.image (· + g)
      have hYcard : #Y = #X := Finset.card_image_of_injective _ (add_left_injective g)
      have hYA : sumset Y A' = (sumset X A').image (· + g) := sumset_translate_left X A' g
      have hYAcard : #(sumset Y A') = #(sumset X A') := by
        rw [hYA, Finset.card_image_of_injective _ (add_left_injective g)]
      by_contra hge2
      push Not at hge2
      change 2 ≤ #(X ∩ Y) at hge2
      have hinter_lt : #(X ∩ Y) < #X := by
        have hsub : X ∩ Y ⊆ X := Finset.inter_subset_left
        have hle := Finset.card_le_card hsub
        by_contra hnot
        have h1 : X ∩ Y = X := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h2 : X ⊆ Y := h1 ▸ Finset.inter_subset_right
        exact hne (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
      have hinter_top : #(sumset (X ∩ Y) A') ≤ Fintype.card H - 2 := by
        calc #(sumset (X ∩ Y) A') ≤ #(sumset X A' ∩ sumset Y A') := Finset.card_le_card (sumset_inter_left_subset X Y A')
          _ ≤ #(sumset X A') := Finset.card_le_card Finset.inter_subset_left
          _ ≤ Fintype.card H - 2 := hXtop
      have hinter_strict : #(X ∩ Y) + κ + 1 ≤ #(sumset (X ∩ Y) A') := by
        have hge := hκmin (X ∩ Y) hge2 hinter_top
        by_contra hnot
        have heq : #(sumset (X ∩ Y) A') = #(X ∩ Y) + κ := by omega
        have := hXatom (X ∩ Y) hge2 hinter_top heq; omega
      have hsubmod : #(sumset (X ∪ Y) A') + #(sumset (X ∩ Y) A') ≤ #(sumset X A') + #(sumset Y A') := by
        calc #(sumset (X ∪ Y) A') + #(sumset (X ∩ Y) A')
            = #(sumset X A' ∪ sumset Y A') + #(sumset (X ∩ Y) A') := by rw [sumset_union_left]
          _ ≤ #(sumset X A' ∪ sumset Y A') + #(sumset X A' ∩ sumset Y A') :=
              Nat.add_le_add_left (Finset.card_le_card (sumset_inter_left_subset X Y A')) _
          _ = #(sumset X A') + #(sumset Y A') := Finset.card_union_add_card_inter _ _
      have hXY_card := Finset.card_union_add_card_inter X Y
      have hunion_top : #(sumset (X ∪ Y) A') ≤ Fintype.card H - 2 := by omega
      have hunion_ge : #(X ∪ Y) + κ ≤ #(sumset (X ∪ Y) A') := hκmin (X ∪ Y) (by omega) hunion_top
      omega
    let L : AddSubgroup H :=
      { carrier := {g | X.image (· + g) = X}
        zero_mem' := by show X.image (· + 0) = X; simp
        add_mem' := fun {g₁ g₂} h₁ h₂ => by
          show X.image (· + (g₁ + g₂)) = X
          calc X.image (· + (g₁ + g₂)) = (X.image (· + g₁)).image (· + g₂) := by
                ext z; simp only [Finset.mem_image]
                constructor
                · rintro ⟨x, hx, rfl⟩; exact ⟨x + g₁, ⟨x, hx, rfl⟩, by abel⟩
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
            _ = X := by rw [h₁, h₂]
        neg_mem' := fun {g} hg => by
          show X.image (· + (-g)) = X
          ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [← hg] at hx; obtain ⟨w, hw, hwg⟩ := Finset.mem_image.1 hx
            have : x + -g = w := by rw [← hwg]; abel
            rwa [this]
          · intro hz; refine ⟨z + g, ?_, by abel⟩; rw [← hg]; exact Finset.mem_image_of_mem _ hz }
    let Lfin : Finset H := Finset.univ.filter (· ∈ L)
    have hL0 : (0 : H) ∈ Lfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, L.zero_mem⟩
    have hLpos : 1 ≤ #Lfin := Finset.card_pos.2 ⟨0, hL0⟩
    by_cases hL1 : #Lfin = 1
    · have hXinter : ∀ g : H, g ≠ 0 → #(X ∩ X.image (· + g)) ≤ 1 := by
        intro g hg; apply hatom_inter g; intro heq
        have hgL : g ∈ Lfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
        have hLeq : Lfin = {0} := Finset.eq_singleton_iff_unique_mem.2 ⟨hL0, fun y hy => by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hL1
          rw [hz] at hy hL0; simp at hy hL0; exact hy.trans hL0.symm⟩
        rw [hLeq] at hgL; exact hg (Finset.mem_singleton.1 hgL)
      by_cases hXeq2 : #X = 2
      · obtain ⟨x₁, x₂, hx12, hXpair⟩ := Finset.card_eq_two.1 hXeq2
        have hsum_pair : sumset X A' = (A'.image (· + x₁)) ∪ (A'.image (· + x₂)) := by
          rw [hXpair]; ext g; simp only [mem_sumset, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨x, rfl | rfl, a, ha, rfl⟩
            · exact Or.inl ⟨a, ha, rfl⟩
            · exact Or.inr ⟨a, ha, rfl⟩
          · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
            · exact ⟨x₁, Or.inl rfl, a, ha, rfl⟩
            · exact ⟨x₂, Or.inr rfl, a, ha, rfl⟩
        have hinter1 : #((A'.image (· + x₁)) ∩ (A'.image (· + x₂))) ≤ 1 := by
          have heq_img : ((A'.image (· + x₁)) ∩ (A'.image (· + x₂))).image (· + (-x₁)) =
              A' ∩ (A'.image (· + (x₂ - x₁))) := by
            ext z; simp only [Finset.mem_image, Finset.mem_inter]
            constructor
            · rintro ⟨w, ⟨⟨a₁, ha₁, hw1⟩, ⟨a₂, ha₂, hw2⟩⟩, rfl⟩
              refine ⟨?_, ⟨a₂, ha₂, by rw [← hw2]; abel⟩⟩
              have : w + -x₁ = a₁ := by rw [← hw1]; abel
              rwa [this]
            · rintro ⟨hzA, ⟨a₂, ha₂, hza⟩⟩
              exact ⟨z + x₁, ⟨⟨z, hzA, rfl⟩, ⟨a₂, ha₂, by rw [← hza]; abel⟩⟩, by abel⟩
          rw [← Finset.card_image_of_injective _ (add_left_injective (-x₁)), heq_img]
          exact sidon_inter_le_one hsid' (sub_ne_zero.2 hx12.symm)
        have hci := Finset.card_union_add_card_inter (A'.image (· + x₁)) (A'.image (· + x₂))
        rw [← hsum_pair, Finset.card_image_of_injective _ (add_left_injective x₁),
          Finset.card_image_of_injective _ (add_left_injective x₂)] at hci
        omega
      · have hX3 : 3 ≤ #X := by omega
        by_cases hXleA : #X ≤ #A'
        · have hbonf := card_add_of_inter_le_one X A' fun x₁ _ x₂ _ hx12 => by
            have heq_img : ((A'.image (· + x₁)) ∩ (A'.image (· + x₂))).image (· + (-x₁)) =
                A' ∩ (A'.image (· + (x₂ - x₁))) := by
              ext z; simp only [Finset.mem_image, Finset.mem_inter]
              constructor
              · rintro ⟨w, ⟨⟨a₁, ha₁, hw1⟩, ⟨a₂, ha₂, hw2⟩⟩, rfl⟩
                refine ⟨?_, ⟨a₂, ha₂, by rw [← hw2]; abel⟩⟩
                have : w + -x₁ = a₁ := by rw [← hw1]; abel
                rwa [this]
              · rintro ⟨hzA, ⟨a₂, ha₂, hza⟩⟩
                exact ⟨z + x₁, ⟨⟨z, hzA, rfl⟩, ⟨a₂, ha₂, by rw [← hza]; abel⟩⟩, by abel⟩
            rw [← Finset.card_image_of_injective _ (add_left_injective (-x₁)), heq_img]
            exact sidon_inter_le_one hsid' (sub_ne_zero.2 hx12.symm)
          change 2 * (#X * #A') ≤ 2 * #(sumset X A') + #X * (#X - 1) at hbonf
          have h1 : 1 ≤ #X := by omega
          have h1A : 1 ≤ #A' := by omega
          zify [h1, h1A] at hbonf hXeq hκle hX3 hXleA hn'; nlinarith
        · have hbonf := card_add_of_inter_le_one A' X fun a₁ _ a₂ _ ha12 => by
            have heq_img : ((X.image (· + a₁)) ∩ (X.image (· + a₂))).image (· + (-a₁)) =
                X ∩ (X.image (· + (a₂ - a₁))) := by
              ext z; simp only [Finset.mem_image, Finset.mem_inter]
              constructor
              · rintro ⟨w, ⟨⟨x₁, hx₁, hw1⟩, ⟨x₂, hx₂, hw2⟩⟩, rfl⟩
                refine ⟨?_, ⟨x₂, hx₂, by rw [← hw2]; abel⟩⟩
                have : w + -a₁ = x₁ := by rw [← hw1]; abel
                rwa [this]
              · rintro ⟨hzX, ⟨x₂, hx₂, hzx⟩⟩
                exact ⟨z + a₁, ⟨⟨z, hzX, rfl⟩, ⟨x₂, hx₂, by rw [← hzx]; abel⟩⟩, by abel⟩
            rw [← Finset.card_image_of_injective _ (add_left_injective (-a₁)), heq_img]
            exact hXinter (a₂ - a₁) (sub_ne_zero.2 ha12.symm)
          change 2 * (#A' * #X) ≤ 2 * #(sumset A' X) + #A' * (#A' - 1) at hbonf
          rw [sumset_comm] at hbonf
          have h1 : 1 ≤ #A' := by omega
          zify [h1] at hbonf hXeq hκle hXleA hn'; nlinarith
    · have hL2 : 2 ≤ #Lfin := by omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < #X)
      have hXcoset : X = Lfin.image (· + x₀) := by
        have hsub : Lfin.image (· + x₀) ⊆ X := by
          intro y hy; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
          have hgL : X.image (· + g) = X := (Finset.mem_filter.1 hg).2
          rw [← hgL]; exact Finset.mem_image.2 ⟨x₀, hx₀, add_comm x₀ g⟩
        by_contra hne
        have hssub : ∃ x₁ ∈ X, x₁ ∉ Lfin.image (· + x₀) := by
          by_contra hall; push Not at hall; exact hne (Finset.Subset.antisymm hall hsub)
        obtain ⟨x₁, hx₁, hx₁not⟩ := hssub
        let g := x₁ - x₀
        have hgnotL : g ∉ L := fun hgL =>
          hx₁not (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgL⟩, sub_add_cancel x₁ x₀⟩)
        have hsub_inter : Lfin.image (· + x₁) ⊆ X ∩ X.image (· + g) := by
          intro y hy; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
          have hlL : X.image (· + l) = X := (Finset.mem_filter.1 hl).2
          refine Finset.mem_inter.2 ⟨?_, ?_⟩
          · rw [← hlL]; exact Finset.mem_image.2 ⟨x₁, hx₁, add_comm x₁ l⟩
          · refine Finset.mem_image.2 ⟨l + x₀, ?_, by dsimp [g]; abel⟩
            rw [← hlL]; exact Finset.mem_image.2 ⟨x₀, hx₀, add_comm x₀ l⟩
        have := Finset.card_le_card hsub_inter
        rw [Finset.card_image_of_injective _ (add_left_injective x₁)] at this
        have := hatom_inter g hgnotL; omega
      have hXcardL : #X = #Lfin := by rw [hXcoset, Finset.card_image_of_injective _ (add_left_injective x₀)]
      let qmap : H → H ⧸ L := QuotientAddGroup.mk
      let Qset : Finset (H ⧸ L) := A'.image qmap
      let r := #Qset
      have hXA_card : #(sumset X A') = r * #Lfin := by
        have hrep : ∀ c ∈ Qset, ∃ a ∈ A', qmap a = c := fun c hc => Finset.mem_image.1 hc
        let rep (c : H ⧸ L) : H := if h : c ∈ Qset then (hrep c h).choose else 0
        have hrep_mem : ∀ c (hc : c ∈ Qset), rep c ∈ A' ∧ qmap (rep c) = c := fun c hc => by
          dsimp [rep]; rw [dif_pos hc]; exact (hrep c hc).choose_spec
        have hbi : sumset X A' = Qset.biUnion fun c => Lfin.image (· + (rep c + x₀)) := by
          ext z; simp only [mem_sumset, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, a, ha, rfl⟩
            rw [hXcoset] at hx; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
            have hc : qmap a ∈ Qset := Finset.mem_image_of_mem _ ha
            have hdiff : a - rep (qmap a) ∈ L := by
              rw [← QuotientAddGroup.eq_iff_sub_mem]; exact ((hrep_mem _ hc).2).symm
            refine ⟨qmap a, hc, (a - rep (qmap a)) + l,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, L.add_mem hdiff (Finset.mem_filter.1 hl).2⟩, by abel⟩
          · rintro ⟨c, hc, l, hl, rfl⟩
            refine ⟨l + x₀, hXcoset.symm ▸ Finset.mem_image_of_mem _ hl, rep c, (hrep_mem c hc).1, by abel⟩
        have hdisj : (Qset : Set (H ⧸ L)).PairwiseDisjoint (fun c => Lfin.image (· + (rep c + x₀))) := by
          intro c₁ hc₁ c₂ hc₂ hne
          refine Finset.disjoint_left.2 fun z hz₁ hz₂ => hne ?_
          obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.1 hz₁
          obtain ⟨l₂, hl₂, h2⟩ := Finset.mem_image.1 hz₂
          have hsubL : rep c₂ - rep c₁ ∈ L := by
            have : rep c₂ - rep c₁ = l₁ - l₂ := by
              have h3 : (l₁ + (rep c₁ + x₀)) - (l₂ + (rep c₂ + x₀)) = 0 := sub_eq_zero.2 h2.symm
              have h4 : (l₁ - l₂) - (rep c₂ - rep c₁) = 0 := by
                calc (l₁ - l₂) - (rep c₂ - rep c₁) = (l₁ + (rep c₁ + x₀)) - (l₂ + (rep c₂ + x₀)) := by abel
                  _ = 0 := h3
              exact (sub_eq_zero.1 h4).symm
            rw [this]; exact L.sub_mem (Finset.mem_filter.1 hl₁).2 (Finset.mem_filter.1 hl₂).2
          have heq_q : qmap (rep c₁) = qmap (rep c₂) :=
            QuotientAddGroup.eq_iff_sub_mem.2 (by simpa using L.neg_mem hsubL)
          rw [← (hrep_mem c₁ hc₁).2, ← (hrep_mem c₂ hc₂).2, heq_q]
        rw [hbi, Finset.card_biUnion hdisj]
        calc ∑ c ∈ Qset, #(Lfin.image (· + (rep c + x₀)))
            = ∑ _c ∈ Qset, #Lfin := Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ (add_left_injective _)
          _ = r * #Lfin := by simp [r]
      have hr2 : 2 ≤ r := by
        have hrpos : 1 ≤ r := Finset.card_pos.2 ⟨qmap 0, Finset.mem_image_of_mem _ h0'⟩
        by_contra hlt; have hr1 : r = 1 := by omega
        have hQ0 : Qset = {qmap 0} := Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem _ h0', fun c hc => by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hr1
          rw [hz] at hc; have h0m : qmap 0 ∈ Qset := Finset.mem_image_of_mem _ h0'
          rw [hz] at h0m; simp at hc h0m; exact hc.trans h0m.symm⟩
        have hAsubL : (A' : Set H) ⊆ L := by
          intro a ha; have : qmap a ∈ Qset := Finset.mem_image_of_mem _ ha
          rw [hQ0, Finset.mem_singleton] at this
          simpa using L.neg_mem (QuotientAddGroup.eq_iff_sub_mem.1 this)
        have hLtop : L = ⊤ := eq_top_iff.2 (hgen' ▸ (AddSubgroup.closure_le L).2 hAsubL)
        have hLuniv : Lfin = Finset.univ := Finset.eq_univ_iff_forall.2 fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hLtop]; trivial⟩
        rw [hXA_card, hr1, one_mul, hLuniv, Finset.card_univ] at hXtop
        have : 2 ≤ Fintype.card H := by have := Finset.card_le_univ X; omega
        omega
      have hsidon_L : 2 * (#A' - r) ≤ #Lfin - 1 := by
        let P : Finset (H × H) := (A' ×ˢ A').filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 ∈ L
        have hP_inj : Set.InjOn (fun p : H × H => p.1 - p.2) (P : Set (H × H)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp1m, hne1, _⟩ := Finset.mem_filter.1 hp₁
          obtain ⟨hp2m, _, _⟩ := Finset.mem_filter.1 hp₂
          obtain ⟨ha1, hb1⟩ := Finset.mem_product.1 hp1m
          obtain ⟨ha2, hb2⟩ := Finset.mem_product.1 hp2m
          have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by
            have h0 : (p₁.1 - p₁.2) - (p₂.1 - p₂.2) = 0 := sub_eq_zero.2 heq
            have h1 : (p₁.1 + p₂.2) - (p₂.1 + p₁.2) = 0 := by
              calc (p₁.1 + p₂.2) - (p₂.1 + p₁.2) = (p₁.1 - p₁.2) - (p₂.1 - p₂.2) := by abel
                _ = 0 := h0
            exact sub_eq_zero.1 h1
          rcases hsid' p₁.1 ha1 p₂.2 hb2 p₂.1 ha2 p₁.2 hb1 hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext h1 h2.symm
          · exact absurd h1 hne1
        have hP_img : P.image (fun p => p.1 - p.2) ⊆ Lfin.erase 0 := by
          intro d hd; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          obtain ⟨_, hne, hL⟩ := Finset.mem_filter.1 hp
          exact Finset.mem_erase.2 ⟨sub_ne_zero.2 hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩⟩
        have hP_le : #P ≤ #Lfin - 1 := by
          calc #P = #(P.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn hP_inj).symm
            _ ≤ #(Lfin.erase 0) := Finset.card_le_card hP_img
            _ = #Lfin - 1 := Finset.card_erase_of_mem hL0
        let F (c : H ⧸ L) : Finset H := A'.filter fun a => qmap a = c
        have hF_sum : ∑ c ∈ Qset, #(F c) = #A' := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp only [Finset.mem_biUnion, F, Qset, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨_, _, ha, _⟩; exact ha
            · intro ha; exact ⟨qmap a, ⟨a, ha, rfl⟩, ha, rfl⟩
          · intro c₁ _ c₂ _ hne; exact Finset.disjoint_filter.2 fun a _ h1 h2 => hne (h1.symm.trans h2)
        have hP_eq : P = Qset.biUnion fun c => (F c ×ˢ F c).filter fun p => p.1 ≠ p.2 := by
          ext ⟨a, b⟩; simp only [P, F, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨ha, hb⟩, hne, hsub⟩
            exact ⟨qmap a, Finset.mem_image_of_mem _ ha, ⟨⟨ha, rfl⟩, ⟨hb, (QuotientAddGroup.eq_iff_sub_mem.2 hsub).symm⟩⟩, hne⟩
          · rintro ⟨c, _, ⟨⟨ha, hca⟩, ⟨hb, hcb⟩⟩, hne⟩
            exact ⟨⟨ha, hb⟩, hne, QuotientAddGroup.eq_iff_sub_mem.1 (hca.trans hcb.symm)⟩
        have hP_disj : (Qset : Set (H ⧸ L)).PairwiseDisjoint (fun c => (F c ×ˢ F c).filter fun p => p.1 ≠ p.2) := by
          intro c₁ _ c₂ _ hne
          refine Finset.disjoint_left.2 fun ⟨a, b⟩ h1 h2 => hne ?_
          exact (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h1).1).1).2.symm.trans
            (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h2).1).1).2
        have hP_card : #P = ∑ c ∈ Qset, #(F c) * (#(F c) - 1) := by
          rw [hP_eq, Finset.card_biUnion hP_disj]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hdiag : (F c ×ˢ F c).filter (fun p => p.1 = p.2) = (F c).image (fun a => (a, a)) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
          have htot := Finset.card_filter_add_card_filter_not (s := F c ×ˢ F c) (fun p => p.1 = p.2)
          rw [Finset.card_product, hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at htot
          have hne_eq : (F c ×ˢ F c).filter (fun p => ¬ p.1 = p.2) = (F c ×ˢ F c).filter (fun p => p.1 ≠ p.2) := rfl
          rw [hne_eq] at htot
          have hmul : #(F c) * #(F c) = #(F c) * (#(F c) - 1) + #(F c) := by
            rcases Nat.eq_zero_or_pos #(F c) with h0 | hpos; simp [h0]; zify [hpos]; ring
          omega
        have h2_le_P : 2 * (#A' - r) ≤ #P := by
          rw [hP_card]
          have hsum_ge : ∑ c ∈ Qset, 2 * (#(F c) - 1) ≤ ∑ c ∈ Qset, #(F c) * (#(F c) - 1) := by
            apply Finset.sum_le_sum; intro c hc
            obtain ⟨a, ha, hca⟩ := Finset.mem_image.1 hc
            have hFpos : 1 ≤ #(F c) := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hca⟩⟩
            rcases (show #(F c) = 1 ∨ 2 ≤ #(F c) by omega) with h1 | h2
            · simp [h1]
            · exact Nat.mul_le_mul_right _ h2
          have hsum_eq : ∑ c ∈ Qset, 2 * (#(F c) - 1) = 2 * (#A' - r) := by
            rw [← Finset.mul_sum]; congr 1
            have h1 : ∀ c ∈ Qset, 1 ≤ #(F c) := fun c hc => by
              obtain ⟨a, ha, hca⟩ := Finset.mem_image.1 hc
              exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hca⟩⟩
            have hadd : (∑ c ∈ Qset, (#(F c) - 1)) + r = #A' := by
              rw [← hF_sum]; have : r = ∑ _c ∈ Qset, 1 := by simp [r]
              rw [this, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c hc => Nat.sub_add_cancel (h1 c hc)
            omega
          omega
        omega
      have hκ_eq : (r - 1) * #Lfin = κ := by
        have h1 : r * #Lfin = #Lfin + κ := by rw [← hXA_card, hXeq, hXcardL]
        have h2 : (r - 1) * #Lfin + #Lfin = r * #Lfin := by
          rw [← Nat.succ_mul, show (r - 1).succ = r by omega]
        omega
      have hr_le_A : r ≤ #A' := Finset.card_image_le
      zify [show 1 ≤ r by omega, show 1 ≤ #Lfin by omega, show 1 ≤ #A' by omega, hr_le_A] at hκ_eq hκle hsidon_L hr2 hL2
      nlinarith
  intro U hU2
  by_contra hlt; push Not at hlt
  have hUtop : #(sumset U A) ≤ Fintype.card H - 2 := by omega
  have hUgap : #(sumset U A) ≤ #U + (#A - 1) := by omega
  let negA : Finset H := A.image (-·)
  have hnegA_card : #negA = #A := Finset.card_image_of_injective _ neg_injective
  have hnegA_0 : (0 : H) ∈ negA := Finset.mem_image.2 ⟨0, h0, neg_zero⟩
  have hnegA_gen : AddSubgroup.closure (negA : Set H) = ⊤ := by
    rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
    intro a ha
    have : -a ∈ AddSubgroup.closure (negA : Set H) := AddSubgroup.subset_closure (Finset.mem_image_of_mem _ ha)
    simpa using AddSubgroup.neg_mem _ this
  have hnegA_sidon : ∀ a₁ ∈ negA, ∀ a₂ ∈ negA, ∀ b₁ ∈ negA, ∀ b₂ ∈ negA,
      a₁ + a₂ = b₁ + b₂ → (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 ha₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 ha₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hb₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 hb₂
    have hsum : x₁ + x₂ = y₁ + y₂ := by
      have h0 : (-x₁ + -x₂) - (-y₁ + -y₂) = 0 := sub_eq_zero.2 heq
      have h1 : (y₁ + y₂) - (x₁ + x₂) = 0 := by
        calc (y₁ + y₂) - (x₁ + x₂) = (-x₁ + -x₂) - (-y₁ + -y₂) := by abel
          _ = 0 := h0
      exact (sub_eq_zero.1 h1).symm
    rcases hsidon x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hneg_symm : ∀ Z : Finset H, #(sumset Z negA) = #(sumset (Z.image (-·)) A) := fun Z => by
    have heq : (sumset Z negA).image (-·) = sumset (Z.image (-·)) A := by
      ext g; simp only [negA, Finset.mem_image, mem_sumset]
      constructor
      · rintro ⟨_, ⟨z, hz, _, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨-z, ⟨z, hz, rfl⟩, a, ha, by abel⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, a, ha, rfl⟩; exact ⟨-a + z, ⟨z, hz, -a, ⟨a, ha, rfl⟩, rfl⟩, by abel⟩
    rw [← Finset.card_image_of_injective _ neg_injective, heq]
  let Frags (B : Finset H) : Finset (Finset H) :=
    Finset.univ.filter fun Z => 2 ≤ #Z ∧ #(sumset Z B) ≤ Fintype.card H - 2
  have hUmem : U ∈ Frags A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hU2, hUtop⟩
  obtain ⟨Z₀, hZ₀mem, hZ₀min⟩ := Finset.exists_min_image (Frags A) (fun Z => #(sumset Z A) - #Z) ⟨U, hUmem⟩
  let κ := #(sumset Z₀ A) - #Z₀
  have hκ_le : κ ≤ #A - 1 := by
    have h1 := hZ₀min U hUmem; have hUle : #U ≤ #(sumset U A) := Finset.card_le_card (subset_sumset_left h0); omega
  have hκ_min_A : ∀ Z : Finset H, 2 ≤ #Z → #(sumset Z A) ≤ Fintype.card H - 2 → #Z + κ ≤ #(sumset Z A) := by
    intro Z hZ2 hZtop
    have h1 := hZ₀min Z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ2, hZtop⟩)
    have hZle : #Z ≤ #(sumset Z A) := Finset.card_le_card (subset_sumset_left h0); omega
  have hκ_min_negA : ∀ Z : Finset H, 2 ≤ #Z → #(sumset Z negA) ≤ Fintype.card H - 2 → #Z + κ ≤ #(sumset Z negA) := by
    intro Z hZ2 hZtop
    have h1 := hκ_min_A (Z.image (-·)) (by rwa [Finset.card_image_of_injective _ neg_injective]) (by rwa [← hneg_symm Z])
    rwa [Finset.card_image_of_injective _ neg_injective, ← hneg_symm Z] at h1
  let Opts (B : Finset H) : Finset (Finset H) := (Frags B).filter fun Z => #(sumset Z B) = #Z + κ
  have hZ₀opt : Z₀ ∈ Opts A := Finset.mem_filter.2 ⟨hZ₀mem, by
    have := Finset.card_le_card (subset_sumset_left h0 (X := Z₀)); dsimp [κ]; omega⟩
  obtain ⟨X_pos, hXp_mem, hXp_min⟩ := Finset.exists_min_image (Opts A) Finset.card ⟨Z₀, hZ₀opt⟩
  have hXp_frag := (Finset.mem_filter.1 hXp_mem).1
  have hXp_eq : #(sumset X_pos A) = #X_pos + κ := (Finset.mem_filter.1 hXp_mem).2
  have hXp_2 : 2 ≤ #X_pos := (Finset.mem_filter.1 hXp_frag).2.1
  have hXp_top : #(sumset X_pos A) ≤ Fintype.card H - 2 := (Finset.mem_filter.1 hXp_frag).2.2
  let X_dual : Finset H := Finset.univ \ sumset X_pos A
  have hXd_card : #X_dual = Fintype.card H - #(sumset X_pos A) := by
    dsimp [X_dual]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hXd_2 : 2 ≤ #X_dual := by omega
  have hXd_sub : sumset X_dual negA ⊆ Finset.univ \ X_pos := by
    intro z hz; obtain ⟨y, hy, w, hw, rfl⟩ := mem_sumset.1 hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmem => (Finset.mem_sdiff.1 hy).2 ?_⟩
    exact mem_sumset.2 ⟨-a + y, hmem, a, ha, by abel⟩
  have hXd_top : #(sumset X_dual negA) ≤ Fintype.card H - 2 := by
    calc #(sumset X_dual negA) ≤ #(Finset.univ \ X_pos) := Finset.card_le_card hXd_sub
      _ = Fintype.card H - #X_pos := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      _ ≤ Fintype.card H - 2 := by omega
  have hXd_eq : #(sumset X_dual negA) = #X_dual + κ := by
    have hge := hκ_min_negA X_dual hXd_2 hXd_top
    have hle : #(sumset X_dual negA) ≤ Fintype.card H - #X_pos := by
      calc #(sumset X_dual negA) ≤ #(Finset.univ \ X_pos) := Finset.card_le_card hXd_sub
        _ = Fintype.card H - #X_pos := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have : #(sumset X_pos A) ≤ Fintype.card H := Finset.card_le_univ _
    omega
  have hXd_opt : X_dual ∈ Opts negA :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hXd_2, hXd_top⟩, hXd_eq⟩
  obtain ⟨X_neg, hXn_mem, hXn_min⟩ := Finset.exists_min_image (Opts negA) Finset.card ⟨X_dual, hXd_opt⟩
  have hXn_le_Xd : #X_neg ≤ #X_dual := hXn_min X_dual hXd_opt
  by_cases hpos_small : 2 * #X_pos + κ ≤ Fintype.card H
  · exact hkill_atom A h0 hgen hn hsidon κ hκ_le hκ_min_A X_pos hXp_2 hXp_top hXp_eq
      (fun Z hZ2 hZtop hZeq => hXp_min Z (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ2, hZtop⟩, hZeq⟩))
      hpos_small
  · have hneg_small : 2 * #X_neg + κ ≤ Fintype.card H := by
      have : #(sumset X_pos A) ≤ Fintype.card H := Finset.card_le_univ _; omega
    have hXn_frag := (Finset.mem_filter.1 hXn_mem).1
    exact hkill_atom negA hnegA_0 hnegA_gen (by omega) hnegA_sidon κ (by omega) hκ_min_negA
      X_neg (Finset.mem_filter.1 hXn_frag).2.1 (Finset.mem_filter.1 hXn_frag).2.2 (Finset.mem_filter.1 hXn_mem).2
      (fun Z hZ2 hZtop hZeq => hXn_min Z (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ2, hZtop⟩, hZeq⟩))
      hneg_small

/-- **Unconditional `MLG` at the Last Proper Layer `j = n - 1` (ALL `n ≥ 3`, ALL `N`!):** -/
theorem mlg_last {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    (hn : 3 ≤ #A) :
    #(S A (#A - 2)) ≤ #(K A (#A - 1)) := by
  classical
  let H : AddSubgroup (ZMod N) := AddSubgroup.closure (A : Set (ZMod N))
  let _ : Fintype H := Fintype.ofFinite H
  have hS_mem_H : ∀ k : ℕ, ∀ x ∈ S A k, x ∈ H := by
    intro k; induction k with
    | zero => intro x hx; rw [S, Finset.mem_singleton] at hx; subst hx; exact H.zero_mem
    | succ k ih =>
      intro x hx; simp only [S, Finset.mem_biUnion, Finset.mem_image] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := hx
      exact H.add_mem (ih y hy) (AddSubgroup.subset_closure ha)
  let liftH (X : Finset (ZMod N)) : Finset H := Finset.univ.filter fun x : H => x.1 ∈ X
  have hlift_card : ∀ X : Finset (ZMod N), (∀ x ∈ X, x ∈ H) → #(liftH X) = #X := fun X hX => by
    have himg : (liftH X).image Subtype.val = X := by
      ext z; simp only [liftH, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hz; exact ⟨⟨z, hX z hz⟩, hz, rfl⟩
    calc #(liftH X) = #((liftH X).image Subtype.val) :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ = #X := congrArg Finset.card himg
  have hA_H : ∀ a ∈ A, a ∈ H := fun a ha => AddSubgroup.subset_closure ha
  let AH := liftH A
  have hAH_card : #AH = #A := hlift_card A hA_H
  have hAH_0 : (0 : H) ∈ AH := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
  have hAH_gen : AddSubgroup.closure (AH : Set H) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmap : H ≤ (AddSubgroup.closure (AH : Set H)).map H.subtype := by
      rw [AddSubgroup.closure_le]
      intro a ha
      exact ⟨⟨a, hA_H a ha⟩, AddSubgroup.subset_closure (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩), rfl⟩
    obtain ⟨y, hy, hyx⟩ := hmap x.2
    have : y = x := Subtype.ext hyx
    rwa [← this]
  have hAH_sidon : ∀ a₁ ∈ AH, ∀ a₂ ∈ AH, ∀ b₁ ∈ AH, ∀ b₂ ∈ AH,
      a₁ + a₂ = b₁ + b₂ → (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    have hv : a₁.1 + a₂.1 = b₁.1 + b₂.1 := congrArg Subtype.val heq
    rcases pair_sum_inj hA h2 (Finset.mem_filter.1 ha₁).2 (Finset.mem_filter.1 ha₂).2
        (Finset.mem_filter.1 hb₁).2 (Finset.mem_filter.1 hb₂).2 hv with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩
  let UH := liftH (S A (#A - 2))
  have hUH_card : #UH = #(S A (#A - 2)) := hlift_card _ (hS_mem_H _)
  have hUH_2 : 2 ≤ #UH := by
    have hsub : S A 1 ⊆ S A (#A - 2) := S_mono h0 (by omega)
    have := Finset.card_le_card hsub; rw [card_S1] at this; omega
  have hsum_UH : sumset UH AH = liftH (S A (#A - 1)) := by
    ext ⟨z, hz⟩
    simp only [mem_sumset, UH, AH, liftH, Finset.mem_filter, Finset.mem_univ, true_and]
    have hSsucc : S A (#A - 1) = (S A (#A - 2)).biUnion fun y => A.image fun a => y + a := by
      conv_lhs => rw [show #A - 1 = (#A - 2) + 1 by omega]
      rfl
    rw [hSsucc, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨x, _⟩, hx, ⟨a, _⟩, ha, heq⟩
      have hv : a + x = z := congrArg Subtype.val heq
      exact ⟨x, hx, Finset.mem_image.2 ⟨a, ha, by linear_combination hv⟩⟩
    · rintro ⟨x, hx, hza⟩
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hza
      exact ⟨⟨x, hS_mem_H _ x hx⟩, hx, ⟨a, hA_H a ha⟩, ha,
        Subtype.ext (show a + x = z by linear_combination hax)⟩
  have hvos := sidon_vosper hAH_0 hAH_gen (by omega) hAH_sidon UH hUH_2
  rw [hsum_UH, hUH_card, hAH_card, hlift_card _ (hS_mem_H _)] at hvos
  have hS_split : #(S A (#A - 1)) = #A + #(K A (#A - 1)) := by
    rw [card_S_eq hA (#A - 1)]
    have hch : Nat.choose #A (#A - 1) = #A := by
      have h1 := Nat.choose_symm (by omega : 1 ≤ #A)
      rw [Nat.choose_one_right] at h1; exact h1
    rw [hch]
  by_cases hgood : #(S A (#A - 2)) + #A ≤ #(S A (#A - 1))
  · omega
  · -- Boundary case: `#(S A (#A - 1)) = Fintype.card H - 1` and `#(S A (#A - 2)) = Fintype.card H - #A`!
    -- Disjointness of `S A (#A - 2)` and `p - 2*A` inside `H`!
    let p : ZMod N := ∑ a ∈ A, a
    have hpH : p ∈ H := H.sum_mem fun a ha => hA_H a ha
    let R2 : Finset (ZMod N) := (A.image fun a => (2 : ZMod N) * a).image fun t => p - t
    have hR2_H : ∀ z ∈ R2, z ∈ H := by
      intro z hz
      obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
      exact H.sub_mem hpH (by rw [two_mul]; exact H.add_mem (hA_H a ha) (hA_H a ha))
    have hR2_card : #R2 = #A := by
      dsimp [R2]
      rw [Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.1 h),
        Finset.card_image_of_injOn h2]
    have hdisj_UR : Disjoint (S A (#A - 2)) R2 := by
      refine Finset.disjoint_left.2 fun x hxS hxR => ?_
      obtain ⟨t, ht, htx⟩ := Finset.mem_image.1 hxR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨m, hmc, hms⟩ := (mem_S_iff A (#A - 2) x).1 hxS
      let m' : ZMod N → ℕ := fun b => m b + if b = a then 2 else 0
      have hm'c : ∑ b ∈ A, m' b = #A := by
        simp only [m', Finset.sum_add_distrib, Finset.sum_ite_eq', ha, if_true, hmc]; omega
      have hm's : ∑ b ∈ A, (m' b : ZMod N) * b = p := by
        simp only [m', Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
          Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', ha, if_true, hms]
        rw [← htx]; ring
      have hbad := hA m' hm'c hm's a ha
      simp [m'] at hbad
    have hdisj_H : Disjoint UH (liftH R2) := Finset.disjoint_left.2 fun x hx1 hx2 =>
      Finset.disjoint_left.1 hdisj_UR (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
    have hUR_le : #(S A (#A - 2)) + #A ≤ Fintype.card H := by
      have := (UH ∪ liftH R2).card_le_univ
      rw [Finset.card_union_of_disjoint hdisj_H, hUH_card, hlift_card _ hR2_H, hR2_card] at this
      exact this
    have hS1_eq : #(S A (#A - 1)) = Fintype.card H - 1 := by omega
    have hUR_eq : #(S A (#A - 2)) + #A = Fintype.card H := by omega
    -- There is a missing element `y ∈ H \ liftH (S A (#A - 1))`!
    have hex_y : ∃ y : H, y ∉ liftH (S A (#A - 1)) := by
      by_contra hall; push Not at hall
      have : liftH (S A (#A - 1)) = Finset.univ := Finset.eq_univ_iff_forall.2 hall
      have hcard := congrArg Finset.card this
      rw [hlift_card _ (hS_mem_H _), Finset.card_univ] at hcard
      have : 1 ≤ Fintype.card H := by omega
      omega
    obtain ⟨y, hy_not⟩ := hex_y
    have hy_notS : y.1 ∉ S A (#A - 1) := fun h => hy_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    -- `Finset.univ \ UH = liftH R2`, and for every `a ∈ A`, `y - a ∉ S A (#A - 2)`, so `y - a ∈ R2`!
    have hcompl : Finset.univ \ UH = liftH R2 := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 hdisj_H hx⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hUH_card, hlift_card _ hR2_H, hR2_card]; omega
    have hsub_yA : A.image (fun a => y.1 - a) ⊆ R2 := by
      intro z hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      have hnotS2 : y.1 - a ∉ S A (#A - 2) := by
        intro hmem; apply hy_notS
        have hSsucc : S A (#A - 1) = (S A (#A - 2)).biUnion fun w => A.image fun b => w + b := by
          conv_lhs => rw [show #A - 1 = (#A - 2) + 1 by omega]
          rfl
        rw [hSsucc, Finset.mem_biUnion]
        exact ⟨y.1 - a, hmem, Finset.mem_image.2 ⟨a, ha, sub_add_cancel y.1 a⟩⟩
      have hmemH : y.1 - a ∈ H := H.sub_mem y.2 (hA_H a ha)
      have hmem_c : (⟨y.1 - a, hmemH⟩ : H) ∈ Finset.univ \ UH :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => hnotS2 (Finset.mem_filter.1 h).2⟩
      rw [hcompl] at hmem_c
      exact (Finset.mem_filter.1 hmem_c).2
    have heq_yA : A.image (fun a => y.1 - a) = R2 :=
      Finset.eq_of_subset_of_card_le hsub_yA (by
        rw [hR2_card, Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.1 h)])
    -- Hence `2 * A = (p - y.1) + A`, so `K A (#A - 1) = (p - y.1) + S A (#A - 2)`!
    have h2A_eq : A.image (fun a => (2 : ZMod N) * a) = A.image (fun a => (p - y.1) + a) := by
      have h1 : (A.image fun a => y.1 - a).image (fun z => p - z) = R2.image (fun z => p - z) :=
        congrArg (Finset.image fun z => p - z) heq_yA
      have hL : (A.image fun a => y.1 - a).image (fun z => p - z) = A.image (fun a => (p - y.1) + a) := by
        ext w; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨y.1 - a, ⟨a, ha, rfl⟩, by ring⟩
      have hR : R2.image (fun z => p - z) = A.image (fun a => (2 : ZMod N) * a) := by
        ext w; simp only [R2, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨p - 2 * a, ⟨2 * a, ⟨a, ha, rfl⟩, rfl⟩, by ring⟩
      rw [hL, hR] at h1; exact h1.symm
    have hK_eq : K A (#A - 1) = (S A (#A - 2)).image (fun z => (p - y.1) + z) := by
      have hS2 : S A (#A - 2) = (S A (#A - 3)).biUnion fun x => A.image fun a => x + a := by
        conv_lhs => rw [show #A - 2 = (#A - 3) + 1 by omega]
        rfl
      have hK_def : K A (#A - 1) = (A.image fun a => (2 : ZMod N) * a).biUnion fun t =>
          (S A (#A - 3)).image fun x => t + x := by
        simp only [K, show ¬ (#A - 1 < 2) by omega, ite_false, show #A - 1 - 2 = #A - 3 by omega]
      rw [hK_def, h2A_eq, hS2]
      ext w; simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, x, hx, rfl⟩
        exact ⟨x + a, ⟨x, hx, a, ha, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, rfl⟩
        exact ⟨(p - y.1) + a, ⟨a, ha, rfl⟩, x, hx, by ring⟩
    rw [hK_eq, Finset.card_image_of_injective _ (add_right_injective _)]

/-- **Unconditional `MLG_upto 5` (ZERO hypotheses!):** closes `n = 5, j = 4` via `mlg_last`! -/
theorem MLG_upto_five : MLG_upto 5 := by
  intro N _ A hA5 _ h0 hA h2 j hj4 hjn
  have hj_eq : j = #A - 1 := by omega
  subst hj_eq
  have h1 : #A - 1 - 1 = #A - 2 := by omega
  rw [h1]
  exact mlg_last h0 hA h2 (by omega)

/-- **Unconditional Milestone (`n ≤ 5`, ZERO hypotheses, ZERO `sorry`):** -/
theorem min_modulus_uncond_le_5 :
    ∀ n N : ℕ, 2 ≤ n → n ≤ 5 → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  root_of_MLG_upto MLG_upto_five

/-- **Strictly Narrowed Middle-Layer Hypothesis (`MLG_middle`, ONLY `4 ≤ j ≤ #A - 2`, i.e., `n ≥ 6`!):** -/
def MLG_middle : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    (0 : ZMod N) ∈ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    ∀ j : ℕ, 4 ≤ j → j + 2 ≤ #A → #(S A (j - 1)) ≤ #(K A j)

/-- **Tightened Main Conditional Reduction (`root_of_MLG_middle`):**
Fonollosa's Conjecture 1 follows with ZERO `sorry` and standard axioms ONLY from
`MLG_middle` (`4 ≤ j ≤ n - 2`, `n ≥ 6`)! -/
theorem root_of_MLG_middle (hMid : MLG_middle) :
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A := by
  apply root_of_MLG
  intro N _ A h0 hA h2 j hj4 hjn
  by_cases hlast : j = #A - 1
  · subst hlast
    rw [show #A - 1 - 1 = #A - 2 by omega]
    exact mlg_last h0 hA h2 (by omega)
  · exact hMid N A h0 hA h2 j hj4 (by omega)

/- Bonus Unconditional Closure of `n = 6` (`min_modulus_uncond_le_6`) & `MLG_small_middle` (`#A ≥ 7, N ≤ 2^#A - 1`) -/

private lemma zmod62_add_mod2 (x y : ZMod 62) :
    (x + y).val % 2 = (x.val + y.val) % 2 := by
  rw [ZMod.val_add]
  omega

private lemma zmod62_sum_mod2 (S : Finset (ZMod 62)) :
    (∑ a ∈ S, a).val % 2 = (#(S.filter fun a => a.val % 2 = 1)) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, zmod62_add_mod2, Finset.filter_insert]
    split_ifs with hpar
    · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).1)]
      omega
    · omega

/-- **Unconditional `MLG` at `n = 6, j = 4` for ALL `N ≤ 63` (`mlg_n6_small`):**
Closes both `(σ_3, e_3) = (0, 1)` (`N = 63`) via Sidon translate intersection and
`(σ_3, e_3) = (0, 0)` (`N = 62`) via elementary mod-2 parity counting + half-sum `2x = p`. -/
theorem mlg_n6_small {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA6 : #A = 6) (hNle : N ≤ 63) (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A)
    (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))) :
    #(S A 3) ≤ #(K A 4) := by
  classical
  have hS1 : S A 1 = A := by
    ext x; simp only [S, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image, exists_eq_left, zero_add]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  have hS2 : #(S A 2) = 21 := by
    rw [card_S_eq hA 2, card_K2 h2, hA6]; decide
  have hK3_ge : 21 ≤ #(K A 3) := by
    have := card_K3 hA h2; omega
  have hS3_eq : #(S A 3) = 20 + #(K A 3) := by
    rw [card_S_eq hA 3, hA6, show Nat.choose 6 3 = 20 by decide]
  have hdual3 : #(S A 3) + #(K A 3) ≤ N := by
    have h := card_S_add_card_K_le hA (j := 3) (by omega)
    rw [hA6] at h; simpa using h
  have hK3_eq : #(K A 3) = 21 := by omega
  have hS3_card : #(S A 3) = 41 := by omega
  have hN62 : N = 62 ∨ N = 63 := by omega
  have hS4_eq : #(S A 4) = 15 + #(K A 4) := by
    rw [card_S_eq hA 4, hA6, show Nat.choose 6 4 = 15 by decide]
  -- Complement sets `X = univ \ (p - S A 3)`, `Y = univ \ (p - S A 4)`, `D = 2 * A`, `H = X \ K A 3`.
  let p : ZMod N := ∑ a ∈ A, a
  let D : Finset (ZMod N) := A.image fun a => (2 : ZMod N) * a
  have hD_card : #D = 6 := by rw [Finset.card_image_of_injOn h2, hA6]
  let X : Finset (ZMod N) := Finset.univ \ (S A 3).image fun s => p - s
  let Y : Finset (ZMod N) := Finset.univ \ (S A 4).image fun s => p - s
  have hsub_inj : Function.Injective (fun s : ZMod N => p - s) := fun _ _ h => sub_right_inj.1 h
  have hX_card : #X = N - 41 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_image_of_injective _ hsub_inj, hS3_card]
  have hY_card : #Y = N - #(S A 4) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_image_of_injective _ hsub_inj]
  have hK3_eq_DA : K A 3 = D.biUnion fun d => A.image fun a => d + a := by
    simp only [K, show ¬ (3 < 2) by omega, ite_false, show 3 - 2 = 1 by omega, hS1, D]
  have hK3_sub_X : K A 3 ⊆ X := by
    intro z hz
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨s, hs, hsz⟩ := Finset.mem_image.1 hmem
    rw [hK3_eq_DA, Finset.mem_biUnion] at hz
    obtain ⟨d, hd, hza⟩ := hz
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨a₁, ha₁, hda⟩ := Finset.mem_image.1 hza
    obtain ⟨m, hmc, hms⟩ := (mem_S_iff A 3 s).1 hs
    let m' : ZMod N → ℕ := fun b => m b + (if b = a₀ then 2 else 0) + (if b = a₁ then 1 else 0)
    have hm'c : ∑ b ∈ A, m' b = 6 := by
      simp only [m', Finset.sum_add_distrib, Finset.sum_ite_eq', ha₀, ha₁, if_true, hmc]
    have hm's : ∑ b ∈ A, (m' b : ZMod N) * b = p := by
      simp only [m', Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ha₀, ha₁,
        if_true, hms]
      linear_combination hda - hsz
    have hbad := hA m' (by rw [hA6]; exact hm'c) hm's a₀ ha₀
    simp only [m', if_true] at hbad; omega
  have hD_sub_Y : D ⊆ Y := by
    intro d hd
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨s, hs, hsd⟩ := Finset.mem_image.1 hmem
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨m, hmc, hms⟩ := (mem_S_iff A 4 s).1 hs
    let m' : ZMod N → ℕ := fun b => m b + (if b = a₀ then 2 else 0)
    have hm'c : ∑ b ∈ A, m' b = 6 := by
      simp only [m', Finset.sum_add_distrib, Finset.sum_ite_eq', ha₀, if_true, hmc]
    have hm's : ∑ b ∈ A, (m' b : ZMod N) * b = p := by
      simp only [m', Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
        Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', ha₀, if_true, hms]
      linear_combination -hsd
    have hbad := hA m' (by rw [hA6]; exact hm'c) hm's a₀ ha₀
    simp only [m', if_true] at hbad; omega
  have hYA_sub_X : ∀ y ∈ Y, A.image (fun a => y + a) ⊆ X := by
    intro y hy z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨s, hs, hsy⟩ := Finset.mem_image.1 hmem
    apply (Finset.mem_sdiff.1 hy).2
    refine Finset.mem_image.2 ⟨s + a, ?_, by linear_combination hsy⟩
    have hS4 : S A 4 = (S A 3).biUnion fun w => A.image fun b => w + b := rfl
    rw [hS4, Finset.mem_biUnion]
    exact ⟨s, hs, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩
  let H : Finset (ZMod N) := X \ K A 3
  have hH_card : #H = N - 62 := by
    rw [Finset.card_sdiff_of_subset hK3_sub_X, hX_card, hK3_eq]; omega
  -- Sidon translate intersection: for `u ≠ v`, `|((u + A) ∩ (v + A))| ≤ 1`.
  have htrans_inter : ∀ u v : ZMod N, u ≠ v →
      #((A.image fun a => u + a) ∩ (A.image fun a => v + a)) ≤ 1 := by
    intro u v huv
    rw [Finset.card_le_one]
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz₁).1
    obtain ⟨b₁, hb₁, hb₁eq⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz₁).2
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz₂).1
    obtain ⟨b₂, hb₂, hb₂eq⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz₂).2
    have hsum : a₁ + b₂ = a₂ + b₁ := by linear_combination -hb₁eq + hb₂eq
    rcases pair_sum_inj hA h2 ha₁ hb₂ ha₂ hb₁ hsum with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exfalso; apply huv; linear_combination -hb₁eq
  -- Multiplicity of `z` in `D + A`.
  let mult (z : ZMod N) : ℕ := #(D.filter fun d => z ∈ A.image fun a => d + a)
  have hmult_pos : ∀ z ∈ K A 3, 1 ≤ mult z := by
    intro z hz
    rw [hK3_eq_DA, Finset.mem_biUnion] at hz
    obtain ⟨d, hd, hzd⟩ := hz
    exact Finset.card_pos.2 ⟨d, Finset.mem_filter.2 ⟨hd, hzd⟩⟩
  have hsum_mult : ∑ z ∈ K A 3, mult z = 36 := by
    have hswap : ∑ z ∈ K A 3, #(D.filter fun d => z ∈ A.image fun a => d + a) =
        ∑ d ∈ D, #((K A 3).filter fun z => z ∈ A.image fun a => d + a) := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ d ∈ D, #((K A 3).filter fun z => z ∈ A.image fun a => d + a) = 6 := by
      intro d hd
      have hsub : A.image (fun a => d + a) ⊆ K A 3 := by
        intro z hz; rw [hK3_eq_DA, Finset.mem_biUnion]; exact ⟨d, hd, hz⟩
      have heq : (K A 3).filter (fun z => z ∈ A.image fun a => d + a) = A.image fun a => d + a := by
        ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [heq, Finset.card_image_of_injective _ (add_right_injective d), hA6]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hD_card]; decide
  have hsum_pair : ∑ z ∈ K A 3, mult z * (mult z - 1) ≤ 30 := by
    have hpair_eq : ∀ z ∈ K A 3, mult z * (mult z - 1) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D.erase d₁,
          if z ∈ (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a) then 1 else 0 := by
      intro z _
      let Dz := D.filter fun d => z ∈ A.image fun a => d + a
      have h1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D.erase d₁,
          (if z ∈ (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a) then 1 else 0) =
          ∑ d₁ ∈ Dz, #(Dz.erase d₁) := by
        symm
        rw [show ∑ d₁ ∈ Dz, #(Dz.erase d₁) =
            ∑ d₁ ∈ D, if z ∈ A.image fun a => d₁ + a then #(Dz.erase d₁) else 0 from
          Finset.sum_filter _ _]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        split_ifs with hz1
        · rw [← Finset.card_filter]
          congr 1; ext d₂
          simp only [Dz, Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
          tauto
        · symm; refine Finset.sum_eq_zero fun d₂ _ => ?_
          rw [if_neg]; intro hmem; exact hz1 (Finset.mem_inter.1 hmem).1
      rw [h1]
      have h2' : ∀ d₁ ∈ Dz, #(Dz.erase d₁) = #Dz - 1 := fun d₁ hd₁ => Finset.card_erase_of_mem hd₁
      rw [Finset.sum_congr rfl h2', Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hpair_eq]
    rw [Finset.sum_comm]
    have hswap2 : (∑ d₁ ∈ D, ∑ z ∈ K A 3, ∑ d₂ ∈ D.erase d₁,
        if z ∈ (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a) then 1 else 0) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D.erase d₁,
          #((K A 3).filter fun z => z ∈ (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a)) := by
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => by rw [Finset.card_filter]
    rw [hswap2]
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D.erase d₁,
            #((K A 3).filter fun z => z ∈ (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a))
        ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D.erase d₁, 1 := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hne : d₁ ≠ d₂ := (Finset.mem_erase.1 hd₂).1.symm
          have hsub : ((K A 3).filter fun z => z ∈ (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a)) ⊆
              (A.image fun a => d₁ + a) ∩ (A.image fun a => d₂ + a) :=
            fun z hz => (Finset.mem_filter.1 hz).2
          exact le_trans (Finset.card_le_card hsub) (htrans_inter d₁ d₂ hne)
      _ = 30 := by
          have hterm : ∀ d₁ ∈ D, ∑ _d₂ ∈ D.erase d₁, (1 : ℕ) = 5 := fun d₁ hd₁ => by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hd₁, hD_card]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hD_card]; decide
  -- Exact identity: `(mult z - 1) * (mult z - 2) = 0` for ALL `z ∈ K A 3`!
  have hmult_le2 : ∀ z ∈ K A 3, mult z = 1 ∨ mult z = 2 := by
    have hid : ∀ z ∈ K A 3, 2 * mult z + (mult z - 1) * (mult z - 2) = mult z * (mult z - 1) + 2 := by
      intro z hz
      have h1 : 1 ≤ mult z := hmult_pos z hz
      rcases (show mult z = 1 ∨ mult z ≥ 2 by omega) with h | h
      · rw [h]
      · zify [h1, h, show 1 ≤ mult z by omega]; ring
    have hsum_id := Finset.sum_congr rfl hid
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, hK3_eq, hsum_mult] at hsum_id
    have hzero : ∑ z ∈ K A 3, (mult z - 1) * (mult z - 2) = 0 := by omega
    intro z hz
    have hterm0 : (mult z - 1) * (mult z - 2) = 0 :=
      (Finset.sum_eq_zero_iff.1 hzero) z hz
    have h1 := hmult_pos z hz
    rcases mul_eq_zero.1 hterm0 with h | h <;> omega
  let P : Finset (ZMod N) := (K A 3).filter fun z => mult z = 1
  have hP_card : #P = 6 := by
    have hsplit : ∑ z ∈ K A 3, mult z =
        ∑ z ∈ P, mult z + ∑ z ∈ K A 3 \ P, mult z := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : ∑ z ∈ P, mult z = #P := by
      calc ∑ z ∈ P, mult z = ∑ _z ∈ P, 1 := Finset.sum_congr rfl fun z hz => (Finset.mem_filter.1 hz).2
        _ = #P := by simp
    have h2' : ∑ z ∈ K A 3 \ P, mult z = 2 * #(K A 3 \ P) := by
      calc ∑ z ∈ K A 3 \ P, mult z = ∑ _z ∈ K A 3 \ P, 2 := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hzK := (Finset.mem_sdiff.1 hz).1
            have hne1 : mult z ≠ 1 := fun h => (Finset.mem_sdiff.1 hz).2 (Finset.mem_filter.2 ⟨hzK, h⟩)
            rcases hmult_le2 z hzK with h | h
            · exact absurd h hne1
            · exact h
        _ = 2 * #(K A 3 \ P) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsdiff : #(K A 3 \ P) = 21 - #P := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hK3_eq]
    have hPle : #P ≤ 21 := by rw [← hK3_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Key lower bound: for `y ∈ Y \ D`, `T = y + A` satisfies `6 ≤ #(T ∩ P) + 2 * #(T ∩ H)`!
  have hT_bound : ∀ y ∈ Y \ D,
      6 ≤ #((A.image fun a => y + a) ∩ P) + 2 * #((A.image fun a => y + a) ∩ H) := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_sdiff.1 hy).1
    have hyD : y ∉ D := (Finset.mem_sdiff.1 hy).2
    let T := A.image fun a => y + a
    have hT_card : #T = 6 := by rw [Finset.card_image_of_injective _ (add_right_injective y), hA6]
    have hT_sub_X : T ⊆ X := hYA_sub_X y hyY
    have hT_split : #(T ∩ K A 3) + #(T ∩ H) = 6 := by
      have hunion : (T ∩ K A 3) ∪ (T ∩ H) = T := by
        ext z; simp only [H, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz; by_cases hK : z ∈ K A 3
          · exact Or.inl ⟨hz, hK⟩
          · exact Or.inr ⟨hz, hT_sub_X hz, hK⟩
      have hdisj : Disjoint (T ∩ K A 3) (T ∩ H) :=
        Finset.disjoint_left.2 fun z h1 h2 => (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).2).2 (Finset.mem_inter.1 h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hT_card]
    have hsum_le : ∑ z ∈ T ∩ K A 3, mult z ≤ 6 := by
      have hswap : ∑ z ∈ T ∩ K A 3, #(D.filter fun d => z ∈ A.image fun a => d + a) =
          ∑ d ∈ D, #((T ∩ K A 3).filter fun z => z ∈ A.image fun a => d + a) := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc ∑ d ∈ D, #((T ∩ K A 3).filter fun z => z ∈ A.image fun a => d + a)
          ≤ ∑ _d ∈ D, 1 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hne : y ≠ d := fun h => hyD (h ▸ hd)
            have hsub : ((T ∩ K A 3).filter fun z => z ∈ A.image fun a => d + a) ⊆
                T ∩ (A.image fun a => d + a) := fun z hz =>
              Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (Finset.mem_filter.1 hz).1).1, (Finset.mem_filter.1 hz).2⟩
            exact le_trans (Finset.card_le_card hsub) (htrans_inter y d hne)
        _ = 6 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hD_card]
    have hTP_sub : T ∩ P ⊆ T ∩ K A 3 :=
      Finset.inter_subset_inter_left (Finset.filter_subset _ _)
    have hsum_ge : 2 * #(T ∩ K A 3) - #(T ∩ P) = ∑ z ∈ T ∩ K A 3, mult z := by
      have hsp : ∑ z ∈ T ∩ K A 3, mult z =
          ∑ z ∈ T ∩ P, mult z + ∑ z ∈ (T ∩ K A 3) \ (T ∩ P), mult z := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTP_sub]
      have h1 : ∑ z ∈ T ∩ P, mult z = #(T ∩ P) := by
        calc ∑ z ∈ T ∩ P, mult z = ∑ _z ∈ T ∩ P, 1 :=
              Finset.sum_congr rfl fun z hz => (Finset.mem_filter.1 (Finset.mem_inter.1 hz).2).2
          _ = #(T ∩ P) := by simp
      have h2' : ∑ z ∈ (T ∩ K A 3) \ (T ∩ P), mult z = 2 * #((T ∩ K A 3) \ (T ∩ P)) := by
        calc ∑ z ∈ (T ∩ K A 3) \ (T ∩ P), mult z = ∑ _z ∈ (T ∩ K A 3) \ (T ∩ P), 2 := by
              refine Finset.sum_congr rfl fun z hz => ?_
              have hzTK := (Finset.mem_sdiff.1 hz).1
              have hzK := (Finset.mem_inter.1 hzTK).2
              have hne1 : mult z ≠ 1 := fun h =>
                (Finset.mem_sdiff.1 hz).2 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hzTK).1, Finset.mem_filter.2 ⟨hzK, h⟩⟩)
              rcases hmult_le2 z hzK with h | h
              · exact absurd h hne1
              · exact h
          _ = 2 * #((T ∩ K A 3) \ (T ∩ P)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsd := Finset.card_sdiff_of_subset hTP_sub
      have hle := Finset.card_le_card hTP_sub
      omega
    have hle := Finset.card_le_card hTP_sub
    change 6 ≤ #(T ∩ P) + 2 * #(T ∩ H)
    omega
  -- Split into `N = 63` (`#H = 1`) and `N = 62` (`#H = 0`)!
  rcases hN62 with rfl | rfl
  · -- Case `N = 62`, `#H = 0`: show `Y \ D = ∅`, hence `#Y = 6`, `#(S A 4) = 56`, `#(K A 4) = 41`!
    have hYD_empty : Y \ D = ∅ := by
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hH0 : H = ∅ := Finset.card_eq_zero.1 hH_card
      have hTb := hT_bound y hy
      rw [hH0, Finset.inter_empty, Finset.card_empty, mul_zero, add_zero] at hTb
      let T := A.image fun a => y + a
      have hTbT : 6 ≤ #(T ∩ P) := hTb
      have hT_eq_P : P = T := by
        have hsub1 : T ∩ P ⊆ P := Finset.inter_subset_right
        have hsub2 : T ∩ P ⊆ T := Finset.inter_subset_left
        have hT_card : #T = 6 := by rw [Finset.card_image_of_injective _ (add_right_injective y), hA6]
        have h1 : T ∩ P = P := Finset.eq_of_subset_of_card_le hsub1 (by omega)
        have h2' : T ∩ P = T := Finset.eq_of_subset_of_card_le hsub2 (by omega)
        rw [← h1, h2']
      -- Count odd residues in `D + A` vs `P = y + A` in `ZMod 62`!
      let o : ℕ := #(A.filter fun a => a.val % 2 = 1)
      have hD_even : ∀ d ∈ D, d.val % 2 = 0 := by
        intro d hd; obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hd
        rw [two_mul, zmod62_add_mod2]; omega
      have hsum_odd : ∑ z ∈ (K A 3).filter (fun z => z.val % 2 = 1), mult z = 6 * o := by
        have hswap : ∑ z ∈ (K A 3).filter (fun z => z.val % 2 = 1),
            #(D.filter fun d => z ∈ A.image fun a => d + a) =
            ∑ d ∈ D, #(((K A 3).filter (fun z => z.val % 2 = 1)).filter fun z => z ∈ A.image fun a => d + a) := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]
        have hterm : ∀ d ∈ D,
            #(((K A 3).filter (fun z => z.val % 2 = 1)).filter fun z => z ∈ A.image fun a => d + a) = o := by
          intro d hd
          have hsub : A.image (fun a => d + a) ⊆ K A 3 := fun z hz => by
            rw [hK3_eq_DA, Finset.mem_biUnion]; exact ⟨d, hd, hz⟩
          have heq : ((K A 3).filter (fun z => z.val % 2 = 1)).filter (fun z => z ∈ A.image fun a => d + a) =
              (A.filter fun a => a.val % 2 = 1).image (fun a => d + a) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨_, hzodd⟩, a, ha, rfl⟩
              refine ⟨a, ⟨ha, ?_⟩, rfl⟩
              have hd0 := hD_even d hd
              rw [zmod62_add_mod2] at hzodd; omega
            · rintro ⟨a, ⟨ha, haodd⟩, rfl⟩
              refine ⟨⟨hsub (Finset.mem_image.2 ⟨a, ha, rfl⟩), ?_⟩, a, ha, rfl⟩
              have hd0 := hD_even d hd
              rw [zmod62_add_mod2]; omega
          rw [heq, Finset.card_image_of_injective _ (add_right_injective d)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hD_card]
      have hPodd_even : (#(P.filter fun z => z.val % 2 = 1)) % 2 = 0 := by
        let Kodd := (K A 3).filter fun z => z.val % 2 = 1
        let Podd := P.filter fun z => z.val % 2 = 1
        have hPodd_sub : Podd ⊆ Kodd := Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hsp : ∑ z ∈ Kodd, mult z = ∑ z ∈ Podd, mult z + ∑ z ∈ Kodd \ Podd, mult z := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPodd_sub]
        have h1 : ∑ z ∈ Podd, mult z = #Podd := by
          calc ∑ z ∈ Podd, mult z = ∑ _z ∈ Podd, 1 :=
                Finset.sum_congr rfl fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
            _ = #Podd := by simp
        have h2' : ∑ z ∈ Kodd \ Podd, mult z = 2 * #(Kodd \ Podd) := by
          calc ∑ z ∈ Kodd \ Podd, mult z = ∑ _z ∈ Kodd \ Podd, 2 := by
                refine Finset.sum_congr rfl fun z hz => ?_
                have hzK := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hz).1).1
                have hzodd := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hz).1).2
                have hne1 : mult z ≠ 1 := fun h =>
                  (Finset.mem_sdiff.1 hz).2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hzK, h⟩, hzodd⟩)
                rcases hmult_le2 z hzK with h | h
                · exact absurd h hne1
                · exact h
            _ = 2 * #(Kodd \ Podd) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        change #Podd % 2 = 0
        have hsum_Kodd : ∑ z ∈ Kodd, mult z = 6 * o := hsum_odd
        omega
      -- Compare `#(P.filter odd)` with `o` using `P = y + A`!
      have ho_even : o % 2 = 0 := by
        rw [hT_eq_P] at hPodd_even
        rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
        · have heq : (T.filter fun z => z.val % 2 = 1) = (A.filter fun a => a.val % 2 = 1).image (fun a => y + a) := by
            ext z; simp only [T, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hz⟩; rw [zmod62_add_mod2] at hz; exact ⟨a, ⟨ha, by omega⟩, rfl⟩
            · rintro ⟨a, ⟨ha, ha1⟩, rfl⟩; refine ⟨⟨a, ha, rfl⟩, ?_⟩; rw [zmod62_add_mod2]; omega
          rw [heq, Finset.card_image_of_injective _ (add_right_injective y)] at hPodd_even
          exact hPodd_even
        · have heq : (T.filter fun z => z.val % 2 = 1) = (A.filter fun a => a.val % 2 = 0).image (fun a => y + a) := by
            ext z; simp only [T, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hz⟩; rw [zmod62_add_mod2] at hz; exact ⟨a, ⟨ha, by omega⟩, rfl⟩
            · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩; refine ⟨⟨a, ha, rfl⟩, ?_⟩; rw [zmod62_add_mod2]; omega
          have hsplitA : #(A.filter fun a => a.val % 2 = 0) + o = 6 := by
            have hd : Disjoint (A.filter fun a => a.val % 2 = 0) (A.filter fun a => a.val % 2 = 1) :=
              Finset.disjoint_filter.2 fun _ _ h0 h1 => by omega
            have hu : (A.filter fun a => a.val % 2 = 0) ∪ (A.filter fun a => a.val % 2 = 1) = A := by
              ext a; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro ha; rcases Nat.mod_two_eq_zero_or_one a.val with h | h
                · exact Or.inl ⟨ha, h⟩
                · exact Or.inr ⟨ha, h⟩
            rw [← Finset.card_union_of_disjoint hd, hu, hA6]
          rw [heq, Finset.card_image_of_injective _ (add_right_injective y)] at hPodd_even
          omega
      have hp_even : p.val % 2 = 0 := by rw [zmod62_sum_mod2]; exact ho_even
      let x : ZMod 62 := ((p.val / 2 : ℕ) : ZMod 62)
      have h2x : (2 : ZMod 62) * x = p := by
        have hnat : (2 * (p.val / 2) : ℕ) = p.val := by omega
        calc (2 : ZMod 62) * x = ((2 * (p.val / 2) : ℕ) : ZMod 62) := by push_cast; rfl
          _ = (p.val : ZMod 62) := by rw [hnat]
          _ = p := ZMod.natCast_zmod_val p
      have hx_notS3 : x ∉ S A 3 := by
        intro hxS
        obtain ⟨m, hmc, hms⟩ := (mem_S_iff A 3 x).1 hxS
        let m' : ZMod 62 → ℕ := fun b => 2 * m b
        have hm'c : ∑ b ∈ A, m' b = 6 := by rw [← Finset.mul_sum, hmc]; norm_num
        have hm's : ∑ b ∈ A, (m' b : ZMod 62) * b = p := by
          calc ∑ b ∈ A, (m' b : ZMod 62) * b
              = (2 : ZMod 62) * ∑ b ∈ A, (m b : ZMod 62) * b := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by dsimp [m']; push_cast; ring
            _ = (2 : ZMod 62) * x := by rw [hms]
            _ = p := h2x
        have hbad := hA m' (by rw [hA6]; exact hm'c) hm's 0 h0
        dsimp [m'] at hbad; omega
      have hx_in_H : x ∈ H := by
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmem => ?_⟩, fun hxK => ?_⟩
        · obtain ⟨s, hs, hsx⟩ := Finset.mem_image.1 hmem
          have hseq : s = x := by linear_combination -hsx - h2x
          exact hx_notS3 (hseq ▸ hs)
        · rw [hK3_eq_DA, Finset.mem_biUnion] at hxK
          obtain ⟨d, hd, hza⟩ := hxK
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 hd
          obtain ⟨a₂, ha₂, hxda⟩ := Finset.mem_image.1 hza
          apply hx_notS3
          rw [mem_S_iff]
          refine ⟨fun b => (if b = a₁ then 2 else 0) + (if b = a₂ then 1 else 0), ?_, ?_⟩
          · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ha₁, ha₂, if_true]
          · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_ofNat,
              Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ha₁, ha₂, if_true]
            linear_combination hxda
      rw [hH0] at hx_in_H; exact Finset.notMem_empty x hx_in_H
    have hY_eq_D : Y = D := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hYD_empty) hD_sub_Y
    have hY6 : #Y = 6 := by rw [hY_eq_D, hD_card]
    have hS4le : #(S A 4) ≤ 62 := by have := (S A 4).card_le_univ; rwa [ZMod.card] at this
    omega
  · -- Case `N = 63`, `#H = 1`: show `#(Y \ D) ≤ 1`, hence `#Y ≤ 7`, `#(S A 4) ≥ 56`, `#(K A 4) ≥ 41`!
    have hYD_le1 : #(Y \ D) ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      by_contra hne
      have h1 := hT_bound y₁ hy₁
      have h2' := hT_bound y₂ hy₂
      have hH1 : #((A.image fun a => y₁ + a) ∩ H) ≤ 1 := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A.image fun a => y₁ + a) (s₂ := H)); omega
      have hH2 : #((A.image fun a => y₂ + a) ∩ H) ≤ 1 := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A.image fun a => y₂ + a) (s₂ := H)); omega
      let P1 := (A.image fun a => y₁ + a) ∩ P
      let P2 := (A.image fun a => y₂ + a) ∩ P
      have hP1 : 4 ≤ #P1 := by change 4 ≤ #((A.image fun a => y₁ + a) ∩ P); omega
      have hP2 : 4 ≤ #P2 := by change 4 ≤ #((A.image fun a => y₂ + a) ∩ P); omega
      have hu : #(P1 ∪ P2) ≤ 6 := by
        have hsub : P1 ∪ P2 ⊆ P := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have := Finset.card_le_card hsub; omega
      have hci := Finset.card_union_add_card_inter P1 P2
      have hinter2 : 2 ≤ #(P1 ∩ P2) := by omega
      have hsubI : P1 ∩ P2 ⊆ (A.image fun a => y₁ + a) ∩ (A.image fun a => y₂ + a) :=
        Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left
      have hle1 := htrans_inter y₁ y₂ hne
      have := Finset.card_le_card hsubI
      omega
    have hY_le7 : #Y ≤ 7 := by
      have hu := Finset.union_sdiff_of_subset hD_sub_Y
      have hcard := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, hD_card] at hcard
      omega
    have hS4le : #(S A 4) ≤ 63 := by have := (S A 4).card_le_univ; rwa [ZMod.card] at this
    omega

/-- **Unconditional `MLG_upto 6` (ZERO hypotheses, ZERO finite enumeration for `n = 6`!):** -/
theorem MLG_upto_six : MLG_upto 6 := by
  intro N _ A hA6 hNle h0 hA h2 j hj4 hjn
  by_cases hlast : j = #A - 1
  · subst hlast
    rw [show #A - 1 - 1 = #A - 2 by omega]
    exact mlg_last h0 hA h2 (by omega)
  · have hcard6 : #A = 6 := by omega
    have hj4eq : j = 4 := by omega
    subst hj4eq
    have hN63 : N ≤ 63 := by rw [hcard6] at hNle; norm_num at hNle; exact hNle
    exact mlg_n6_small hcard6 hN63 h0 hA h2

/-- **UNCONDITIONAL MILESTONE (`n ≤ 6`, ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`!):** -/
theorem min_modulus_uncond_le_6 :
    ∀ n N : ℕ, 2 ≤ n → n ≤ 6 → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  root_of_MLG_upto MLG_upto_six

/-- **Strictly Narrowed Remaining Open Frontier (`MLG_small_middle`):**
ONLY `#A ≥ 7`, `4 ≤ j ≤ #A - 2`, AND small modulus `N ≤ 2 ^ #A - 1`! -/
def MLG_small_middle : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    7 ≤ #A → N ≤ 2 ^ #A - 1 → (0 : ZMod N) ∈ A → IsValidMod A →
    Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    ∀ j : ℕ, 4 ≤ j → j + 2 ≤ #A → #(S A (j - 1)) ≤ #(K A j)

/-- **Tightest Main Conditional Reduction (`root_of_MLG_small_middle`):**
Fonollosa's Conjecture 1 follows with ZERO `sorry` and standard axioms ONLY from
`MLG_small_middle` (`#A ≥ 7`, `4 ≤ j ≤ #A - 2`, `N ≤ 2 ^ #A - 1`)! -/
theorem root_of_MLG_small_middle (hSM : MLG_small_middle) :
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A := by
  intro n N hn hN hlt A hcard
  refine root_of_MLG_upto ?_ n N hn le_rfl hN hlt A hcard
  intro M _ B _ hMle h0 hB h2 j hj4 hjn
  by_cases h6 : #B ≤ 6
  · exact MLG_upto_six M B h6 hMle h0 hB h2 j hj4 hjn
  · by_cases hlast : j = #B - 1
    · subst hlast
      rw [show #B - 1 - 1 = #B - 2 by omega]
      exact mlg_last h0 hB h2 (by omega)
    · exact hSM M B (by omega) hMle h0 hB h2 j hj4 (by omega)

/- ## 11. Half-Layer Complement Reduction (`MLG_half_small`), `n ≤ 8` from `j = 4`, & Hypercube Foundation -/

/-- **Half-Layer Small-Modulus MLG (`MLG_half_small`):**
ONLY `7 ≤ #A`, `N ≤ 2 ^ #A - 1`, `N` odd OR `A` balanced (`e, o ≥ 2`, excluding `Z_{2^n - 2}`!),
and **ONLY the lower half of layers `4 ≤ j ≤ (#A + 1) / 2`** (`⌈n / 2⌉`)! -/
def MLG_half_small : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    7 ≤ #A → N ≤ 2 ^ #A - 1 →
    (N % 2 = 1 ∨ (2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧ 2 ≤ #(A.filter fun a => a.val % 2 = 1))) →
    (0 : ZMod N) ∈ A → IsValidMod A →
    Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    ∀ j : ℕ, 4 ≤ j → j ≤ (#A + 1) / 2 → #(S A (j - 1)) ≤ #(K A j)

lemma card_S_ge_of_half {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hstep_all : ∀ j : ℕ, 4 ≤ j → j ≤ (#A + 1) / 2 → #(S A (j - 1)) ≤ #(K A j))
    (hA : IsValidMod A) (h2 : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    (d : ℕ) (hd : 3 ≤ (#A + 1) / 2 → #(S A 2) + d ≤ #(K A 3)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ (#A + 1) / 2 → Fsum #A j + (if 3 ≤ j then d else 0) ≤ #(S A j) := by
  intro j hj1 hjh
  induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [Fsum, card_S1]
    · rcases k with _ | k
      · have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
        simp [Fsum, Nat.choose_one_right]; omega
      · rcases k with _ | k
        · have hS3 : #(S A 3) = Nat.choose #A 3 + #(K A 3) := card_S_eq hA 3
          have hS2 : #(S A 2) = Nat.choose #A 2 + #A := by rw [card_S_eq hA 2, card_K2 h2]
          have hd' := hd hjh
          simp [Fsum, Nat.choose_one_right] at *
          omega
        · have hprev := ih (by omega) (by omega)
          have hstep := hstep_all (k + 4) (by omega) hjh
          have hS := card_S_eq hA (k + 4)
          change Fsum #A (k + 3) + (if 3 ≤ k + 3 then d else 0) ≤ #(S A (k + 3)) at hprev
          change Fsum #A (k + 4) + (if 3 ≤ k + 4 then d else 0) ≤ #(S A (k + 4))
          simp only [show k + 4 - 1 = k + 3 by omega] at hstep
          simp only [show 3 ≤ k + 3 by omega, show 3 ≤ k + 4 by omega, ite_true] at hprev ⊢
          have hF : Fsum #A (k + 4) = Fsum #A (k + 3) + Nat.choose #A (k + 4) := rfl
          rw [hF]
          omega

/-- **All odd moduli follow from lower-half layers only (`4 ≤ j ≤ ⌈n/2⌉`, `N ≤ 2^n - 1`):** -/
theorem odd_of_MLG_half_small (hH : MLG_half_small) :
    ∀ n N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1 := by
  classical
  intro n N hodd A hcard hA
  by_cases hn : n ≤ 6
  · exact odd_uncond_le_6 n N hn hodd A hcard hA
  · have : NeZero N := ⟨by omega⟩
    obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    let B := A.image fun a => a + (-a₀)
    have hBcard : #B = n := by rw [Finset.card_image_of_injective _ (add_left_injective _), hcard]
    have hB0 : (0 : ZMod N) ∈ B := Finset.mem_image.2 ⟨a₀, ha₀, add_neg_cancel a₀⟩
    have hBvalid : IsValidMod B := isValidMod_translate (-a₀) hA
    have h2inj : Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)) := by
      intro x _ y _ hxy
      have hcop : Nat.Coprime 2 N := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
      exact ((ZMod.isUnit_iff_coprime 2 N).2 hcop).mul_left_cancel hxy
    by_contra hltN; push Not at hltN
    have hNle : N ≤ 2 ^ #B - 1 := by rw [hBcard]; omega
    have hlayer := card_S_ge_of_half
      (hH N B (by omega) hNle (Or.inl hodd) hB0 hBvalid h2inj) hBvalid h2inj 0
      (fun _ => by simpa using card_K3 hBvalid h2inj)
    let j := n / 2
    have hL1 := hlayer j (by omega) (by rw [hBcard]; omega)
    have hL2 := hlayer (n - j) (by omega) (by rw [hBcard]; omega)
    rw [hBcard] at hL1 hL2
    simp only [ite_self, add_zero] at hL1 hL2
    have hdual : #(S B j) + #(S B (n - j)) ≤ N + Nat.choose n j := by
      have h1 := card_S_add_card_K_le hBvalid (j := j) (by omega)
      have h2 := card_S_eq hBvalid (#B - j)
      rw [hBcard] at h1 h2
      rw [Nat.choose_symm (by omega : j ≤ n)] at h2
      omega
    have hsym := Fsum_add_symm n j (by omega)
    have hpow2 : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n); omega
    have hge : 2 ^ n - 2 ≤ N := by omega
    have h2ev : 2 ^ n % 2 = 0 := by have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega); omega
    omega

/-- **All balanced even moduli without antipodal pairs follow from lower-half layers only:** -/
theorem bal_no_anti_of_MLG_half_small (hH : MLG_half_small) :
    ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      4 ≤ #A → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M := by
  classical
  intro M hM A h4 h0 h2 he ho hA
  by_cases h6 : #A ≤ 6
  · exact bal_no_anti_of_MLG_upto MLG_upto_six M hM A h6 h4 h0 h2 he ho hA
  · have : NeZero (2 * M) := ⟨by omega⟩
    have hsurp : #(S A 2) + 1 ≤ #(K A 3) := card_K3_balanced_even hM hA h2 he ho
    by_contra hltM; push Not at hltM
    have hNle : 2 * M ≤ 2 ^ #A - 1 := by omega
    have hlayer := card_S_ge_of_half
      (hH (2 * M) A (by omega) hNle (Or.inr ⟨he, ho⟩) h0 hA h2) hA h2 1 (fun _ => hsurp)
    let j := #A / 2
    have hj3 : 3 ≤ j := by omega
    have hnj3 : 3 ≤ #A - j := by omega
    have hL1 := hlayer j (by omega) (by omega)
    have hL2 := hlayer (#A - j) (by omega) (by omega)
    simp only [hj3, hnj3, ite_true] at hL1 hL2
    have hdual : #(S A j) + #(S A (#A - j)) ≤ 2 * M + Nat.choose #A j := by
      have h1 := card_S_add_card_K_le hA (j := j) (by omega)
      have h2' := card_S_eq hA (#A - j)
      rw [Nat.choose_symm (by omega : j ≤ #A)] at h2'
      omega
    have hsym := Fsum_add_symm #A j (by omega)
    have hpow2 : 2 ≤ 2 ^ #A := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ #A); omega
    omega

/-- **Single-Layer `j = 4` Hypothesis for `n ∈ {7, 8}` (`MLG_j4_le_8`):**
Closing only `j = 4` (`#(S A 3) ≤ #(K A 4)`) immediately proves both the odd-modulus bound
and the balanced-even (no antipodal pair) bound for all `n ≤ 8`. -/
def MLG_j4_le_8 : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    7 ≤ #A → #A ≤ 8 → N ≤ 2 ^ #A - 1 →
    (N % 2 = 1 ∨ (2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧ 2 ≤ #(A.filter fun a => a.val % 2 = 1))) →
    (0 : ZMod N) ∈ A → IsValidMod A →
    Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    #(S A 3) ≤ #(K A 4)

theorem odd_le_8_of_j4 (h4 : MLG_j4_le_8) :
    ∀ n N : ℕ, n ≤ 8 → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n → IsValidMod A → 2 ^ n ≤ N + 1 := by
  classical
  intro n N hn8 hodd A hcard hA
  by_cases hn6 : n ≤ 6
  · exact odd_uncond_le_6 n N hn6 hodd A hcard hA
  · have : NeZero N := ⟨by omega⟩
    obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    let B := A.image fun a => a + (-a₀)
    have hBcard : #B = n := by rw [Finset.card_image_of_injective _ (add_left_injective _), hcard]
    have hB0 : (0 : ZMod N) ∈ B := Finset.mem_image.2 ⟨a₀, ha₀, add_neg_cancel a₀⟩
    have hBvalid : IsValidMod B := isValidMod_translate (-a₀) hA
    have h2inj : Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)) := by
      intro x _ y _ hxy
      have hcop : Nat.Coprime 2 N := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd
      exact ((ZMod.isUnit_iff_coprime 2 N).2 hcop).mul_left_cancel hxy
    by_contra hltN; push Not at hltN
    have hNle : N ≤ 2 ^ #B - 1 := by rw [hBcard]; omega
    have hstep : ∀ j : ℕ, 4 ≤ j → j ≤ (#B + 1) / 2 → #(S B (j - 1)) ≤ #(K B j) := by
      intro j hj4 hjh
      have hj_eq : j = 4 := by omega
      subst hj_eq
      exact h4 N B (by omega) (by omega) hNle (Or.inl hodd) hB0 hBvalid h2inj
    have hlayer := card_S_ge_of_half hstep hBvalid h2inj 0
      (fun _ => by simpa using card_K3 hBvalid h2inj)
    let j := n / 2
    have hL1 := hlayer j (by omega) (by rw [hBcard]; omega)
    have hL2 := hlayer (n - j) (by omega) (by rw [hBcard]; omega)
    rw [hBcard] at hL1 hL2
    simp only [ite_self, add_zero] at hL1 hL2
    have hdual : #(S B j) + #(S B (n - j)) ≤ N + Nat.choose n j := by
      have h1 := card_S_add_card_K_le hBvalid (j := j) (by omega)
      have h2 := card_S_eq hBvalid (#B - j)
      rw [hBcard] at h1 h2
      rw [Nat.choose_symm (by omega : j ≤ n)] at h2
      omega
    have hsym := Fsum_add_symm n j (by omega)
    have hpow2 : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n); omega
    have hge : 2 ^ n - 2 ≤ N := by omega
    have h2ev : 2 ^ n % 2 = 0 := by have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega); omega
    omega

theorem bal_no_anti_le_8_of_j4 (h4 : MLG_j4_le_8) :
    ∀ M : ℕ, 0 < M → ∀ A : Finset (ZMod (2 * M)),
      4 ≤ #A → #A ≤ 8 → (0 : ZMod (2 * M)) ∈ A →
      Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M))) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) →
      2 ≤ #(A.filter fun a => a.val % 2 = 1) →
      IsValidMod A → 2 ^ #A ≤ 2 * M := by
  classical
  intro M hM A h4le h8le h0 h2 he ho hA
  by_cases h6 : #A ≤ 6
  · exact bal_no_anti_of_MLG_upto MLG_upto_six M hM A h6 h4le h0 h2 he ho hA
  · have : NeZero (2 * M) := ⟨by omega⟩
    have hsurp : #(S A 2) + 1 ≤ #(K A 3) := card_K3_balanced_even hM hA h2 he ho
    by_contra hltM; push Not at hltM
    have hNle : 2 * M ≤ 2 ^ #A - 1 := by omega
    have hstep : ∀ j : ℕ, 4 ≤ j → j ≤ (#A + 1) / 2 → #(S A (j - 1)) ≤ #(K A j) := by
      intro j hj4 hjh
      have hj_eq : j = 4 := by omega
      subst hj_eq
      exact h4 (2 * M) A (by omega) h8le hNle (Or.inr ⟨he, ho⟩) h0 hA h2
    have hlayer := card_S_ge_of_half hstep hA h2 1 (fun _ => hsurp)
    let j := #A / 2
    have hj3 : 3 ≤ j := by omega
    have hnj3 : 3 ≤ #A - j := by omega
    have hL1 := hlayer j (by omega) (by omega)
    have hL2 := hlayer (#A - j) (by omega) (by omega)
    simp only [hj3, hnj3, ite_true] at hL1 hL2
    have hdual : #(S A j) + #(S A (#A - j)) ≤ 2 * M + Nat.choose #A j := by
      have h1 := card_S_add_card_K_le hA (j := j) (by omega)
      have h2' := card_S_eq hA (#A - j)
      rw [Nat.choose_symm (by omega : j ≤ #A)] at h2'
      omega
    have hsym := Fsum_add_symm #A j (by omega)
    have hpow2 : 2 ≤ 2 ^ #A := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ #A); omega
    omega

/-- **Hypercube Subset-Sum Distinctness (`hypercube_card`):**
For ANY valid `A ⊂ ZMod N` with `0 ∈ A`, ALL `2 ^ (#A - 1)` subset sums of `B = A.erase 0`
are strictly distinct! (5-line foundation of Route B: `|Σ(B) + A| ≥ 2^n - 1`!) -/
def SigmaB {N : ℕ} (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A.erase 0).powerset.image fun T => ∑ b ∈ T, b

theorem card_SigmaB {N : ℕ} {A : Finset (ZMod N)} (h0 : (0 : ZMod N) ∈ A) (hA : IsValidMod A) :
    #(SigmaB A) = 2 ^ (#A - 1) := by
  classical
  have hinj : Set.InjOn (fun T : Finset (ZMod N) => ∑ b ∈ T, b) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
    intro T₁ hT₁ T₂ hT₂ hsum
    have hsub₁ : T₁ ⊆ A.erase 0 := Finset.mem_powerset.1 hT₁
    have hsub₂ : T₂ ⊆ A.erase 0 := Finset.mem_powerset.1 hT₂
    have hkill : ∀ U₁ U₂ : Finset (ZMod N), U₁ ⊆ A.erase 0 → U₂ ⊆ A.erase 0 →
        #U₂ ≤ #U₁ → (∑ b ∈ U₁, b) = (∑ b ∈ U₂, b) → U₁ = U₂ := by
      intro U₁ U₂ hU₁ hU₂ hle heq
      let B := A.erase 0
      let R := B \ U₁
      have h0U₁ : (0 : ZMod N) ∉ U₁ := fun h => (Finset.mem_erase.1 (hU₁ h)).1 rfl
      have h0U₂ : (0 : ZMod N) ∉ U₂ := fun h => (Finset.mem_erase.1 (hU₂ h)).1 rfl
      have h0R : (0 : ZMod N) ∉ R := fun h => (Finset.mem_erase.1 (Finset.mem_sdiff.1 h).1).1 rfl
      let m : ZMod N → ℕ := fun a =>
        (if a = 0 then #U₁ - #U₂ + 1 else 0) + (if a ∈ U₂ then 1 else 0) + (if a ∈ R then 1 else 0)
      have hBcard : #B = #A - 1 := Finset.card_erase_of_mem h0
      have hRcard : #R = #B - #U₁ := Finset.card_sdiff_of_subset hU₁
      have hU₁le : #U₁ ≤ #B := Finset.card_le_card hU₁
      have hU₂subA : U₂ ⊆ A := hU₂.trans (Finset.erase_subset 0 A)
      have hRsubA : R ⊆ A := (Finset.sdiff_subset).trans (Finset.erase_subset 0 A)
      have hmc : ∑ a ∈ A, m a = #A := by
        simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', h0, if_true]
        have hs2 : (∑ a ∈ A, if a ∈ U₂ then 1 else 0) = #U₂ := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hU₂subA]
        have hsR : (∑ a ∈ A, if a ∈ R then 1 else 0) = #R := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRsubA]
        rw [hs2, hsR]
        have hApos : 1 ≤ #A := Finset.card_pos.2 ⟨0, h0⟩
        omega
      have hms : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
        have h1 : ∑ a ∈ A, (m a : ZMod N) * a =
            (∑ a ∈ A, if a ∈ U₂ then a else 0) + (∑ a ∈ A, if a ∈ R then a else 0) := by
          have hterm : ∀ a ∈ A, (m a : ZMod N) * a =
              (if a ∈ U₂ then a else 0) + (if a ∈ R then a else 0) := by
            intro a _
            dsimp [m]
            by_cases ha0 : a = 0
            · subst ha0; simp [h0U₂, h0R]
            · simp only [ha0, if_false, zero_add, Nat.cast_add, add_mul]
              split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hsU₂ : (∑ a ∈ A, if a ∈ U₂ then a else 0) = ∑ b ∈ U₂, b := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hU₂subA]
        have hsR : (∑ a ∈ A, if a ∈ R then a else 0) = ∑ b ∈ R, b := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRsubA]
        have hRU₁ : (∑ b ∈ U₁, b) + (∑ b ∈ R, b) = ∑ b ∈ B, b := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU₁]
        have hBA : ∑ b ∈ B, b = ∑ a ∈ A, a := by
          rw [← Finset.add_sum_erase A (fun a => a) h0]; simp [B]
        rw [h1, hsU₂, hsR, ← heq, hRU₁, hBA]
      have hall := hA m hmc hms
      ext b
      constructor
      · intro hb₁
        have hbA : b ∈ A := (Finset.erase_subset 0 A) (hU₁ hb₁)
        have hbR : b ∉ R := fun h => (Finset.mem_sdiff.1 h).2 hb₁
        have hb0 : b ≠ 0 := fun h => h0U₁ (h ▸ hb₁)
        have hmb := hall b hbA
        dsimp [m] at hmb
        simp only [hb0, hbR, if_false, zero_add, add_zero] at hmb
        by_contra hb₂
        simp [hb₂] at hmb
      · intro hb₂
        have hbA : b ∈ A := hU₂subA hb₂
        have hb0 : b ≠ 0 := fun h => h0U₂ (h ▸ hb₂)
        have hmb := hall b hbA
        dsimp [m] at hmb
        simp only [hb0, hb₂, if_false, if_true, zero_add] at hmb
        by_contra hb₁
        have hbR : b ∈ R := Finset.mem_sdiff.2 ⟨hU₂ hb₂, hb₁⟩
        simp [hbR] at hmb
    rcases le_total #T₂ #T₁ with hle | hle
    · exact hkill T₁ T₂ hsub₁ hsub₂ hle hsum
    · exact (hkill T₂ T₁ hsub₂ hsub₁ hle hsum.symm).symm
  rw [SigmaB, Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_erase_of_mem h0]

/-- **Tight odd core `#(K B 3) = #(S B 2)` for `m ≤ 7` from `j = 4` ONLY:** -/
theorem tight_odd_K3_eq_S2_le_7_of_j4 (h4 : MLG_j4_le_8) :
    ∀ m : ℕ, 5 ≤ m → m ≤ 7 → ∀ B : Finset (ZMod (2 ^ m - 1)),
      #B = m → (0 : ZMod (2 ^ m - 1)) ∈ B → IsValidMod B → #(K B 3) = #(S B 2) := by
  intro m hm5 hm7 B hBm h0B hB
  by_cases hm6 : m ≤ 6
  · exact tight_odd_K3_eq_S2_upto (MLG_upto_mono hm6 MLG_upto_six) hm5 hBm h0B hB
  · have hm_eq : m = 7 := by omega
    subst hm_eq
    have : NeZero (2 ^ 7 - 1) := ⟨by decide⟩
    have h2inj : Set.InjOn (fun x : ZMod (2 ^ 7 - 1) => 2 * x) (B : Set (ZMod (2 ^ 7 - 1))) :=
      fun _ _ _ _ h => ((ZMod.isUnit_iff_coprime 2 127).2 (by decide)).mul_left_cancel h
    have hK3ge := card_K3 hB h2inj
    have hS2 : #(S B 2) = 28 := by
      rw [card_S_eq hB 2, card_K2 h2inj, hBm]; decide
    have hS3 : #(S B 3) = 35 + #(K B 3) := by
      have := card_S_eq hB 3; rw [hBm] at this
      have hc : Nat.choose 7 3 = 35 := by decide
      omega
    have hK4ge : #(S B 3) ≤ #(K B 4) :=
      h4 (2 ^ 7 - 1) B (by omega) (by omega) (by rw [hBm]) (Or.inl (by decide)) h0B hB h2inj
    have hS4 : #(S B 4) = 35 + #(K B 4) := by
      have := card_S_eq hB 4; rw [hBm] at this
      have hc : Nat.choose 7 4 = 35 := by decide
      omega
    have hdual := card_S_add_card_K_le hB (j := 4) (by omega)
    rw [hBm] at hdual
    have h74 : 7 - 4 = 3 := by omega
    rw [h74] at hdual
    have h127 : 2 ^ 7 - 1 = 127 := by decide
    omega

/-- **FULL CONJECTURE 1 FOR ALL `n ≤ 8` FROM `j = 4` ONLY (`min_modulus_le_8_of_j4`):**
Closing ONLY ONE SINGLE LAYER — `j = 4` (`#(S A 3) ≤ #(K A 4)`) for `n ∈ {7, 8}, N ≤ 2^n - 1`
(odd or balanced even) — IMMEDIATELY proves ALL of Fonollosa's Conjecture 1 (`N < minModulus n`)
for ALL `n ≤ 8` (ZERO `sorry`, ZERO `native_decide`, standard axioms only)! -/
theorem min_modulus_le_8_of_j4 (h4 : MLG_j4_le_8) :
    ∀ n N : ℕ, 2 ≤ n → n ≤ 8 → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  root_of_components (nmax := 8) MLG_upto_six
    (tight_odd_K3_eq_S2_le_7_of_j4 h4)
    (odd_le_8_of_j4 h4)
    (fun M hM A hA8 h4le => bal_no_anti_le_8_of_j4 h4 M hM A h4le hA8)

theorem min_modulus_le_7_of_j4 (h4 : MLG_j4_le_8) :
    ∀ n N : ℕ, 2 ≤ n → n ≤ 7 → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A :=
  fun n N hn hn7 => min_modulus_le_8_of_j4 h4 n N hn (by omega)

end Lane1.RootOfMLG
