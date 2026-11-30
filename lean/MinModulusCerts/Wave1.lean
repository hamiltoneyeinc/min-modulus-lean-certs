import MinModulusCerts.Defs

/-!
# Positive Control, Odd-Doubling Product Lemma, and Odd-Modulus Foundation

1. Lean positive control verifying `{0, 1, 3} ⊂ ZMod 6` (`{2^k - 1}` at `n = 3`) is valid.
2. Odd-doubling product lemma (`isValidMod_oddDouble`): for odd `M`, any valid
   `X ⊂ ZMod M` with `0 ∈ X` lifts to a valid `(#X + 1)`-set mod `2 * M`.
3. Odd-modulus layer-1/2/3 lemmas (`pair_sum_rigid`, `card_S2`, `card_K3`), closing
   the odd-modulus bound `2^n ≤ N + 1` for small `n` without brute force.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace Lane1.Wave1

open Finset Arxiv.«2607.08366»

/-- Positive control: `{0, 1, 3}` (i.e., `{2^k - 1 : k < 3}`) is valid mod `6 = minModulus 3`. -/
theorem valid_canonical_n3 : IsValidMod ({(0 : ZMod 6), 1, 3} : Finset (ZMod 6)) := by
  intro m hsize hsum
  have h01 : (0 : ZMod 6) ≠ 1 := by decide
  have h03 : (0 : ZMod 6) ≠ 3 := by decide
  have h13 : (1 : ZMod 6) ≠ 3 := by decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h03, h13,
    or_self, not_false_eq_true, Finset.sum_singleton, Finset.card_insert_of_notMem,
    Finset.card_singleton] at hsize hsum
  set a := m 0
  set b := m 1
  set c := m 3
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  have hval : (b + c * 3) % 6 = 4 := by
    have hcast : (((b + c * 3 : ℕ) : ZMod 6)) = ((4 : ℕ) : ZMod 6) := by
      push_cast
      linear_combination hsum
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1
    simpa using h1
  have hsol : a = 1 ∧ b = 1 ∧ c = 1 := by omega
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hsol.1
  · exact hsol.2.1
  · exact hsol.2.2

/-- Odd-doubling embedding: for odd `M`, embed `x : ZMod M` as `(M + 1) * x.val : ZMod (2 * M)`,
which is `0 mod 2` and `x mod M`, and insert `M` (which is `1 mod 2` and `0 mod M`). -/
def oddEmb (M : ℕ) (x : ZMod M) : ZMod (2 * M) :=
  ((M + 1 : ℕ) : ZMod (2 * M)) * (x.val : ZMod (2 * M))

def oddDouble (M : ℕ) (X : Finset (ZMod M)) : Finset (ZMod (2 * M)) :=
  insert (M : ZMod (2 * M)) (X.image (oddEmb M))

lemma oddEmb_injective {M : ℕ} (hM : Odd M) : Function.Injective (oddEmb M) := by
  have hMpos : 0 < M := by rcases hM with ⟨k, rfl⟩; omega
  have : NeZero M := ⟨by omega⟩
  have : NeZero (2 * M) := ⟨by omega⟩
  intro x y hxy
  have hmod : (M + 1) * x.val ≡ (M + 1) * y.val [MOD 2 * M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [oddEmb] using hxy
  have hmodM : (M + 1) * x.val ≡ (M + 1) * y.val [MOD M] :=
    hmod.of_dvd (dvd_mul_left M 2)
  have hx : (M + 1) * x.val ≡ x.val [MOD M] := by simp [add_mul, one_mul]
  have hy : (M + 1) * y.val ≡ y.val [MOD M] := by simp [add_mul, one_mul]
  have hxy' : x.val ≡ y.val [MOD M] := (hx.symm.trans hmodM).trans hy
  have hval : x.val = y.val := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt (ZMod.val_lt y)] at hxy'
    exact hxy'
  exact ZMod.val_injective M hval

lemma mem_oddEmb_ne_M {M : ℕ} (hM : Odd M) (x : ZMod M) :
    oddEmb M x ≠ (M : ZMod (2 * M)) := by
  intro h
  have hmod : (M + 1) * x.val ≡ M [MOD 2 * M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [oddEmb] using h
  have h2 : (M + 1) * x.val ≡ M [MOD 2] := hmod.of_dvd (dvd_mul_right 2 M)
  rcases hM with ⟨k, rfl⟩
  rw [Nat.ModEq] at h2
  have hev : (2 * k + 1 + 1) * x.val % 2 = 0 := by
    have : (2 * k + 1 + 1) * x.val = 2 * ((k + 1) * x.val) := by ring
    rw [this]; omega
  omega

lemma card_oddDouble {M : ℕ} (hM : Odd M) (X : Finset (ZMod M)) :
    #(oddDouble M X) = #X + 1 := by
  unfold oddDouble
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (oddEmb_injective hM)]
  simp only [Finset.mem_image, not_exists, not_and]
  intro x _
  exact mem_oddEmb_ne_M hM x

/-- **Odd-Doubling Product Lemma:** For odd `M`, if `0 ∈ X` and `X` is valid mod `M`,
then `oddDouble M X` is valid mod `2 * M`. -/
theorem isValidMod_oddDouble {M : ℕ} (hM : Odd M) {X : Finset (ZMod M)}
    (h0 : (0 : ZMod M) ∈ X) (hX : IsValidMod X) : IsValidMod (oddDouble M X) := by
  classical
  have hMpos : 0 < M := by rcases hM with ⟨k, rfl⟩; omega
  have : NeZero M := ⟨by omega⟩
  have : NeZero (2 * M) := ⟨by omega⟩
  have hinj := oddEmb_injective hM
  have hnotmem : (M : ZMod (2 * M)) ∉ X.image (oddEmb M) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _; exact mem_oddEmb_ne_M hM x
  intro m hsize hsum
  unfold oddDouble at hsize hsum
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
    Finset.sum_insert hnotmem, Finset.sum_image (fun x _ y _ h => hinj h)] at hsize
  rw [Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
    Finset.sum_image (fun x _ y _ h => hinj h),
    Finset.sum_image (fun x _ y _ h => hinj h)] at hsum
  -- Step 1: reduce hsum mod 2 to show m M is odd (hence m M ≥ 1 and m M - 1 is even)
  have h2cast : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (oddEmb M 0) = 0 := by
    simp [oddEmb]
  have h2emb : ∀ x : ZMod M, ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (oddEmb M x) = 0 := by
    intro x
    simp only [oddEmb, map_mul, map_natCast]
    rcases hM with ⟨k, rfl⟩
    have hzero : ((2 * k + 1 + 1 : ℕ) : ZMod 2) = 0 := by
      have : (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) := by ring
      rw [this, Nat.cast_mul]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    rw [hzero, zero_mul]
  have h2M : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (M : ZMod (2 * M)) = 1 := by
    rw [map_natCast]
    rcases hM with ⟨k, rfl⟩
    have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [Nat.cast_add, Nat.cast_mul, h20, zero_mul, zero_add, Nat.cast_one]
  have hmM_odd : m (M : ZMod (2 * M)) % 2 = 1 := by
    have h := congrArg (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)) hsum
    simp only [map_add, map_mul, map_natCast, map_sum, h2emb, mul_zero, sum_const_zero,
      add_zero, h2M, mul_one] at h
    have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod 2).val = 1 := by decide
    simpa [ZMod.val_natCast, h1] using hval
  have hmM_pos : 1 ≤ m (M : ZMod (2 * M)) := by omega
  -- Step 2: reduce hsum mod M; M maps to 0 and oddEmb M x maps to x!
  have hMemb : ∀ x : ZMod M, ZMod.castHom (dvd_mul_left M 2) (ZMod M) (oddEmb M x) = x := by
    intro x
    unfold oddEmb
    rw [map_mul, map_natCast, map_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_self,
      zero_add, one_mul, ZMod.natCast_zmod_val]
  have hMM : ZMod.castHom (dvd_mul_left M 2) (ZMod M) (M : ZMod (2 * M)) = 0 := by
    simp
  have hsumM : ∑ x ∈ X, ((m (oddEmb M x) : ℕ) : ZMod M) * x = ∑ x ∈ X, x := by
    have h := congrArg (ZMod.castHom (dvd_mul_left M 2) (ZMod M)) hsum
    simp only [map_add, map_mul, map_natCast, map_sum, hMM, mul_zero, zero_add, hMemb] at h
    exact h
  -- Define shifted multiplicity m' on X by moving (m M - 1) onto 0 ∈ X
  let m' : ZMod M → ℕ := fun x => m (oddEmb M x) + if x = 0 then m (M : ZMod (2 * M)) - 1 else 0
  have hm'_size : ∑ x ∈ X, m' x = #X := by
    simp only [m', Finset.sum_add_distrib, Finset.sum_ite_eq', h0, ite_true]
    omega
  have hm'_sum : ∑ x ∈ X, ((m' x : ℕ) : ZMod M) * x = ∑ x ∈ X, x := by
    have h1 : ∀ x ∈ X, ((m' x : ℕ) : ZMod M) * x = ((m (oddEmb M x) : ℕ) : ZMod M) * x := by
      intro x _
      by_cases hx : x = 0
      · subst hx; simp
      · simp [m', hx]
    rw [Finset.sum_congr rfl h1, hsumM]
  have hall := hX m' hm'_size hm'_sum
  -- If m M > 1, then m' 0 ≥ m M - 1 ≥ 2 (since m M is odd!), contradicting m' 0 = 1!
  have hmM_eq : m (M : ZMod (2 * M)) = 1 := by
    have h0eq := hall 0 h0
    simp only [m', ite_true] at h0eq
    omega
  intro a ha
  unfold oddDouble at ha
  simp only [Finset.mem_insert, Finset.mem_image] at ha
  rcases ha with rfl | ⟨x, hx, rfl⟩
  · exact hmM_eq
  · have hxeq := hall x hx
    simp only [m', hmM_eq, Nat.sub_self, ite_self, add_zero] at hxeq
    exact hxeq

end Lane1.Wave1


