import MinModulusCerts.RootOfMLG

/-! # Reflected extremizers and barrier fixtures -/

namespace MinModulusCerts

open Finset Arxiv.«2607.08366» Lane1.RootOfMLG

/-- The set of residues represented by a list of natural numbers. -/
def residueSet (N : ℕ) (xs : List ℕ) : Finset (ZMod N) :=
  (xs.map (Nat.cast : ℕ → ZMod N)).toFinset

-- Bit i records residue i. A cyclic shift adds d to every recorded residue.
private def rotateMask (N d mask : ℕ) : ℕ :=
  ((mask <<< (d % N)) % 2 ^ N) ||| ((mask % 2 ^ N) >>> (N - d % N))

private theorem testBit_rotateMask {N : ℕ} [NeZero N] (d mask : ℕ) (z : ZMod N) :
    (rotateMask N d mask).testBit z.val = mask.testBit (z - (d : ZMod N)).val := by
  have hz := z.val_lt
  have hd := (d : ZMod N).val_lt
  rw [ZMod.val_natCast] at hd
  simp only [rotateMask, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hz, decide_true, Bool.true_and]
  by_cases h : d % N ≤ z.val
  · have hwrap : ¬ N - d % N + z.val < N := by omega
    have hsub := ZMod.val_sub (a := z) (b := (d : ZMod N)) (by rwa [ZMod.val_natCast])
    simp [h, hwrap, hsub, ZMod.val_natCast]
  · have hwrap : N - d % N + z.val < N := by omega
    have hne : (d : ZMod N) ≠ 0 := by
      intro heq
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_zero] at this
      omega
    let _ : NeZero (d : ZMod N) := ⟨hne⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero, ZMod.val_natCast,
      add_comm z.val, Nat.mod_eq_of_lt hwrap]
    simp [h, hwrap]

private def addMask (N mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => rotateMask N d mask ||| addMask N mask ds

private theorem testBit_addMask {N : ℕ} [NeZero N] (mask : ℕ) (ds : List ℕ) (z : ZMod N) :
    (addMask N mask ds).testBit z.val = true ↔
      ∃ d ∈ ds, mask.testBit (z - (d : ZMod N)).val = true := by
  induction ds with
  | nil => simp [addMask]
  | cons d ds ih =>
    simp [addMask, testBit_rotateMask, ih, List.mem_cons, or_and_right, exists_or]

private def sumMask (N : ℕ) (xs : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => addMask N (sumMask N xs k) xs

private theorem testBit_sumMask {N : ℕ} [NeZero N] (xs : List ℕ) (k : ℕ) (z : ZMod N) :
    (sumMask N xs k).testBit z.val = true ↔ z ∈ S (residueSet N xs) k := by
  induction k generalizing z with
  | zero => simp [sumMask, S, Nat.testBit_one_eq_true_iff_self_eq_zero, ZMod.val_eq_zero]
  | succ k ih =>
    simp only [sumMask, testBit_addMask, ih, S, mem_biUnion, mem_image,
      residueSet, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨d, hd, hz⟩
      exact ⟨_, hz, _, ⟨d, hd, rfl⟩, sub_add_cancel z _⟩
    · rintro ⟨x, hx, _, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, by simpa only [add_sub_cancel_right] using hx⟩

private def repeatMask (N : ℕ) (xs : List ℕ) (k : ℕ) : ℕ :=
  if k < 2 then 0 else addMask N (sumMask N xs (k - 2)) (xs.map (2 * ·))

private theorem testBit_repeatMask {N : ℕ} [NeZero N] (xs : List ℕ) (k : ℕ) (z : ZMod N) :
    (repeatMask N xs k).testBit z.val = true ↔ z ∈ K (residueSet N xs) k := by
  by_cases hk : k < 2
  · simp [repeatMask, K, hk]
  simp only [repeatMask, K, hk, if_false, testBit_addMask, testBit_sumMask,
    mem_biUnion, mem_image, residueSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, hz⟩
    push_cast at hz
    exact ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, _, hz, add_sub_cancel _ _⟩
  · rintro ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, x, hx, rfl⟩
    exact ⟨_, ⟨d, hd, rfl⟩, by simpa only [Nat.cast_mul, Nat.cast_ofNat, add_sub_cancel_left] using hx⟩

/-- Check that the all-ones sum avoids the repeated-summand layer of the given list. -/
def checkValidMod (N : ℕ) (xs : List ℕ) : Bool :=
  !(repeatMask N xs xs.length).testBit (xs.sum % N)

/-- For a positive modulus and a list of distinct residues, the reflected check implies validity. -/
theorem isValidMod_of_checkValidMod {N : ℕ} [NeZero N] {xs : List ℕ}
    (hn : (xs.map (Nat.cast : ℕ → ZMod N)).Nodup) (h : checkValidMod N xs = true) :
    IsValidMod (residueSet N xs) := by
  let A := residueSet N xs
  have hcard : #A = xs.length := (List.toFinset_card_of_nodup hn).trans (List.length_map _)
  have hsum : (∑ a ∈ A, a) = (xs.sum : ZMod N) := by
    simpa [A, residueSet, List.map_map, Function.comp_def, Nat.cast_list_sum] using
      (List.sum_toFinset (f := id) hn)
  intro m hm hz a ha
  change (∑ x ∈ A, m x) = #A at hm
  by_contra hma
  have hrep : ∃ b ∈ A, 2 ≤ m b := by
    by_contra! hle
    have hlt := Finset.sum_lt_sum (s := A) (f := m) (g := fun _ => 1)
      (fun b hb => by have := hle b hb; omega) ⟨a, ha, by have := hle a ha; omega⟩
    simp [hm] at hlt
  obtain ⟨b, hb, hmb⟩ := hrep
  have hk : 2 ≤ #A := by
    have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hb
    omega
  have hmem : (xs.sum : ZMod N) ∈ K A #A :=
    (mem_K_iff A hk _).2 ⟨m, hm, hz.trans hsum, b, hb, hmb⟩
  rw [hcard] at hmem
  have ht := (testBit_repeatMask xs xs.length (xs.sum : ZMod N)).2 hmem
  rw [ZMod.val_natCast] at ht
  simp [checkValidMod, ht] at h

/-- The eight-element tight witness at modulus 254 is valid. -/
theorem valid_Z254 :
    IsValidMod ({(0 : ZMod 254), 1, 64, 96, 112, 120, 124, 126} : Finset (ZMod 254)) := by
  simpa [residueSet] using
    (isValidMod_of_checkValidMod (N := 254) (xs := [0, 1, 64, 96, 112, 120, 124, 126])
      (by decide) rfl)

/-- The binary witness at modulus 63 is valid. -/
theorem valid_Bin63 : IsValidMod ({(0 : ZMod 63), 1, 3, 7, 15, 31}) := by
  simpa [residueSet] using
    (isValidMod_of_checkValidMod (N := 63) (xs := [0, 1, 3, 7, 15, 31]) (by decide) rfl)

/-- The six-element witness with tight fourth and fifth layers at modulus 64 is valid. -/
theorem valid_N64_tight : IsValidMod ({(0 : ZMod 64), 22, 30, 39, 46, 50}) := by
  simpa [residueSet] using
    (isValidMod_of_checkValidMod (N := 64) (xs := [0, 22, 30, 39, 46, 50]) (by decide) rfl)

/-- The canonical seven-element witness is valid at modulus 124. -/
theorem valid_canonical_n7_124 : IsValidMod ({(0 : ZMod 124), 1, 3, 7, 15, 31, 63}) := by
  simpa [residueSet] using
    (isValidMod_of_checkValidMod (N := 124) (xs := [0, 1, 3, 7, 15, 31, 63]) (by decide) rfl)

/-- The canonical eight-element witness is valid at modulus 248. -/
theorem valid_canonical_n8_248 :
    IsValidMod ({(0 : ZMod 248), 1, 3, 7, 15, 31, 63, 127}) := by
  simpa [residueSet] using
    (isValidMod_of_checkValidMod (N := 248) (xs := [0, 1, 3, 7, 15, 31, 63, 127])
      (by decide) rfl)

/-- Modulus 124 admits a valid seven-element set. -/
theorem exists_isValidMod_124_n7 : ∃ A : Finset (ZMod 124), #A = 7 ∧ IsValidMod A :=
  ⟨{0, 1, 3, 7, 15, 31, 63}, by decide, valid_canonical_n7_124⟩

/-- Modulus 248 admits a valid eight-element set. -/
theorem exists_isValidMod_248_n8 : ∃ A : Finset (ZMod 248), #A = 8 ∧ IsValidMod A :=
  ⟨{0, 1, 3, 7, 15, 31, 63, 127}, by decide, valid_canonical_n8_248⟩

private theorem non_translate_doubling {N : ℕ} {A : Finset (ZMod N)} (hN : 2 ∣ N)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (t : ZMod N) :
    A.image (2 * ·) ≠ A.image (· + t) := by
  intro heq
  let reduce := ZMod.castHom hN (ZMod 2)
  have vanish (a : ZMod N) (ha : a ∈ A) : reduce (a + t) = 0 := by
    have ht : a + t ∈ A.image (· + t) := mem_image.mpr ⟨a, ha, rfl⟩
    rw [← heq] at ht
    obtain ⟨b, _, hb⟩ := mem_image.mp ht
    rw [← hb, map_mul, map_ofNat]
    exact zero_mul (reduce b)
  have ht := vanish 0 h0
  have ht' := vanish 1 h1
  simp only [zero_add] at ht
  simp [map_add, ht] at ht'

/-- Doubling the modulus-14 witness cannot translate it. -/
theorem Z14_non_translate_doubling :
    let A : Finset (ZMod 14) := {0, 1, 4, 6}
    ∀ t : ZMod 14, A.image (2 * ·) ≠ A.image (· + t) :=
  non_translate_doubling (by decide) (by decide) (by decide)

/-- Doubling the modulus-62 witness cannot translate it. -/
theorem Z62_non_translate_doubling :
    let A : Finset (ZMod 62) := {0, 1, 16, 24, 28, 30}
    ∀ t : ZMod 62, A.image (2 * ·) ≠ A.image (· + t) :=
  non_translate_doubling (by decide) (by decide) (by decide)

/-- Doubling the modulus-254 witness cannot translate it. -/
theorem Z254_non_translate_doubling :
    let A : Finset (ZMod 254) := {0, 1, 64, 96, 112, 120, 124, 126}
    ∀ t : ZMod 254, A.image (2 * ·) ≠ A.image (· + t) :=
  non_translate_doubling (by decide) (by decide) (by decide)

private def maskCard (N mask : ℕ) : ℕ := ((List.range N).filter mask.testBit).length

private theorem card_eq_maskCard {N : ℕ} [NeZero N] (mask : ℕ)
    (A : Finset (ZMod N)) (h : ∀ a, mask.testBit a.val = true ↔ a ∈ A) :
    #A = maskCard N mask := by
  let L := (List.range N).filter mask.testBit
  have hL : L.Nodup := (List.nodup_range).filter _
  have himage : A.image ZMod.val = L.toFinset := by
    ext i
    simp only [mem_image, List.mem_toFinset, L, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.val_lt, (h a).2 ha⟩
    · rintro ⟨hi, hm⟩
      have hval := ZMod.val_natCast_of_lt hi
      exact ⟨(i : ZMod N), (h _).1 (hval.symm ▸ hm), hval⟩
  rw [← card_image_of_injective A (ZMod.val_injective N), himage, List.toFinset_card_of_nodup hL]
  rfl

private theorem layer_tightness_of_check {N : ℕ} [NeZero N] (xs : List ℕ) (j : ℕ)
    (h : maskCard N (repeatMask N xs j) = maskCard N (sumMask N xs (j - 1))) :
    #(K (residueSet N xs) j) = #(S (residueSet N xs) (j - 1)) := by
  rw [card_eq_maskCard _ _ (testBit_repeatMask xs j), card_eq_maskCard _ _ (testBit_sumMask xs _), h]

/-- Both relevant layers of the modulus-14 witness are tight. -/
theorem Z14_layer_tightness :
    let A : Finset (ZMod 14) := {0, 1, 4, 6}
    ∀ j : ℕ, 2 ≤ j → j ≤ 3 → #(K A j) = #(S A (j - 1)) := by
  intro A j hj hj'
  interval_cases j <;>
    simpa [A, residueSet] using layer_tightness_of_check (N := 14) [0, 1, 4, 6] _ (by decide)

/-- All four relevant layers of the modulus-62 witness are tight. -/
theorem Z62_layer_tightness :
    let A : Finset (ZMod 62) := {0, 1, 16, 24, 28, 30}
    ∀ j : ℕ, 2 ≤ j → j ≤ 5 → #(K A j) = #(S A (j - 1)) := by
  intro A j hj hj'
  interval_cases j <;>
    simpa [A, residueSet] using
      layer_tightness_of_check (N := 62) [0, 1, 16, 24, 28, 30] _ (by decide)

set_option maxRecDepth 4096 in
/-- All six relevant layers of the modulus-254 witness are tight. -/
theorem Z254_layer_tightness :
    let A : Finset (ZMod 254) := {0, 1, 64, 96, 112, 120, 124, 126}
    ∀ j : ℕ, 2 ≤ j → j ≤ 7 → #(K A j) = #(S A (j - 1)) := by
  intro A j hj hj'
  interval_cases j <;>
    simpa [A, residueSet] using
      layer_tightness_of_check (N := 254) [0, 1, 64, 96, 112, 120, 124, 126] _ (by decide)

/-- The group-free witness in Barrier 1 violates the binomial growth profile at layer two.
Here the multiplicity condition is the analogue of validity in the elementary abelian group. -/
theorem barrier1_erdos_moser_non_monotone :
    let G := ZMod 2 × ZMod 2 × ZMod 2
    let A : Finset G := {0, (1, 0, 0), (0, 1, 0), (0, 0, 1)}
    (∀ m : G → ℕ, ∑ a ∈ A, m a = #A → ∑ a ∈ A, (m a : G) * a = ∑ a ∈ A, a →
      ∀ a ∈ A, m a = 1) ∧
    #A = 4 ∧ #(A.biUnion fun x => A.image (x + ·)) = 7 ∧
    #(A.biUnion fun x => A.image (x + ·)) - #A < Nat.choose #A 2 := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide⟩
  let G := ZMod 2 × ZMod 2 × ZMod 2
  let u : G := (1, 0, 0)
  let v : G := (0, 1, 0)
  let w : G := (0, 0, 1)
  intro m hsize hsum a ha
  change a ∈ ({0, u, v, w} : Finset G) at ha
  change (∑ b ∈ ({0, u, v, w} : Finset G), m b) = #({0, u, v, w} : Finset G) at hsize
  change (∑ b ∈ ({0, u, v, w} : Finset G), (m b : G) * b) = ∑ b ∈ ({0, u, v, w} : Finset G), b at hsum
  have hne : (0 : G) ≠ u ∧ (0 : G) ≠ v ∧ (0 : G) ≠ w ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w := by decide
  have hcard : #({0, u, v, w} : Finset G) = 4 := by decide
  have htotal : m 0 + (m u + (m v + m w)) = 4 := by
    simpa [hcard, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2] using hsize
  have haxes : (m u : ZMod 2) = 1 ∧ (m v : ZMod 2) = 1 ∧ (m w : ZMod 2) = 1 := by
    have hs : (m u : G) * u + ((m v : G) * v + (m w : G) * w) = u + (v + w) := by
      simpa [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2] using hsum
    have hu := congrArg (fun p : G => p.1) hs
    have hv := congrArg (fun p : G => p.2.1) hs
    have hw := congrArg (fun p : G => p.2.2) hs
    change (m u : ZMod 2) * 1 + ((m v : ZMod 2) * 0 + (m w : ZMod 2) * 0) =
      1 + (0 + 0) at hu
    change (m u : ZMod 2) * 0 + ((m v : ZMod 2) * 1 + (m w : ZMod 2) * 0) =
      0 + (1 + 0) at hv
    change (m u : ZMod 2) * 0 + ((m v : ZMod 2) * 0 + (m w : ZMod 2) * 1) =
      0 + (0 + 1) at hw
    exact ⟨by simpa using hu, by simpa using hv, by simpa using hw⟩
  have hfin : ∀ i j k : Fin 5, (i.val : ZMod 2) = 1 → (j.val : ZMod 2) = 1 →
      (k.val : ZMod 2) = 1 → i.val + j.val + k.val ≤ 4 →
      i.val = 1 ∧ j.val = 1 ∧ k.val = 1 := by decide
  have hone := hfin ⟨m u, by omega⟩ ⟨m v, by omega⟩ ⟨m w, by omega⟩
    haxes.1 haxes.2.1 haxes.2.2 (by dsimp; omega)
  change m u = 1 ∧ m v = 1 ∧ m w = 1 at hone
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> omega

private def binaryVectors : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (binaryVectors n).flatMap fun b => [0 :: b, 1 :: b]

/-- The anchored relation-lattice vectors from Barrier 4, with the anchor as the first coordinate. -/
def anchoredSn (n : ℕ) : Finset (List ℤ) :=
  let m := n - 1
  let indices := List.range m
  let spikes := indices.map fun i => indices.map fun j => if i = j then (2 : ℤ) else 0
  let reflected := indices.map fun i => indices.map fun j => if i = j then (-1 : ℤ) else 1
  ((binaryVectors m ++ spikes ++ reflected).map fun b => -b.sum :: b).toFinset

/-- The four checked anchored families have sizes 14, 24, 42, and 76. -/
theorem barrier4_anchored_Sn_cards :
    #(anchoredSn 4) = 14 ∧ #(anchoredSn 5) = 24 ∧
      #(anchoredSn 6) = 42 ∧ #(anchoredSn 7) = 76 := by decide

end MinModulusCerts
