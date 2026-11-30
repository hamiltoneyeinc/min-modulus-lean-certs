/-
Definitions adapted verbatim from Google DeepMind's Formal Conjectures repository
(FormalConjectures/Arxiv/2607.08366/MinModulus.lean), licensed under Apache-2.0.
Copyright 2026 The Formal Conjectures Authors. See NOTICE for full Apache-2.0 attribution.
-/
import Mathlib

open Finset

namespace Arxiv.«2607.08366»

variable {N : ℕ}

/-- `A` is *valid mod* `N` when the all-ones multiset is the only multiset of size `#A` drawn
from `A` whose sum matches `∑ a ∈ A, a`. -/
def IsValidMod (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = #A → ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a →
    ∀ a ∈ A, m a = 1

/-- The candidate least modulus admitting a valid set of `n` residues, conjecturally
`2^n - 2^(Nat.log 2 n)`. -/
def minModulus (n : ℕ) : ℕ := 2 ^ n - 2 ^ (Nat.log 2 n)

/-- Exact statement of Fonollosa's Conjecture 1 (`arXiv:2607.08366`), matching
`FormalConjectures.Arxiv.«2607.08366».min_modulus`. -/
def MinModulusConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
    ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A

theorem not_isValidMod_iff (A : Finset (ZMod N)) :
    ¬ IsValidMod A ↔ ∃ m : ZMod N → ℕ,
      (∑ a ∈ A, m a = #A) ∧ (∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a) ∧
        ∃ a ∈ A, m a ≠ 1 := by
  simp [IsValidMod]

theorem minModulus_pos {n : ℕ} (hn : 0 < n) : 0 < minModulus n := by
  apply Nat.sub_pos_of_lt
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.log_lt_self 2 (Nat.ne_of_gt hn))

theorem minModulus_lt_two_pow (n : ℕ) : minModulus n < 2 ^ n := by
  exact Nat.sub_lt (by positivity) (by positivity)

theorem one_sum_eq (A : Finset (ZMod N)) :
    ∑ _a ∈ A, (1 : ℕ) = #A ∧ ∑ a ∈ A, ((1 : ℕ) : ZMod N) * a = ∑ a ∈ A, a :=
  ⟨by simp, by simp⟩

theorem isValidMod_of_subsingleton {A : Finset (ZMod N)} (hA : #A ≤ 1) : IsValidMod A := by
  intro m hsize _ a ha
  rcases Finset.card_le_one.mp hA with h
  have : A = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => h b hb a ha⟩
  subst this
  simpa using hsize

end Arxiv.«2607.08366»
