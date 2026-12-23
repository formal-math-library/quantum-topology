import Canon.RingTheory.TrivialRing
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `IsTrivialRing`
-/

namespace IsTrivialRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring is trivial exactly when its multiplicative identity is its additive identity. -/
theorem iff_one_eq_zero : IsTrivialRing R ↔ (1 : R) = 0 :=
  ⟨fun h => h 1, fun h a => by rw [← one_mul a, h, zero_mul]⟩

/-- A ring is trivial exactly when, in Mathlib's words, it is a subsingleton. -/
theorem iff_subsingleton : IsTrivialRing R ↔ Subsingleton R :=
  ⟨fun h => ⟨fun a b => (h a).trans (h b).symm⟩, fun _ a => Subsingleton.elim a 0⟩

/-- A ring is trivial exactly when it is not nontrivial in Mathlib's sense. -/
theorem iff_not_nontrivial : IsTrivialRing R ↔ ¬ Nontrivial R :=
  iff_subsingleton.trans not_nontrivial_iff_subsingleton.symm

/-- A trivial ring has exactly one element. -/
theorem iff_card_eq_one : IsTrivialRing R ↔ Nat.card R = 1 := by
  rw [iff_subsingleton, Nat.card_eq_one_iff_unique]
  exact ⟨fun h => ⟨h, ⟨0⟩⟩, fun h => h.1⟩

/-- In a trivial ring all sums are zero. -/
theorem add_eq_zero (h : IsTrivialRing R) (a b : R) : a + b = 0 :=
  h (a + b)

/-- In a trivial ring all products are zero. -/
theorem mul_eq_zero (h : IsTrivialRing R) (a b : R) : a * b = 0 :=
  h (a * b)

/-- The ring of integers modulo `1` is trivial. -/
theorem zmod_one : IsTrivialRing (ZMod 1) :=
  fun a => Subsingleton.elim a 0

/-- The one-element ring is trivial. -/
theorem punit : IsTrivialRing PUnit :=
  fun _ => rfl

/-- The ring of integers is not trivial. -/
theorem not_int : ¬ IsTrivialRing ℤ :=
  fun h => one_ne_zero (h 1)

/-- The field with two elements is not trivial. -/
theorem not_zmod_two : ¬ IsTrivialRing (ZMod 2) :=
  fun h => absurd (h 1) (by decide)

/-- The ring of integers modulo `n` is trivial exactly for `n = 1`. -/
theorem zmod_iff (n : ℕ) : IsTrivialRing (ZMod n) ↔ n = 1 := by
  rw [iff_one_eq_zero]
  constructor
  · intro h
    have h1 : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one]; exact h
    exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 n).mp h1)
  · rintro rfl
    exact Subsingleton.elim _ _

/-- Trivial rings arise as quotients: `R ⧸ I` is trivial exactly when `I` is the whole ring. -/
theorem quotient_iff (I : Ideal R) : IsTrivialRing (R ⧸ I) ↔ I = ⊤ := by
  rw [iff_subsingleton]
  exact Ideal.Quotient.subsingleton_iff

/-- A product of two rings is trivial exactly when both factors are. -/
theorem prod_iff : IsTrivialRing (R × S) ↔ IsTrivialRing R ∧ IsTrivialRing S := by
  constructor
  · intro h
    exact ⟨fun a => congrArg Prod.fst (h (a, 0)), fun b => congrArg Prod.snd (h (0, b))⟩
  · rintro ⟨hR, hS⟩ ⟨a, b⟩
    rw [hR a, hS b]
    rfl

/-- Every ring homomorphism out of a trivial ring lands in a trivial ring. -/
theorem of_ringHom (f : R →+* S) (h : IsTrivialRing R) : IsTrivialRing S :=
  iff_one_eq_zero.mpr (by rw [← map_one f, h 1, map_zero])

end IsTrivialRing
