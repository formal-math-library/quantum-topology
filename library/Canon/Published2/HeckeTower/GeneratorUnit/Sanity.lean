import Canon.Published2.HeckeTower.GeneratorUnit
import Canon.Published2.HeckeTower.Presentation

/-!
# Tests for the generators of the type A Hecke algebra as invertible elements

The inverse of a generator is computed, also for the two usual normalisations, and the Artin
generators of the braid group go to these elements.  Without an invertible parameter the generators
are not invertible.
-/

namespace Published2.HeckeTower.GeneratorUnitSanity

open HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- The invertible element is the generator. -/
theorem generatorUnit_val (a b : R) [Invertible b] {n : ℕ} (i : Fin (n - 1)) :
    (generatorUnit a b i : HeckeAlgebraB R a b n) = T a b i :=
  rfl

/-- Its inverse is `b⁻¹ (T i - a)`. -/
theorem generatorUnit_inv (a b : R) [Invertible b] {n : ℕ} (i : Fin (n - 1)) :
    (generatorUnit a b i)⁻¹.val = ⅟b • (T a b i - algebraMap R _ a) := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- For the relation `(T i - v) (T i + v⁻¹) = 0` the inverse of `T i` is `T i - (v - v⁻¹)`. -/
theorem generatorUnit_inv_one [Invertible (1 : R)] (v : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (generatorUnit ((v : R) - ↑v⁻¹) 1 i)⁻¹.val = T _ 1 i - algebraMap R _ ((v : R) - ↑v⁻¹) := by
  rw [generatorUnit_inv, invOf_one, one_smul]

/-- The Artin generators of the braid group go to the generators, and so do their inverses. -/
theorem braidHom_σ (a b : R) [Invertible b] {n : ℕ} (i : Fin (n - 1)) :
    braidHom a b n (Braid.BraidGroup.σ i) = generatorUnit a b i :=
  congrArg Units.val (Braid.BraidGroup.lift_σ ..)

/-- For the parameters `(1, 0)` the generator on two strands is not invertible. -/
theorem not_isUnit_T : ¬ IsUnit (T (1 : ℤ) 0 (n := 2) 0) := fun h => by
  have h0 : IsHeckeFamily (1 : ℤ) 0 2 fun _ => (0 : ℤ) :=
    ⟨fun _ => by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have := h.map (lift h0)
  rw [lift, HeckeAlgebraB.lift_T] at this
  exact not_isUnit_zero this

end Published2.HeckeTower.GeneratorUnitSanity
