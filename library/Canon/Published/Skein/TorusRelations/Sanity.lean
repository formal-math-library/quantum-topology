/-
Tests for the relations of the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.TorusPresentation
import Canon.Published.Skein.TorusRelations
import Canon.Skein.TorusGenerators.Sanity
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the relations of the skein algebra of the torus

* The curves of slopes `(1, 0)`, `(0, 1)` and `(1, 1)` satisfy the four relations in the skein
  algebra of the torus.
* These curves generate the skein algebra of the torus, and the relators span the relations.
* The relators are computed for three rational numbers, and the cubic relation does not follow from
  the other three.
* An algebra map sends relators to relators, so three elements satisfy the relations exactly when
  the map from the free algebra on three letters kills the relators there.
-/

namespace Published.Skein.TorusRelationsTests

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The four relators written out. -/
theorem mem_torusRelators (A : Rˣ) (x₁ x₂ x₃ r : B) :
    r ∈ torusRelators A ![x₁, x₂, x₃] ↔
      r = (A : R) • (x₁ * x₂) - (↑A⁻¹ : R) • (x₂ * x₁) - ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • x₃ ∨
      r = (A : R) • (x₂ * x₃) - (↑A⁻¹ : R) • (x₃ * x₂) - ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • x₁ ∨
      r = (A : R) • (x₃ * x₁) - (↑A⁻¹ : R) • (x₁ * x₃) - ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • x₂ ∨
      r = (A : R) ^ 2 • x₁ ^ 2 + (↑A⁻¹ : R) ^ 2 • x₂ ^ 2 + (A : R) ^ 2 • x₃ ^ 2 -
        (A : R) • (x₁ * x₂ * x₃) - (2 * (A : R) ^ 2 + 2 * (↑A⁻¹ : R) ^ 2) • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  · rintro (rfl | rfl | rfl | h)
    exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl h]

/-- The curves of slopes `(1, 0)`, `(0, 1)` and `(1, 1)` satisfy the relations in the skein algebra
of the torus. -/
theorem torusRelators_torus (R : Type*) [CommRing R] (A : Rˣ) :
    torusRelators A ![_root_.Skein.torusY R A, _root_.Skein.torusX R A, _root_.Skein.torusZ R A] =
      {0} := by
  ext r
  rw [mem_torusRelators,
    sub_eq_zero.2 (_root_.Skein.TorusGeneratorsSanity.smul_torusY_mul_torusX_sub R A),
    sub_eq_zero.2 (_root_.Skein.TorusGeneratorsSanity.smul_torusX_mul_torusZ_sub R A),
    sub_eq_zero.2 (_root_.Skein.TorusGeneratorsSanity.smul_torusZ_mul_torusY_sub R A),
    _root_.Skein.TorusGeneratorsSanity.torus_cubic_relation R A]
  simp

/-- **The theorem of Bullock and Przytycki.** The curves of the slopes `(1, 0)`, `(0, 1)` and
`(1, 1)` generate the skein algebra of the torus, and the relations between them are the two-sided
ideal that the relators span. -/
theorem presentation_torus (R : Type*) [CommRing R] (A : Rˣ) :
    let f := FreeAlgebra.lift R
      ![_root_.Skein.torusY R A, _root_.Skein.torusX R A, _root_.Skein.torusZ R A]
    Function.Surjective f ∧
      TwoSidedIdeal.ker f = TwoSidedIdeal.span (torusRelators A (FreeAlgebra.ι R)) := by
  have e : torusRelators A (FreeAlgebra.ι R) =
      _root_.Skein.TorusProductToSum.presentationRelations A := by
    rw [_root_.Skein.TorusProductToSum.presentationRelations_eq]
    ext r
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · fin_cases i
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl rfl]
  obtain ⟨b, hb⟩ := _root_.Skein.exists_basis_repFamily_torusThreaded
    (_root_.Skein.span_repFamily_torusThreaded_eq_top _ _
      (_root_.Skein.span_curveClass_torus_eq_top _ _)) R A
  have hT := _root_.Skein.torusThreaded_isThreadedFamily R A
  have h := hT.presentation_of_basis (z := A) b hb (u := (1, 0)) (v := (0, 1)) (Or.inl rfl)
    (hT.mul_eq _ _ rfl rfl rfl)
  have h₁ : _root_.Skein.torusThreaded R A ((1, 0) + (0, 1)) =
    _root_.Skein.torusThreaded R A (1, 1) := rfl
  rw [h₁, _root_.Skein.torusThreaded_of_isCoprime R A isCoprime_one_left,
    _root_.Skein.torusThreaded_of_isCoprime R A isCoprime_one_right,
    _root_.Skein.torusThreaded_of_isCoprime R A isCoprime_one_left] at h
  rw [e]
  exact h

/-- The relators of the rational numbers `1`, `2`, `3` at `A = 2`. -/
theorem torusRelators_two :
    torusRelators (Units.mk0 (2 : ℚ) two_ne_zero) ![(1 : ℚ), 2, 3] =
      {-33 / 4, 21 / 4, -3, 41 / 2} := by
  ext r
  rw [mem_torusRelators]
  norm_num

/-- Three matrices over the field with seven elements that satisfy the relations at the sixth root
of unity `3` and do not commute. -/
theorem torusRelators_seven (A : (ZMod 7)ˣ) (hA : (A : ZMod 7) = 3) :
    torusRelators A ![(!![2, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod 7)), !![0, 2; 1, 1],
      !![0, 3; 3, -1]] ⊆ {0} := by
  have hi : ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 := by
    have h : ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 * ((A : ZMod 7) * ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7)) := by
      rw [hA, ← mul_assoc]
      have h₁ : (5 : ZMod 7) * 3 = 1 := by decide
      rw [h₁, one_mul]
    rw [h, Units.mul_inv, mul_one]
  intro r hr
  rw [mem_torusRelators, hA, hi] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- The cubic relation does not follow from the other three: at `A = 1` the elements `0`, `0`, `0`
of the rational numbers satisfy those, and their cubic relator is `-4`. -/
theorem torusRelators_zero : torusRelators (1 : ℚˣ) ![(0 : ℚ), 0, 0] = {0, -4} := by
  ext r
  rw [mem_torusRelators]
  norm_num

/-- An algebra map sends the relators of three elements to the relators of their images. -/
theorem image_torusRelators {B' : Type*} [Ring B'] [Algebra R B'] (f : B →ₐ[R] B') (A : Rˣ)
    (x : Fin 3 → B) : f '' torusRelators A x = torusRelators A (f ∘ x) := by
  rw [torusRelators, torusRelators, Set.image_insert_eq, _root_.Skein.cyclicCommutatorRelators,
    _root_.Skein.cyclicCommutatorRelators, ← Set.range_comp]
  congr 1
  · simp [cubicRelator]
  · simp [Function.comp_def]

/-- Three elements satisfy the relations exactly when the algebra map from the free algebra that
sends the letters to them kills the relators of the letters. -/
theorem torusRelators_lift (A : Rˣ) (x : Fin 3 → B) :
    torusRelators A x ⊆ {0} ↔
      ∀ r ∈ torusRelators A (FreeAlgebra.ι R), FreeAlgebra.lift R x r = 0 := by
  have h := image_torusRelators (FreeAlgebra.lift R x) A (FreeAlgebra.ι R)
  rw [FreeAlgebra.ι_comp_lift] at h
  rw [← h, Set.image_subset_iff]
  rfl

end Published.Skein.TorusRelationsTests
