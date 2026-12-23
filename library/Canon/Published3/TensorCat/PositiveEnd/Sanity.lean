/-
Tests of positive endomorphisms.
-/
import Canon.Lemmas.TensorCat.CStar.OfPositive
import Canon.Lemmas.TensorCat.CStarModels
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Published3.TensorCat.PositiveEnd
import Canon.TensorCat.Witnesses.SignTwist
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Tests of positive endomorphisms

The positive endomorphisms of a finite-dimensional Hilbert space are the positive operators, and for
a C*-algebra, as a category with one object, they are the positive elements.  In a semisimple
C*-category they are the self-adjoint endomorphisms that have no negative value on a morphism out of
a simple object.  For a signed conjugation of two lines `f† ∘ f` need not be positive.
-/

namespace Published3.PositiveEndSanity

open CategoryTheory TensorCat DaggerCategory

section Hilbert

attribute [local instance] FdHilb.adjointDagger

/-- The positive endomorphisms of a finite-dimensional Hilbert space are the positive operators. -/
theorem isPositiveEnd_iff_isPositive {H : FdHilb} (p : H →ₗ[ℂ] H) :
    IsPositiveEnd (X := H) p ↔ p.IsPositive := by
  constructor
  · rintro ⟨g, rfl⟩
    exact LinearMap.isPositive_adjoint_comp_self (g : H →ₗ[ℂ] H)
  · intro hp
    have := FiniteDimensional.complete ℂ H
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
      ((ContinuousLinearMap.nonneg_iff_isPositive p.toContinuousLinearMap).2
        ((LinearMap.isPositive_toContinuousLinearMap_iff p).2 hp))
    exact ⟨(b : H →ₗ[ℂ] H), LinearMap.ext fun x => congrArg (fun T : H →L[ℂ] H => T x) hb⟩

end Hilbert

/-- The positive endomorphisms of one object with a C*-algebra `A` of endomorphisms are the positive
elements of `A`. -/
theorem isPositiveEnd_iff_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) : IsPositiveEnd (OneObject.ofElem ⟨⟩ ⟨⟩ a) ↔ 0 ≤ a :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.symm

/-- In a semisimple C*-category positivity is tested on the morphisms out of simple objects. -/
theorem isPositiveEnd_iff_forall_simple {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [IsSemisimpleCStarCategory C] {X : C} (p : X ⟶ X) :
    IsPositiveEnd p ↔ dagger p = p ∧ ∀ (S : C) [Simple S] (f : S ⟶ X),
      ∃ r : ℝ, 0 ≤ r ∧ f ≫ p ≫ dagger f = (r : ℂ) • 𝟙 S := by
  have := IsSemisimpleCStarCategory.isLocallyFinite C
  have := IsSemisimpleCStarCategory.isSemisimple C
  have := IsCStarCategory.isCStarCat C
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨by rw [dagger_comp, dagger_dagger], fun S _ f => ?_⟩
    refine ⟨_, (Complex.nonneg_iff.1 (daggerInner_self_nonneg (f ≫ g))).1, ?_⟩
    rw [← comp_dagger_self_eq_re_smul, dagger_comp, Category.assoc, Category.assoc]
  · rintro ⟨hp, h⟩
    obtain ⟨g, hg, hgg, -⟩ := exists_dagger_eq_self_and_comp_self_eq p hp h
    exact ⟨g, by rw [hg, hgg]⟩

/-- For the signed conjugation of two lines there is a morphism `f` with `f† ∘ f` not positive. -/
theorem exists_not_isPositiveEnd_comp_dagger :
    ∃ (X Y : SignedLine) (f : X ⟶ Y), ¬ IsPositiveEnd (f ≫ dagger f) := by
  refine ⟨⟨false⟩, ⟨true⟩, SignedLine.ofComplex _ _ 1, fun ⟨g, hg⟩ => ?_⟩
  have h := congrArg SignedLine.toComplex hg
  rw [SignedLine.comp_dagger_self, SignedLine.comp_dagger_self] at h
  have h1 : SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1) = 1 := rfl
  have h2 := congrArg Complex.re h
  simp only [SignedLine.sign, h1, Complex.normSq_one] at h2
  norm_num at h2
  linarith [Complex.normSq_nonneg (SignedLine.toComplex g)]

/-- A dagger is C*-positive if all endomorphisms `f† ∘ f` are positive. -/
theorem isCStarPositive_iff {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] :
    IsCStarPositive C ↔ ∀ (X Y : C) (f : X ⟶ Y), IsPositiveEnd (f ≫ dagger f) :=
  Iff.rfl

end Published3.PositiveEndSanity
