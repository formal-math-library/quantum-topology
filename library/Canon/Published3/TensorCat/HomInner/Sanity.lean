/-
Tests of the inner product of morphisms.
-/
import Canon.Lemmas.Links3.TensorCat.HomInner
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.CStarModels
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Published3.TensorCat.HomInner
import Canon.TensorCat.Witnesses.SignTwist

/-!
# Tests of the inner product of morphisms

In the category of finite-dimensional Hilbert spaces a morphism from `ℂ` to `H` is a vector of `H`,
and the inner product is the one of `H`.  For a signed conjugation of two lines the form is not
positive.
-/

namespace Published3.HomInnerSanity

open CategoryTheory TensorCat DaggerCategory MonoidalCategory

attribute [local instance] FdHilb.adjointDagger

/-- The inner product of two operators from `ℂ` to a Hilbert space is that of the values at `1`. -/
theorem exists_homInner_eq_inner : ∃ hS : Function.Bijective (algebraMap ℂ (End (𝟙_ FdHilb))),
    ∀ (H : FdHilb) (f g : 𝟙_ FdHilb ⟶ H), homInner hS f g = inner ℂ (f (1 : ℂ)) (g (1 : ℂ)) := by
  have := simple_unit (C := FdHilb) ℂ
  refine ⟨IsLocallyFinite.bijective_algebraMap_end ℂ _, fun H f g => homInner_eq_iff.2 ?_⟩
  have h1 (z : ℂ) : inner ℂ (1 : ℂ) z = z := by simp
  refine LinearMap.ext_ring ((h1 _).symm.trans ?_)
  exact (FdHilb.adjoint_inner_right f (1 : ℂ) _).trans (mul_one _).symm

/-- For complex numbers as morphisms the inner product of `z` and `w` is `z̄ w`. -/
theorem exists_homInner_eq_star_mul :
    ∃ hS : Function.Bijective (algebraMap ℂ (End (⟨⟩ : OneObject ℂ))),
      ∀ z w : ℂ,
        homInner hS (OneObject.ofElem ⟨⟩ ⟨⟩ z) (OneObject.ofElem ⟨⟩ ⟨⟩ w) = star z * w := by
  refine ⟨⟨fun a b h => ?_, fun f => ⟨OneObject.toElem f, mul_one (OneObject.toElem f)⟩⟩,
    fun z w => homInner_eq_iff.2 (mul_one (star z * w)).symm⟩
  exact (mul_one a).symm.trans ((congrArg OneObject.toElem h).trans (mul_one b))

/-- For the signed conjugation of two lines the form is not positive. -/
theorem exists_homInner_eq_neg_one : ∃ (S X : SignedLine)
    (hS : Function.Bijective (algebraMap ℂ (End S))) (f : S ⟶ X), homInner hS f f = -1 := by
  refine ⟨⟨false⟩, ⟨true⟩, ⟨fun a b h => ?_, fun f => ⟨f, mul_one (SignedLine.toComplex f)⟩⟩,
    SignedLine.ofComplex _ _ 1, homInner_eq_iff.2 ?_⟩
  · exact (mul_one a).symm.trans ((congrArg SignedLine.toComplex h).trans (mul_one b))
  · refine (SignedLine.comp_dagger_self _).trans ?_
    change SignedLine.sign _ * SignedLine.sign _ * (Complex.normSq 1 : ℂ) = -1 * 1
    simp [SignedLine.sign]

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] {S X Y : C}
  (hS : Function.Bijective (algebraMap ℂ (End S)))

/-- Composition with `x†` is adjoint to composition with `x`. -/
theorem homInner_comp (f : S ⟶ X) (x : X ⟶ Y) (g : S ⟶ Y) :
    homInner hS (f ≫ x) g = homInner hS f (g ≫ dagger x) :=
  homInner_eq_iff.2 <| by rw [dagger_comp, ← Category.assoc, comp_dagger_eq]

/-- It is the form of `TensorCat.daggerInner`, with the two morphisms exchanged. -/
theorem homInner_eq_daggerInner [IsLocallyFinite ℂ C] [Simple S] (f g : S ⟶ X) :
    homInner hS f g = daggerInner g f :=
  homInner_eq_iff.2 (comp_dagger_eq_daggerInner_smul g f)

end Published3.HomInnerSanity
