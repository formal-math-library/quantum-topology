/-
Tests for twisted half-braidings.
-/
import Canon.Lemmas.Links2.TwistedHalfBraiding
import Canon.Lemmas.TensorCat.PointedSkel
import Canon.Published2.TwistedHalfBraiding
import Canon.TensorCat.DrinfeldCocenter
import Canon.TensorCat.QuadrupleDual
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Tests for twisted half-braidings

* For a monoidal functor the conditions can be written with its comparisons `T Y ⊗ T Z ≅ T (Y ⊗ Z)`.
* For the double dual the invertible twisted half-braidings are those of the Drinfeld cocentre.
* For the identity functor the invertible ones are Mathlib's half-braidings.
* In the category of the simple objects graded by a monoid, with the functor that relabels them by
  an endomorphism `φ`, a natural transformation is a twisted half-braiding if and only if its
  scalars are multiplicative. For a group the object of label `a` has one if and only if `φ` is the
  conjugation by `a`.
-/

namespace Published2.TwistedHalfBraiding.Sanity

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

section

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For a monoidal functor the two conditions give the values at the unit object and at a tensor
product. -/
theorem monoidal_iff (T : C ⥤ C) [T.Monoidal] {X : C} (σ : tensorLeft X ⟶ T ⋙ tensorRight X) :
    IsTwistedHalfBraiding T σ ↔ σ.app (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv ≫ ε T ▷ X ∧
      ∀ Y Z : C, σ.app (Y ⊗ Z) =
        (α_ X Y Z).inv ≫ σ.app Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ σ.app Z ≫
          (α_ (T.obj Y) (T.obj Z) X).inv ≫ μ T Y Z ▷ X := by
  have h₁ := (whiskerRightIso (Functor.Monoidal.εIso T) X).comp_inv_eq (f := σ.app (𝟙_ C))
    (g := (ρ_ X).hom ≫ (λ_ X).inv)
  have h₂ (Y Z : C) := (whiskerRightIso (Functor.Monoidal.μIso T Y Z) X).comp_inv_eq
    (f := σ.app (Y ⊗ Z)) (g := (α_ X Y Z).inv ≫ σ.app Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫
      T.obj Y ◁ σ.app Z ≫ (α_ (T.obj Y) (T.obj Z) X).inv)
  simp only [Category.assoc] at h₁ h₂
  exact ⟨fun h => ⟨h₁.1 h.unit, fun Y Z => (h₂ Y Z).1 (h.tensor Y Z)⟩,
    fun h => ⟨h₁.2 h.1, fun Y Z => (h₂ Y Z).2 (h.2 Y Z)⟩⟩

/-- For the double dual, the invertible twisted half-braidings are those of the Drinfeld
cocentre. -/
theorem doubleDual_iff [RightRigidCategory C] {X : C} :
    letI := (doubleRightDualCore C).toMonoidal
    ∀ σ : tensorLeft X ≅ doubleDualFunctor C ⋙ tensorRight X,
      IsTwistedHalfBraiding (doubleDualFunctor C) σ.hom ↔
        DrinfeldCocenter.IsTwistedHalfBraiding fun Y => σ.app Y := by
  let := (doubleRightDualCore C).toMonoidal
  exact fun σ => (monoidal_iff _ σ.hom).trans
    ⟨fun h => ⟨fun _ _ f => σ.hom.naturality f, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- For the identity functor, the invertible twisted half-braidings are the half-braidings. -/
theorem id_iff {X : C} (σ : tensorLeft X ≅ 𝟭 C ⋙ tensorRight X) :
    IsTwistedHalfBraiding (𝟭 C) σ.hom ↔ ∃ b : HalfBraiding X, ∀ Y, b.β Y = σ.app Y := by
  refine (monoidal_iff _ σ.hom).trans ⟨fun h => ⟨⟨fun Y => σ.app Y, fun Y Z => (h.2 Y Z).trans ?_,
    fun f => σ.hom.naturality f⟩, fun _ => rfl⟩, fun ⟨b, hb⟩ => ?_⟩
  · simp
  · have h (Y Z : C) : σ.hom.app (Y ⊗ Z) = (α_ X Y Z).inv ≫ σ.hom.app Y ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ σ.hom.app Z ≫ (α_ Y Z X).inv ≫ μ (𝟭 C) Y Z ▷ X := by
      have := b.monoidal Y Z
      simp only [hb] at this
      simpa using this
    exact ⟨app_tensorUnit _ σ h, h⟩

end

/-- In the category of the simple objects graded by a monoid, with the functor that relabels them by
`φ`, a natural transformation is a twisted half-braiding if and only if its scalars are
multiplicative. -/
theorem iff_multiplicative : ∀ {A : Type} [Monoid A] (φ : A →* A) {X : PointedSkel ℚ A}
    (σ : tensorLeft X ⟶ PointedSkel.mapFunctor ℚ φ ⋙ tensorRight X),
    IsTwistedHalfBraiding (PointedSkel.mapFunctor ℚ φ) σ ↔
      ∃ c : A →* ℚ, ∀ b, (σ.app ⟨b⟩).1 = c b := by
  refine fun φ X σ => ⟨fun h => ⟨⟨⟨fun b => (σ.app ⟨b⟩).1, ?_⟩, fun b c => ?_⟩, fun _ => rfl⟩,
    fun ⟨c, hc⟩ => ⟨?_, fun Y Z => ?_⟩⟩
  · exact ((mul_one _).symm.trans (congrArg Subtype.val h.unit)).trans (by simp)
  · exact ((mul_one _).symm.trans (congrArg Subtype.val (h.tensor ⟨b⟩ ⟨c⟩))).trans (by simp)
  · exact PointedSkel.hom_ext ((mul_one _).trans ((hc 1).trans (by simp)))
  · exact PointedSkel.hom_ext ((mul_one _).trans ((hc (Y.as * Z.as)).trans (by simp [hc])))

/-- In the category of the simple objects graded by a group, with the functor that relabels them by
`φ`, the object of label `a` has a twisted half-braiding if and only if `φ` is the conjugation
by `a`. -/
theorem exists_iff_conj : ∀ {A : Type} [Group A] (φ : A →* A) (a : A),
    (∃ σ : tensorLeft (⟨a⟩ : PointedSkel ℚ A) ⟶ PointedSkel.mapFunctor ℚ φ ⋙ tensorRight ⟨a⟩,
      IsTwistedHalfBraiding (PointedSkel.mapFunctor ℚ φ) σ) ↔ ∀ b, φ b = a * b * a⁻¹ := by
  refine fun φ a => ⟨fun ⟨σ, h⟩ b => eq_mul_inv_of_mul_eq ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := (iff_multiplicative φ σ).1 h
    by_contra e
    exact ((Group.isUnit b).map c).ne_zero
      ((hc b).symm.trans (PointedSkel.val_eq_zero (σ.app ⟨b⟩) (Ne.symm e)))
  · exact ⟨(PointedSkel.natIsoOfScalars (fun Y => (eq_mul_inv_iff_mul_eq.1 (h Y.as)).symm) 1
      fun f => by simp).hom, (iff_multiplicative φ _).2 ⟨1, fun _ => rfl⟩⟩

end Published2.TwistedHalfBraiding.Sanity
