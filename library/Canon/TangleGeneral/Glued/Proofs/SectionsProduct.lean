import Canon.TangleGeneral.Glued.Proofs.Twisted.Sections
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Sections over a product

Maps over a product `S ⊗ P` are pushed forward to `P`: a point over a point of `P` is a family of
points over its slice.  The sections of the push-forward are the sections over the product, and
sections are carried along trivial fibrations over the base by trivial fibrations.

## Main definitions

* `TangleGeneral.Glued.alongSnd σ`: the push-forward.
* `TangleGeneral.Glued.sectionsAlongSndIso σ`: its sections are those over the product.

## Main results

* `TangleGeneral.Glued.rlp_sectionSpaceMap`: sections carried along a trivial fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {S P W W' T Y : SSet.{0}} (σ : W ⟶ S ⊗ P)

/-- The families over slices of a map over a product. -/
abbrev alongSnd : SSet.{0} :=
  pullback ((ihom S).map σ) ((ihom.coev S).app P)

/-- The base point of a family over a slice. -/
abbrev alongSndProj : alongSnd σ ⟶ P :=
  pullback.snd _ _

/-- The push-forward of a Kan fibration is a Kan fibration. -/
theorem fibration_alongSndProj [Fibration σ] :
    Fibration (alongSndProj σ) :=
  Canon.fibration_pullback_snd _ _

/-- Currying is natural in the values. -/
theorem ihomCurry_natural (f : W ⟶ W') :
    (ihom (S ⊗ P)).map f ≫ MonoidalClosed.ihomCurry S P W' =
      MonoidalClosed.ihomCurry S P W ≫ (ihom P).map ((ihom S).map f) := by
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_uncurry_ihomCurry, MonoidalClosed.uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, Category.assoc, ihom.ev_naturality]

/-- The identity of a product, curried, is the identity of the factor followed by the unit. -/
theorem idPoint_ihomCurry :
    idPoint (S ⊗ P) ≫ MonoidalClosed.ihomCurry S P (S ⊗ P) =
      idPoint P ≫ (ihom P).map ((ihom.coev S).app P) := by
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_uncurry_ihomCurry, MonoidalClosed.uncurry_natural_right, idPoint,
    idPoint, MonoidalClosed.uncurry_curry, associator_inv_naturality_right_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.curry_id_eq_coev,
    MonoidalClosed.uncurry_curry]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- **The sections of the push-forward are the sections over the product.** -/
def sectionsAlongSndIso : sectionSpace (alongSndProj σ) ≅ sectionSpace σ :=
  ((IsPullback.of_hasPullback ((ihom P).map (alongSndProj σ)) (idPoint P)).flip.paste_vert
    ((IsPullback.of_hasPullback ((ihom S).map σ) ((ihom.coev S).app P)).flip.map
      (ihom P))).isoPullback ≪≫
    asIso (pullback.map _ _ _ _ (𝟙 _) (MonoidalClosed.ihomCurryIso S P W).inv
      (MonoidalClosed.ihomCurryIso S P (S ⊗ P)).inv
      (by rw [Iso.comp_inv_eq, Category.id_comp]
          exact (idPoint_ihomCurry (S := S) (P := P)).symm)
      (by rw [Iso.comp_inv_eq, Category.assoc]
          exact ((Iso.inv_hom_id_assoc (MonoidalClosed.ihomCurryIso S P W) _).symm.trans
            (congrArg (_ ≫ ·) (ihomCurry_natural σ).symm)))) ≪≫
    pullbackSymmetry _ _

/-- **Sections carried along a trivial fibration over the base** form a trivial fibration. -/
theorem rlp_sectionSpaceMap {π : W ⟶ T} {ρ : Y ⟶ T} (a : W ⟶ Y) (ha : a ≫ ρ = π)
    (h : (MorphismProperty.monomorphisms SSet.{0}).rlp a) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (sectionSpaceMap a ha) := by
  have sq : IsPullback (sectionSpaceι π) (sectionSpaceMap a ha) ((ihom T).map a)
      (sectionSpaceι ρ) := by
    refine (IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := (ihom T).map ρ) ?_
      (sectionSpaceMap_ι a ha) (IsPullback.of_hasPullback _ _).flip).flip
    rw [sectionSpaceMap, pullback.lift_snd, ← Functor.map_comp, ha]
    exact (IsPullback.of_hasPullback _ _).flip
  exact MorphismProperty.of_isPullback sq (Canon.rlp_monomorphisms_ihom_map h T)

end TangleGeneral.Glued
