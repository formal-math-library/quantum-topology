import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.TangleGeneral.Glued.Proofs.Evaluation

/-!
# Boundary values of sections of caps

Sections of a bundle are pulled back along a map of bases, and a section of caps so has boundary
values: the values of its restriction to the boundaries of the discs.

## Main definitions

* `TangleGeneral.Glued.sectionSpaceRestrict`: sections pulled back along a map of bases.
* `TangleGeneral.Glued.discValues`: the boundary values of a section of caps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {W W' E S' T : SSet.{0}}

/-- The identity point, carried forward or back along a map, is that map. -/
theorem idPoint_natural (a : S' ⟶ T) :
    idPoint S' ≫ (ihom S').map a = idPoint T ≫ (MonoidalClosed.pre a).app T := by
  refine uncurry_injective ?_
  rw [uncurry_natural_right, uncurry_pre_app, idPoint, idPoint, uncurry_curry, uncurry_curry,
    whiskerRight_fst]

variable {π : W ⟶ T} {π' : W' ⟶ S'} {b : W' ⟶ W} {a : S' ⟶ T}

/-- Sections are pulled back along a map of bases. -/
def sectionSpaceRestrict (sq : IsPullback π' b a π) : sectionSpace π ⟶ sectionSpace π' :=
  pullback.lift
    ((sq.map (ihom S')).lift (pullback.snd _ _ ≫ idPoint S')
      (sectionSpaceι π ≫ (MonoidalClosed.pre a).app W) (by
        rw [Category.assoc, idPoint_natural, Category.assoc, ← NatTrans.naturality]
        exact (pullback.condition_assoc _).symm))
    (pullback.snd _ _) (IsPullback.lift_fst _ _ _ _)

/-- The family of a pulled back section. -/
@[reassoc]
theorem sectionSpaceRestrict_ι (sq : IsPullback π' b a π) :
    sectionSpaceRestrict sq ≫ sectionSpaceι π' ≫ (ihom S').map b =
      sectionSpaceι π ≫ (MonoidalClosed.pre a).app W := by
  exact (pullback.lift_fst_assoc _ _ _ _).trans (IsPullback.lift_snd _ _ _ _)

/-- The boundary values of a section of caps. -/
def discValues (sq : IsPullback π' b a π) (e : W' ⟶ E) :
    sectionSpace π ⟶ (ihom S').obj E :=
  sectionSpaceRestrict sq ≫ sectionSpaceι π' ≫ (ihom S').map e

/-- A trivial fibration is a Kan fibration. -/
theorem fibration_of_rlp {X Y : SSet.{0}} {f : X ⟶ Y}
    (h : (MorphismProperty.monomorphisms SSet.{0}).rlp f) : Fibration f :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 fun _ _ i hi =>
    h i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)

end TangleGeneral.Glued
