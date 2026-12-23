import Canon.TangleGeneral.Descent.Proofs.Reading
import Canon.TangleGeneral.Glued.Proofs.Twisted.Sections

/-!
# Restriction of sections of theories over simplices

Theories over the simplices of a space over the planes pull back along maps over the planes, so
their sections restrict, and the section of a restricted theory is the restricted section.
Theories with strict base only depend on the labelled tangles up to levelwise weak equivalence.

## Main definitions

* `TangleGeneral.Descent.restrictSections c f hf`: restriction of sections along a map of spaces
  over the planes.

## Main results

* `TangleGeneral.Descent.reading_restrictSections`: the reading commutes with restriction.
-/

open CategoryTheory Simplicial Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceRestrict sectionSpaceRestrict_ι)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {π : C(X, Planes r e n)} {π' : C(Y, Planes r e n)}

/-- The theories over the simplices of a space pull back from those of a space under it. -/
theorem isPullback_valueMap (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    IsPullback (pullback.snd (proj r c) (singPlanes π)) (valueMap c f hf)
      (TopCat.toSSet.map (TopCat.ofHom f)) (pullback.snd (proj r c) (singPlanes π')) := by
  refine (IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (proj r c) (singPlanes π'))).flip
  have h : TopCat.toSSet.map (TopCat.ofHom f) ≫ singPlanes π' = singPlanes π := by
    rw [← Functor.map_comp]
    exact congrArg TopCat.toSSet.map (TopCat.hom_ext (ContinuousMap.ext hf))
  rw [h, pullback.lift_fst, Category.comp_id]
  exact IsPullback.of_hasPullback _ _

/-- **Restriction of sections** along a map of spaces over the planes. -/
def restrictSections (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    sectionSpace (pullback.snd (proj r c) (singPlanes π')) ⟶
      sectionSpace (pullback.snd (proj r c) (singPlanes π)) :=
  sectionSpaceRestrict (isPullback_valueMap c f hf)

/-- **The section of a restricted theory is the restricted section.** -/
@[reassoc]
theorem reading_restrictSections (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    restrictTheories c f hf ≫ reading c π = reading c π' ≫ restrictSections c f hf := by
  have := Glued.mono_sectionSpaceι_map (isPullback_valueMap c f hf)
  refine (cancel_mono (sectionSpaceι _ ≫ (ihom (singularSpace X)).map (valueMap c f hf))).1 ?_
  rw [Category.assoc, Category.assoc, restrictSections, sectionSpaceRestrict_ι]
  exact reading_naturality c f hf

end TangleGeneral.Descent
