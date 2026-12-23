import Canon.TangleGeneral.Local.Proofs.Extension

/-!
# Theories as pairs

The invariant of the induction on the dimension: restriction to a part and to a cell with boundary
there is a weak equivalence from the maps out of a diagram onto the components of pairs which it
meets.  For the tangles of one dimension, their part without critical points of the last time and
the cap, this says that a theory is a theory without critical points with a universal cap, as the
next dimension uses on the two halves of the boundary of its cap.  It follows from evaluation along
the part on all maps and on chosen components of pairs, which are then those that are met.

## Main definitions

* `TangleGeneral.IsPairsForm Z h`: taking pairs is a weak equivalence onto the components it meets.

## Main results

* `TangleGeneral.range_toPairs_eq_of_evaluation`
* `TangleGeneral.IsPairsForm.of_evaluation`
-/

open CategoryTheory Simplicial Opposite Limits
open Canon (mapSpace componentsSubcomplex componentsLift)
open TangleGeneral.Local (toPairs)

noncomputable section

namespace TangleGeneral

variable {J : Type} [SmallCategory J] {Z O B X Y : J ⥤ SSet.{0}} {w : O ⟶ X} {i : O ⟶ B}
  {a : X ⟶ Y} {c : B ⟶ Y}

/-- **Maps into `Z` as pairs**: taking pairs is a weak equivalence onto the components of pairs
which it meets. -/
def IsPairsForm (Z : J ⥤ SSet.{0}) (h : w ≫ a = i ≫ c) : Prop :=
  Canon.IsWeakEquivalence (componentsLift (Set.range (SSet.mapπ₀ (toPairs Z h))) (toPairs Z h)
    fun y ↦ ⟨SSet.π₀.mk y, SSet.mapπ₀_mk _ y⟩)

variable (h : w ≫ a = i ≫ c)
  {S : Set (SSet.π₀ (pullback (mapSpace.precomp w Z) (mapSpace.precomp i Z) : SSet.{0}))}
  (hmem : ∀ y, SSet.π₀.mk ((toPairs Z h).app (op ⦋0⦌) y) ∈ S) {P : J ⥤ SSet.{0}} (p : P ⟶ X)
  (hS : Canon.IsWeakEquivalence ((componentsSubcomplex _ S).ι ≫ pullback.fst _ _ ≫
    mapSpace.precomp p Z))
  (hY : Canon.IsWeakEquivalence (mapSpace.precomp (p ≫ a) Z))

include hS hY

/-- Taking pairs is a weak equivalence onto chosen components, by two out of three. -/
theorem isWeakEquivalence_componentsLift_toPairs :
    Canon.IsWeakEquivalence (componentsLift S (toPairs Z h) hmem) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left hS).1 ?_
  rwa [Canon.componentsLift_ι_assoc, toPairs, pullback.lift_fst_assoc,
    ← Canon.mapSpace.precomp_comp]

include hmem

/-- Chosen components on which evaluation is a weak equivalence are those which are met. -/
theorem range_toPairs_eq_of_evaluation : Set.range (SSet.mapπ₀ (toPairs Z h)) = S := by
  refine subset_antisymm ?_ fun q hq ↦ ?_
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    rw [SSet.mapπ₀_mk]
    exact hmem y
  · obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
    let q' := SSet.yonedaEquiv (componentsLift S (SSet.const (X := Δ[0]) q)
      fun z ↦ by simpa [SSet.const_app] using hq)
    have e : (componentsSubcomplex _ S).ι.app (op ⦋0⦌) q' = q := by
      rw [← SSet.yonedaEquiv_comp, Canon.componentsLift_ι]
      simp [SSet.yonedaEquiv_const]
    obtain ⟨y, hy⟩ := (isWeakEquivalence_componentsLift_toPairs h hmem p hS hY).bijective_mapπ₀.2
      (SSet.π₀.mk q')
    exact ⟨y, by rw [← Canon.componentsLift_ι S (toPairs Z h) hmem, SSet.mapπ₀_comp_apply, hy,
      SSet.mapπ₀_mk, e]⟩

/-- **The pairs form from evaluation.** -/
theorem IsPairsForm.of_evaluation : IsPairsForm Z h := by
  obtain rfl := range_toPairs_eq_of_evaluation h hmem p hS hY
  exact isWeakEquivalence_componentsLift_toPairs h hmem p hS hY

end TangleGeneral
