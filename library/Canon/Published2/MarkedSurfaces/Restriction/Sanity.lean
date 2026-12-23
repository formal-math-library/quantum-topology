/-
Tests for the restriction of marked surfaces to open subsets.
-/
import Canon.Published2.MarkedSurfaces.Restriction

/-!
# Tests for the restriction of marked surfaces

* The marked points of the restriction are those of the surface that lie in the open subset, and
  the inclusion is a morphism of marked surfaces.  No other choice of marked points has this
  property.
* The marked plane restricted to all of it keeps its marked point, restricted to the complement of
  the origin it has none.
* Surfaces without marked points have restrictions without marked points.
-/

noncomputable section

namespace Published2.MarkedSurfaces.RestrictionSanity

universe u

open CategoryTheory FactorizationHomology TopologicalSpace

variable (S : MarkedPointSurface.{u}) (U : Opens S.surface)

/-- **A point of the restriction is marked exactly when it is marked in the surface.** -/
theorem mem_marks_restrict (p : (restrict S U).surface) :
    p ∈ (restrict S U).marks ↔ (show U from p).1 ∈ S.marks :=
  Finset.mem_preimage (hf := Subtype.val_injective.injOn)

/-- The inclusion of the restriction is a morphism of marked surfaces. -/
theorem map_ofRestrict_mem_marks_iff (p : (restrict S U).surface) :
    (Surface.forget false).map (S.surface.ofRestrict U) p ∈ S.marks ↔
      p ∈ (restrict S U).marks := by
  rw [mem_marks_restrict]
  exact iff_of_eq (congrArg (· ∈ S.marks) (S.surface.toContinuousMap_ofRestrict U p))

/-- The inclusion of the restriction. -/
def inclusion : restrict S U ⟶ S :=
  ⟨S.surface.ofRestrict U, map_ofRestrict_mem_marks_iff S U⟩

/-- **The marked points are the only ones for which the inclusion is a morphism** of marked
surfaces. -/
theorem eq_restrict (m : Finset (S.surface.restrict U).carrier)
    (hm : ∀ p ∈ m, ¬ (S.surface.restrict U).corners.IsBoundaryPoint p)
    (h : ∀ p, (Surface.forget false).map (S.surface.ofRestrict U) p ∈ S.marks ↔ p ∈ m) :
    (⟨S.surface.restrict U, m, hm⟩ : MarkedPointSurface.{u}) = restrict S U := by
  obtain rfl : m = (restrict S U).marks :=
    Finset.ext fun p => (h p).symm.trans (map_ofRestrict_mem_marks_iff S U p)
  rfl

/-- A surface without marked points has restrictions without marked points. -/
theorem restrict_unmarked (M : Surface.{u} false) (U : Opens M) :
    restrict (MarkedPointSurface.unmarked M) U = MarkedPointSurface.unmarked (M.restrict U) :=
  (eq_restrict (MarkedPointSurface.unmarked M) U ∅ (by simp)
    fun _ => iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)).symm

/-- The marked plane restricted to all of it has a marked point. -/
theorem marks_restrict_top :
    (restrict MarkedPointSurface.markedPlane.{u} ⊤).marks.Nonempty :=
  ⟨(⟨ModelDisk.ofPlane 0, trivial⟩ : (⊤ : Opens MarkedPointSurface.markedPlane.{u}.surface)),
    (mem_marks_restrict _ _ _).2 (Finset.mem_singleton_self _)⟩

/-- **The marked plane without its origin** has no marked point. -/
theorem marks_restrict_compl :
    (restrict MarkedPointSurface.markedPlane.{u}
      ⟨{ModelDisk.ofPlane 0}ᶜ, isOpen_compl_singleton⟩).marks = ∅ :=
  Finset.eq_empty_of_forall_notMem fun p hp =>
    (show ({ModelDisk.ofPlane 0}ᶜ : Set _) from p).2
      (Finset.mem_singleton.1 ((mem_marks_restrict _ _ p).1 hp))

end Published2.MarkedSurfaces.RestrictionSanity

end
