import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo
import Canon.TangleGeneral.Values.Proofs.Plane

/-!
# The edges of a plane of a target with adjoints

The plane in the last two of `j + 2` directions has, as its 1-morphisms and 2-morphisms, the
`(j + 1)`-morphisms and `(j + 2)`-morphisms of the target.  When these admit adjoints and the
second direction is complete, every edge of the plane has all iterated adjoints up to paths.

## Main results

* `TangleGeneral.Values.cells_plane`: the cells of the plane.
* `TangleGeneral.Values.admitsAdjoints_plane`: the plane admits adjoints.
* `TangleGeneral.Values.isAdjointable_plane`: its edges are adjointable.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace TangleGeneral.Values

/-- The cells of the plane are those of the target in the last two directions. -/
theorem cells_plane (j : ℕ) (C : Local.Diagram (j + 2)) :
    NUpleSimplicialSpace.cells 1 (plane j C) = NUpleSimplicialSpace.cells (j + 1) C := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih ((CobordismGeneral.Values.consIndex ⦋1⦌ (j + 2)).op ⋙ C)).trans
      (CobordismGeneral.Values.cells_fixFirst j.succ_pos C)

/-- The plane admits adjoints when the target does for its `(j + 1)`-morphisms. -/
theorem admitsAdjoints_plane {j : ℕ} {C : Local.Diagram (j + 2)} (hA : AdmitsAdjoints (j + 1) C) :
    AdmitsAdjoints 1 (plane j C) := by
  unfold AdmitsAdjoints at hA ⊢
  rw [cells_plane]
  exact hA

/-- The image of an edge of a diagram admitting adjoints is adjointable in every diagram complete
in its second direction. -/
theorem isAdjointable_mapPoint {B Y : Local.Diagram 2} (hA : AdmitsAdjoints 1 B)
    (hc : SatisfiesCSS Y 1) (F : B ⟶ Y)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 B) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 Y) (mapPoint (cellsMap 1 F) f) := by
  refine ⟨Set.range (mapPoint (cellsMap 1 F)), ⟨f, rfl⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  have path : ∀ (x : HoArrow ((NUpleSimplicialSpace.cells 1 B) _⦋1⦌)), x.IsIso →
      SSet.π₀.mk (mapPoint (cellsMap 1 F) x.src) =
        SSet.π₀.mk (mapPoint (cellsMap 1 F) x.tgt) := fun x hx => by
    have h := π₀_eq_of_isIso_arrow
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row Nat.one_lt_two hc (op ⦋1⦌)) _
      (hx.map ((cellsMap 1 F).app (op ⦋1⦌)))
    rw [HoArrow.src_map, HoArrow.tgt_map] at h
    exact h
  obtain ⟨⟨l, ω, hω, ⟨el, -, hls, hlt⟩, ⟨ef, hef, hfs, hft⟩⟩,
    ⟨r, ω', hω', ⟨ef', hef', hfs', hft'⟩, -⟩⟩ := hA g
  refine ⟨⟨_, UnitCounitCell.map _ hω', ?_, _, (edgeOf_map _ ω' 2 3).symm⟩,
    ⟨_, UnitCounitCell.map _ hω, ?_, _, (edgeOf_map _ ω 1 2).symm⟩⟩
  · have h := path ef' hef'
    rw [hfs', hft'] at h
    exact (congrArg SSet.π₀.mk (edgeOf_map _ ω' 1 2)).trans h.symm
  · have h := path ef hef
    rw [hfs, hft] at h
    exact (congrArg SSet.π₀.mk (edgeOf_map _ ω 2 3)).trans h.symm

/-- **Every edge is adjointable** in a diagram admitting adjoints and complete in its second
direction. -/
theorem isAdjointable_of_admitsAdjoints {Y : Local.Diagram 2} (hA : AdmitsAdjoints 1 Y)
    (hc : SatisfiesCSS Y 1) (f : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f :=
  isAdjointable_mapPoint hA hc (𝟙 Y) f

/-- **Every edge of the plane is adjointable** when the target admits adjoints for its
`(j + 1)`-morphisms. -/
theorem isAdjointable_plane {j : ℕ} {C : Local.Diagram (j + 2)} (hA : AdmitsAdjoints (j + 1) C)
    (hc : SatisfiesCSS (plane j C) 1)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (plane j C)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j C)) f :=
  isAdjointable_of_admitsAdjoints (admitsAdjoints_plane hA) hc f

end TangleGeneral.Values
