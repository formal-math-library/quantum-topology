import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerFillers
import Canon.TangleGeneral.Values.Proofs.BaseStep.Attach
import Canon.TangleGeneral.Values.Proofs.Plane

/-!
# The long edge of the corner is forced

The long edge of the corner is forced by the sides, so a plane sees the boundary of the corner as
its sides.

## Main results

* `TangleGeneral.Values.isLocal_cornerSides_le`: the long edge is forced.
* `TangleGeneral.Values.IsPlane.isWeakEquivalence_precomp_cornerSides_le`
-/

open CobordismLow.Local (cornerLeft_le cornerSides_le cornerBoundary)
open CobordismLow.DimensionTwo.DualPart (topVertices topVertices_mem_cornerBoundary le_topVertices)
open Canon (mapSpace)

namespace TangleGeneral.Values

/-- **The long edge is forced**: the sides are local in the boundary of the corner. -/
theorem isLocal_cornerSides_le : Local.IsLocal (shapeMap cornerSides_le) :=
  isLocal_shapeMap_of_box cornerSides_le topVertices (i := 0) (le_refl 2)
    topVertices_mem_cornerBoundary
    (fun _ hG ↦ Classical.byCases Or.inl fun h ↦
      Or.inr (le_topVertices hG fun h' ↦ h (cornerLeft_le h')))
    fun G ↦ ⟨fun hG e ↦ hG.2 ⟨Finset.mem_map.2 ⟨(0 : Fin 1), e.2 ▸ Finset.mem_univ _, rfl⟩,
        Finset.insert_subset (Finset.mem_map.2 ⟨_, (e.1 0).1, rfl⟩)
          (Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨_, (e.1 0).2, rfl⟩)),
        Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨_, (e.1 1).1, rfl⟩)⟩,
      fun hG ↦ ⟨cornerBoundary.lower (CobordismLow.Local.embFace_mono _ _
          (CobordismLow.Local.le_topFace G)) topVertices_mem_cornerBoundary,
        fun ⟨hl, hs, ht⟩ ↦ hG ⟨fun i ↦ by
          match i with
          | 0 =>
            obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 (hs (Finset.mem_insert_self _ _))
            obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1
              (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            obtain ⟨rfl, rfl⟩ := (by decide : ∀ x y : Fin 3,
              (![1, 2, 3] : Fin 3 → Fin 4) x = 1 → (![1, 2, 3] : Fin 3 → Fin 4) y = 3 →
                x = 0 ∧ y = 2) x y hx' hy'
            exact ⟨hx, hy⟩
          | 1 =>
            obtain ⟨x, hx, -⟩ := Finset.mem_map.1 (ht (Finset.mem_singleton_self _))
            exact ⟨Subsingleton.elim (α := Fin 1) x 0 ▸ hx,
              Subsingleton.elim (α := Fin 1) x (Fin.last _) ▸ hx⟩,
          Finset.eq_univ_of_forall fun y ↦ by
            obtain ⟨x, hx, -⟩ := Finset.mem_map.1 hl
            exact Subsingleton.elim (α := Fin 1) x y ▸ hx⟩⟩⟩

/-- A plane is a target of local maps. -/
theorem IsPlane.isTarget {Y : Local.Diagram 2} (hY : IsPlane Y) : Local.IsTarget Y :=
  ⟨hY.fibrant, hY.fibrant.kanComplex_obj,
    fun i k ↦ HigherCat.Bridge.canon_isSegalSpace (hY.segal.1 i k)⟩

/-- A plane sees the boundary of the corner as its sides. -/
theorem IsPlane.isWeakEquivalence_precomp_cornerSides_le {Y : Local.Diagram 2} (hY : IsPlane Y) :
    Canon.IsWeakEquivalence (mapSpace.precomp (shapeMap cornerSides_le) Y) :=
  isLocal_cornerSides_le Y hY.isTarget

end TangleGeneral.Values
