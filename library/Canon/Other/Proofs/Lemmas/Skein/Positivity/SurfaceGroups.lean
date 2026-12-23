import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove

/-!
# The groups of the free points of a marked surface

The unmarked interior points of a marked surface form an oriented surface without boundary, so at
each of them the fundamental group is torsion-free and two elements that do not commute generate
a free group on them.

## Main results

* `Canon.MarkedSurface.noncommutingPairsFree_freePoints`
* `Canon.MarkedSurface.isMulTorsionFree_freePoints`
-/

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable (S : MarkedSurface)

private theorem isMulTorsionFree_and_noncommutingPairsFree (x₀ : S.freePoints) :
    IsMulTorsionFree (FundamentalGroup S.freePoints x₀) ∧
      NoncommutingPairsFree (FundamentalGroup S.freePoints x₀) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier
  have := isOpen_freePoints (S := S) |>.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  -- the component of the point
  let U : Opens S.carrier := ⟨Subtype.val '' connectedComponent x₀,
    isOpen_freePoints.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_connectedComponent⟩
  have hUc : IsConnected (U : Set S.carrier) :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hUc
  have hint : ∀ y : U, (𝓡∂ 2).IsInteriorPoint y := fun y =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (by
      obtain ⟨z, -, hz⟩ := y.2
      rw [← hz]
      exact z.2.1)
  obtain ⟨h1, h2⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡∂ 2) (X := U)
    finrank_euclideanSpace_fin hint (S.orientation.restrict U) ⟨x₀, x₀, mem_connectedComponent, rfl⟩
  let e : connectedComponent x₀ ≃ₜ U :=
    ((Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]; rfl))
  obtain ⟨c⟩ := e.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv
    ⟨x₀, mem_connectedComponent⟩
  let d := MulEquiv.ofBijective _
    (bijective_map_val_of_connectedComponent_subset (x := x₀) mem_connectedComponent subset_rfl)
  have hdet : ∀ w : FundamentalGroup S.freePoints x₀, w ≠ 1 →
      ∃ f : FundamentalGroup S.freePoints x₀ →*
        FundamentalGroup U ⟨x₀, x₀, mem_connectedComponent, rfl⟩, f w ≠ 1 := fun w hw =>
    ⟨(d.symm.trans c).toMonoidHom, fun h => hw ((d.symm.trans c).injective
      (h.trans (map_one _).symm))⟩
  exact ⟨isMulTorsionFree_of_residuallyFree hdet,
    noncommutingPairsFree_of_residuallyFree h2 hdet⟩

/-- Two elements that do not commute in the fundamental group of the free points of a marked
surface generate a free group on them. -/
theorem noncommutingPairsFree_freePoints (x₀ : S.freePoints) :
    NoncommutingPairsFree (FundamentalGroup S.freePoints x₀) :=
  (isMulTorsionFree_and_noncommutingPairsFree S x₀).2

/-- The fundamental group of the free points of a marked surface is torsion-free. -/
theorem isMulTorsionFree_freePoints (x₀ : S.freePoints) :
    IsMulTorsionFree (FundamentalGroup S.freePoints x₀) :=
  (isMulTorsionFree_and_noncommutingPairsFree S x₀).1

end Canon.MarkedSurface
