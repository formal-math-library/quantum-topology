/-
Line fields on the regions of shadows in normed spaces of any dimension.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Existence
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Reduction

/-!
# Existence of line fields in any dimension

An oriented 4-manifold lies in the span of its vertices, where the regions of a flat simple
polyhedron carry line fields, and these are carried back.

## Main results

* `Geometry.SimplicialComplex.exists_regionLineField`: regions have line fields.
-/

noncomputable section

open Set HandleCalculus

namespace Geometry.SimplicialComplex

universe u

/-- Regions of flat simple polyhedra in oriented 4-manifolds carry line fields, whatever the
ambient normed space. -/
theorem exists_regionLineField {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {x : E} (hx : x ∈ discPoints X) :
    Nonempty (RegionLineField ω X (regionAt X x)) := by
  obtain ⟨V, _, _, π, W₀, ω₀, hfaces, hJ, -, hW₀, hω⟩ := exists_finiteDimensional_model W ω hW
  obtain ⟨hfin, hback, hJ'⟩ := transport_symm hW.1 hfaces hJ
  obtain ⟨hXc, hXW⟩ := isCompact_and_subset hX
  have hsub : π '' X ⊆ W₀.space := space_image hfaces ▸ image_mono hXW
  have hd := discPoints_image hW.1 hfaces hJ hXc hXW
  have hregW : regionAt X x ⊆ X := (connectedComponentIn_subset _ _).trans fun y hy ↦ hy.1
  obtain ⟨L₀⟩ := LineField.nonempty_regionLineField ω₀ hW₀
    (isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX) (hd.symm ▸ mem_image_of_mem π hx)
  obtain ⟨L, -⟩ := exists_lineField_image hfin hback hJ'
    (fun u hu ↦ toFun_image_symm hW.1 hfaces hJ hω hu) (hXc.image π.continuous) hsub
    ((connectedComponentIn_subset _ _).trans fun y hy ↦ hy.1) (image_image_inverse hJ hXW)
    (show V.subtypeL '' regionAt (π '' X) (π x) = regionAt X x by
      rw [regionAt_image hW.1 hfaces hJ hXc hXW hx.1]
      exact image_image_inverse hJ (hregW.trans hXW)) L₀
  exact ⟨L⟩

end Geometry.SimplicialComplex
