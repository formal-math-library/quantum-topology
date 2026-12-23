import Canon.Published3.Topology.TransverseCover

/-!
# Flat charts of a subset

A subset `S` of a space `M` is locally flat near a point when some chart of `M` carries `S` onto a
coordinate plane. Such a chart is a piece of data here, so that it can be transported: an open
embedding `f : M → N` carries the flat charts of `S` to flat charts of `f '' S`.

## Main definitions

* `Published3.FlatChart n k S`: a chart of `M` with values in `ℝⁿ` that carries `S` onto the plane
  of the first `k` coordinates.
* `Published3.FlatChart.map`: the transport of a flat chart along an open embedding.
-/

open Set Topology

namespace Published3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A **flat chart** of the subset `S` of the space `M`, as a `k`-dimensional submanifold of a
manifold of dimension `n`: a homeomorphism `Φ` from an open subset `U` of `M` onto an open subset
`V` of `ℝⁿ` such that `Φ (U ∩ S) = V ∩ (ℝᵏ × 0)`.

See more: fnop-foundations-four-manifolds p.10
Convention: the chart carries `S` onto the whole slice of its image by the plane, the source's printed inclusion being read as this equality; the plane is that of the first `k` coordinates. -/
structure FlatChart (n k : ℕ) (S : Set M) extends
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) where
  /-- The chart carries the part of `S` in its domain onto the part of the plane in its image. -/
  isFlatChart : IsFlatChart n k S toOpenPartialHomeomorph

/-- The transport of a flat chart along an open embedding `f : M → N`: if `Φ` is a flat chart of `S`
with domain `U`, then `Φ ∘ f⁻¹` is a flat chart of `f '' S` with domain `f '' U`.

See more: standard textbooks -/
noncomputable def FlatChart.map {n k : ℕ} {S : Set M} (Φ : FlatChart n k S) {f : M → N}
    (hf : IsOpenEmbedding f) : FlatChart n k (f '' S) where
  toOpenPartialHomeomorph := Φ.toOpenPartialHomeomorph.lift_openEmbedding hf
  isFlatChart := by
    refine Eq.trans ?_ Φ.isFlatChart
    change (Φ.toOpenPartialHomeomorph.lift_openEmbedding hf) '' (f '' Φ.source ∩ f '' S) =
      Φ.toOpenPartialHomeomorph '' (Φ.source ∩ S)
    rw [← image_inter hf.injective, ← image_comp]
    exact image_congr fun x _ => Φ.toOpenPartialHomeomorph.lift_openEmbedding_apply hf

end Published3
