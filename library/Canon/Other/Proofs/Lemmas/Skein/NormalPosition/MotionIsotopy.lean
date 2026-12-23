import Canon.Other.Proofs.Lemmas.Skein.Stated.BoundaryOrderPath
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.MulticurveMotion
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Compression
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PositivePosition

/-!
# Positively ordered diagrams that a motion carries onto each other

A motion of a surface with a marked point on every boundary circle keeps the order of the ends
along each edge. So two positively ordered embedded diagrams are isotopic as soon as a motion
carries the shadow of one onto that of the other.

## Main results

* `Canon.Skein.Tangle.IsPositivelyOrdered.map_family`
* `Canon.Skein.Tangle.isIsotopic_of_motion`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {S : MarkedSurface} {α α' : Tangle S.punctured}
  {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}

/-- A motion keeps positive order when different ends lie at different points. -/
theorem IsPositivelyOrdered.map_family (hα : α.IsPositivelyOrdered)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (hinj : Injective fun p : α.End => (α.endPoint p).proj.1)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) : (α.map (Φ 1)).IsPositivelyOrdered := by
  intro p q hpq
  show (α.endPoint p).height < (α.endPoint q).height
  have hpq' : S.BoundaryPrecedes (Φ 1 (α.endPoint p).proj.1).1 (Φ 1 (α.endPoint q).proj.1).1 := hpq
  set x : S.punctured := (α.endPoint p).proj.1 with hx
  set y : S.punctured := (α.endPoint q).proj.1 with hy
  have hm : ∀ z : S.punctured, (𝓡∂ 2).IsBoundaryPoint z → HasMarkedCircle z := fun z hz =>
    hb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz)
  have hc : ∀ z, Continuous fun s => Φ s z := fun z =>
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  have hbd : ∀ (r : α.End) s, (𝓡∂ 2).IsBoundaryPoint (Φ s (α.endPoint r).proj.1) := fun r s =>
    (α.map (Φ s)).isTangleBand.end_boundary r.1 r.2
  have hedge : ∀ (r : α.End) s t,
      SameBoundaryEdge (Φ s (α.endPoint r).proj.1) (Φ t (α.endPoint r).proj.1) := fun r s t =>
    (isPreconnected_range (hc _)).subset_connectedComponentIn ⟨s, rfl⟩
      (range_subset_iff.2 fun v => hbd r v) ⟨t, rfl⟩
  have htrans : ∀ {u v w : S.punctured}, SameBoundaryEdge u v → SameBoundaryEdge v w →
      SameBoundaryEdge u w := fun huv hvw => by
    unfold SameBoundaryEdge at *
    rw [connectedComponentIn_eq huv]
    exact hvw
  have hne : x ≠ y := fun e => MarkedSurface.not_boundaryPrecedes_self (hm _ (hbd p 1))
    (by rw [← e] at hpq'; exact hpq')
  have hxy : SameBoundaryEdge x y := by
    have h1 := hedge p 0 1
    have h2 := hedge q 1 0
    rw [h0] at h1 h2
    exact htrans h1 (htrans (sameBoundaryEdge_of_boundaryPrecedes hpq') h2)
  refine hα p q ((boundaryPrecedes_or hxy hne).resolve_right fun h => ?_)
  refine MarkedSurface.not_boundaryPrecedes_symm (hm _ (hbd p 1)) hpq'
    (boundaryPrecedes_of_paths (hc y).continuousOn (hc x).continuousOn (hm _ (hbd q 0))
      (fun s _ => ⟨hedge q 0 s, htrans (htrans ?_ hxy.symm) ?_⟩)
      (fun s _ e => hne ((Φ s).injective e.symm)) ?_)
  · simpa [h0] using hedge q 0 0
  · simpa [h0] using hedge p 0 s
  · simpa [h0] using h

/-- Two positively ordered embedded diagrams are isotopic when a motion carries the shadow of one
onto that of the other. -/
theorem isIsotopic_of_motion
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (hd : α.IsEmbeddedDiagram) (hd' : α'.IsEmbeddedDiagram) (hp : α.IsPositivelyOrdered)
    (hp' : α'.IsPositivelyOrdered)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) (h1 : ∀ x, Φ 1 x ∈ Prod.fst '' α'.image ↔ x ∈ Prod.fst '' α.image) :
    α.IsIsotopic α' := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology S.punctured :=
    (Topology.IsInducing.subtypeVal).secondCountableTopology
  have : LocallyCompactSpace S.punctured :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) _
  let A : StatedTangle S.punctured := ⟨α, fun _ => 1⟩
  have hinj : Injective fun p : α.End => (α.endPoint p).proj.1 := fun p q e =>
    α.endPoint_injective (hd.proj_eq (p := α.endParam p) (q := α.endParam q) e)
  have hq := hp.map_family hb hinj hΦ h0
  refine StatedTangle.IsIsotopic.toTangle (α := A) (β := ⟨α', fun _ => 1⟩)
    (.trans _ (A.map (Φ 1)) _ (StatedTangle.isIsotopic_map_family hΦ h0 A) ?_)
  refine StatedTangle.isIsotopic_of_shadow_eq (hd.map (Φ 1)) hd' ?_ (fun _ _ _ => rfl)
    fun p p' q q' e e' hs hlt => ?_
  · rw [Tangle.image, StatedTangle.support_map]
    ext z
    simp only [image_image, proj_framedMap, mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (h1 _).2 ⟨k.proj, ⟨k, hk, rfl⟩, rfl⟩
    · intro hz
      obtain ⟨w, rfl⟩ := (Φ 1).surjective z
      obtain ⟨-, ⟨k, hk, rfl⟩, rfl⟩ := (h1 w).1 (by simpa [Tangle.image, image_image] using hz)
      exact ⟨k, hk, rfl⟩
  have hne : ((A.map (Φ 1)).endPoint p).proj.1 ≠ ((A.map (Φ 1)).endPoint p').proj.1 := fun h =>
    lt_irrefl _ ((hinj ((Φ 1).injective h)) ▸ hlt)
  refine (boundaryPrecedes_or hs hne).elim (fun h => hp' q q' ?_)
    fun h => absurd hlt (hq p' p h).le.not_gt
  rwa [← e, ← e']

end Canon.Skein.Tangle

end
