/-
The set of an H-triangulation is a tame link.
-/
import Canon.Lemmas.SpineCalculus.TameLinkImage
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Straighten
import Canon.SpineCalculus.HMoves.Proofs.Derived.Link
import Canon.RelativeModular.Spherical.StateSum.Proofs.StraightTame
import Canon.RelativeModular.Spherical.StateSum.Proofs.Topology
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# The set of an H-triangulation is a tame link

In a closed oriented 3-manifold the union of the marked edges of an H-triangulation is a link
with tubes.

The second derived complex of the H-triangulation carries the link as a union of edges, two
at each vertex; it is straightened in a smooth structure, where a straight link of an oriented
manifold has tubes, and the tubes are carried back by the straightening.

## Main results

* `SpineCalculus.HTriangulation.isTameLink`
-/

open Set TuraevViro
open scoped Manifold ContDiff

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M]

/-- **The set of an H-triangulation of a closed oriented 3-manifold is a tame link.** -/
theorem HTriangulation.isTameLink [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (μ : TopManifold.ROrientation ℤ 3 M) {L : Set M}
    (H : HTriangulation M L) : QuantumHyperbolic.IsTameLink L := by
  obtain ⟨V, _, K, f, P, hfin, hbij, hcont, hP, htwo, hL, -⟩ := exists_triangulatedPair H
  have hLc : IsCompact L := hL ▸ (P.finite_toSet.isCompact_biUnion fun e _ =>
    e.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn (hcont.mono
      (iUnion₂_subset fun e he => K.convexHull_subset_space (hP e he).1))
  have hfilter : ∀ e ∈ (P : Set (Finset (V → ℝ))), ∀ v ∈ e,
      {e' ∈ (P : Set (Finset (V → ℝ))) | v ∈ e'}.ncard = 2 := fun e he v hv => by
    rw [← htwo v (K.down_closed (hP e he).1 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))
      (hL.subset (mem_image_of_mem f (mem_biUnion he (subset_convexHull ℝ _ hv)))),
      ← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  obtain ⟨cs, h, hcs, -, hs, -⟩ := exists_straight_isC1Triangulation hfin hbij hcont
    (fun e he => (hP e he).1) (fun e he => (hP e he).2) hfilter
  simp only [Finset.mem_coe, hL] at hs
  have hm : @QuantumHyperbolic.IsTameLink M _ (h '' L) := by
    let := cs
    obtain ⟨o⟩ := nonempty_manifoldOrientation μ
    exact hs.isTameLink o (hLc.image h.continuous)
  simpa [image_image] using isTameLink_image_homeomorph hm h.symm

end SpineCalculus
