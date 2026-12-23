import Canon.Skein.FramedPoint
import Canon.Skein.Relative.Sanity
import Canon.Lemmas.Skein.SlabBand

/-!
# Tests for `Skein.IsFramedPoint`

* A framed point lies in the boundary of its region, it is compact and homeomorphic to a closed
  interval, and it is not a single point.
* Each member of a family of framed points in the sense of `Skein.IsFramedPoints` is a framed
  point, and the members are pairwise disjoint; a relative framed link meets the boundary of
  its region in finitely many pairwise disjoint framed points.
* A manifold without boundary, regarded as a region of itself, has no framed points.
* For the region `N = W` a framed point is an interval in the boundary of the manifold `W`
  (`univ_iff`, `subset_boundary`), as in the source. Example: an interval in the boundary plane
  of the thickened closed half-plane, a 3-manifold with boundary; non-example: an interval in
  its interior.
* Example: a segment in a face of the slab `|x| ≤ 4` of `ℝ³` is a framed point on the boundary
  of the slab. Non-examples: a segment in the interior of the slab, and the whole boundary of
  the slab.
-/

namespace Skein.IsFramedPoint

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {A : Set W}

/-- A framed point lies in the boundary of its region. -/
theorem subset_regionBoundary (h : IsFramedPoint I N A) : A ⊆ regionBoundary I N := by
  obtain ⟨ξ, hξ, rfl⟩ := h
  rintro _ ⟨t, ht, rfl⟩
  exact hξ.2.2.2 0 t ht

/-- A framed point is a closed arc: it is homeomorphic to a closed interval. -/
theorem nonempty_homeomorph (h : IsFramedPoint I N A) : Nonempty (Icc (-1 : ℝ) 1 ≃ₜ A) := by
  obtain ⟨ξ, hξ, rfl⟩ := h
  have hc : Continuous fun t : Icc (-1 : ℝ) 1 => ξ t :=
    continuousOn_iff_continuous_domRestrict.1 (hξ.1 0).continuousOn
  have hinj : Function.Injective fun t : Icc (-1 : ℝ) 1 => ξ t := fun t t' e =>
    Subtype.ext (hξ.2.2.1 0 0 t t.2 t' t'.2 e).2
  have hr : range (fun t : Icc (-1 : ℝ) 1 => ξ t) = ξ '' Icc (-1) 1 := by
    ext x
    simp
  exact ⟨(hc.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- A framed point is compact. -/
theorem isCompact (h : IsFramedPoint I N A) : IsCompact A := by
  obtain ⟨ξ, hξ, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn (hξ.1 0).continuousOn

/-- A framed point is an interval and not a bare point: it contains two distinct points. -/
theorem nontrivial (h : IsFramedPoint I N A) : A.Nontrivial := by
  obtain ⟨ξ, hξ, rfl⟩ := h
  refine ⟨ξ 0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, ξ 1, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩,
    fun e => ?_⟩
  have := (hξ.2.2.1 0 0 0 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩ e).2
  norm_num at this

/-- A single point of the boundary is not a framed point. -/
theorem not_singleton (x : W) : ¬ IsFramedPoint I N {x} := fun h =>
  not_nontrivial_singleton h.nontrivial

/-- Each member of a family of framed points is a framed point. -/
theorem of_isFramedPoints {k : ℕ} {ξ : Fin k → ℝ → W} (h : IsFramedPoints I N ξ) (i : Fin k) :
    IsFramedPoint I N (ξ i '' Icc (-1) 1) :=
  ⟨ξ i, ⟨fun _ => h.1 i, fun _ => h.2.1 i,
    fun _ _ t ht t' ht' e => ⟨Subsingleton.elim _ _, (h.2.2.1 i i t ht t' ht' e).2⟩,
    fun _ => h.2.2.2 i⟩, rfl⟩

/-- The members of a family of framed points are pairwise disjoint. -/
theorem pairwise_disjoint {k : ℕ} {ξ : Fin k → ℝ → W} (h : IsFramedPoints I N ξ) :
    Pairwise (Function.onFun Disjoint fun i => ξ i '' Icc (-1 : ℝ) 1) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  exact hij (h.2.2.1 j i t' ht' t ht e).1.symm

/-- A relative framed link meets the boundary of its region in finitely many pairwise disjoint
framed points. -/
theorem exists_inter_regionBoundary_eq {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}
    (hξ : IsFramedPoints I N ξ) (h : IsRelLink I N ξ L) :
    ∃ P : Fin k → Set W, (∀ i, IsFramedPoint I N (P i)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ L ∩ regionBoundary I N = ⋃ i, P i :=
  ⟨fun i => ξ i '' Icc (-1) 1, of_isFramedPoints hξ, pairwise_disjoint hξ,
    h.inter_regionBoundary hξ⟩

/-- A manifold without boundary, regarded as a region of itself, has no framed points. -/
theorem not_of_boundaryless [BoundarylessManifold I W] : ¬ IsFramedPoint I (univ : Set W) A :=
  fun h => by
    obtain ⟨ξ, hξ, -⟩ := h
    exact absurd (IsFramedPoints.eq_zero_of_boundaryless hξ) one_ne_zero

/-- For the region `N = W`, the case of the source, a framed point lies in the boundary of the
manifold `W`. -/
theorem subset_boundary (h : IsFramedPoint I (univ : Set W) A) : A ⊆ I.boundary W := by
  have h' := h.subset_regionBoundary
  rwa [regionBoundary_univ] at h'

/-- The notion of the source: for the region `N = W`, a framed point of the manifold `W` with
boundary is an interval lying in the boundary of `W`, the image of `[-1, 1]` under a smooth arc
with nowhere vanishing velocity that is injective and runs in the boundary of `W`. -/
theorem univ_iff :
    IsFramedPoint I (univ : Set W) A ↔ ∃ ξ : ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ ξ (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I ξ (Icc (-1) 1) t ≠ 0) ∧
      InjOn ξ (Icc (-1) 1) ∧ MapsTo ξ (Icc (-1) 1) (I.boundary W) ∧ ξ '' Icc (-1) 1 = A := by
  constructor
  · rintro ⟨ξ, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨ξ, h1 0, h2 0, fun t ht t' ht' e => (h3 0 0 t ht t' ht' e).2, fun t ht => ?_, rfl⟩
    have h := h4 0 t ht
    rwa [regionBoundary_univ] at h
  · rintro ⟨ξ, h1, h2, h3, h4, rfl⟩
    refine ⟨ξ, ⟨fun _ => h1, fun _ => h2,
      fun _ _ t ht t' ht' e => ⟨Subsingleton.elim _ _, h3 ht ht' e⟩, fun _ t ht => ?_⟩, rfl⟩
    rw [regionBoundary_univ]
    exact h4 ht

end General

section HalfSpace

open HalfPlaneBand

attribute [local instance] t2Space_euclideanHalfSpace

/-- Example in the setting of the source: the thickened closed half-plane `{x ≥ 0} × ℝ` is a
3-manifold with boundary, regarded as a region of itself. The interval of its boundary plane
`x = 0` on the line at height `0`, from `y = 5 / 8` to `y = 9 / 8`, is a framed point. -/
theorem isFramedPoint_halfSpace :
    IsFramedPoint ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      ((fun t : ℝ => (pt 0 (7 / 8 + 1 / 4 * t), (0 : ℝ))) '' Icc (-1) 1) :=
  of_isFramedPoints (isFramedPoints_halfSpacePoints (e := 1) (by norm_num)) 1

/-- Non-example in the setting of the source: an interval in the interior of the thickened
closed half-plane, on the line `x = 1` at height `0`, is not a framed point. -/
theorem not_isFramedPoint_halfSpace_interior :
    ¬ IsFramedPoint ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      ((fun t : ℝ => (pt 1 t, (0 : ℝ))) '' Icc (-1) 1) := by
  intro h
  have h0 : (pt 1 0, (0 : ℝ)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) :=
    h.subset_boundary ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h1 := (band_mem_boundary_iff (x := fun _ : ℝ => (1 : ℝ)) (y := fun t : ℝ => t)
    (z := fun _ : ℝ => (0 : ℝ)) (q := 0)).1 h0
  norm_num at h1

end HalfSpace

section Slab

open SlabBand

/-- Example: the segment from `(-4, -1/4, 0)` to `(-4, 1/4, 0)` in the face `x = -4` of the slab
`|x| ≤ 4` of `ℝ³` is a framed point on the boundary of the slab. -/
theorem isFramedPoint_segment :
    IsFramedPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      ((fun t : ℝ => (!₂[-4, -t / 4, 0] : EuclideanSpace ℝ (Fin 3))) '' Icc (-1) 1) :=
  of_isFramedPoints isFramedPoints_slab 0

/-- Non-example: a segment in the interior of the slab is not a framed point on its
boundary. -/
theorem not_isFramedPoint_interior :
    ¬ IsFramedPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      ((fun t : ℝ => (!₂[0, t, 0] : EuclideanSpace ℝ (Fin 3))) '' Icc (-1) 1) := by
  intro h
  rcases h.subset_regionBoundary ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ with hf | hb
  · rw [frontier_slab] at hf
    simp at hf
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.2.elim

/-- Non-example: the whole boundary of the slab, the two planes `x = -4` and `x = 4`, is not a
framed point: it is not compact. -/
theorem not_isFramedPoint_frontier :
    ¬ IsFramedPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      {p : EuclideanSpace ℝ (Fin 3) | |p 0| = 4} := by
  intro h
  obtain ⟨C, hC⟩ := (h.isCompact.image (EuclideanSpace.proj (1 : Fin 3)).continuous).bddAbove
  have h1 := hC ⟨(!₂[4, C + 1, 0] : EuclideanSpace ℝ (Fin 3)), by simp, rfl⟩
  simp at h1
  exact absurd h1 (by norm_num)

end Slab

end Skein.IsFramedPoint
