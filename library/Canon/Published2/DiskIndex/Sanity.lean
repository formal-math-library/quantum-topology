/-
Tests for `Canon.Published2.DiskIndex`.
-/
import Canon.Lemmas.Links2.DiskIndex.Examples
import Canon.Lemmas.Links2.DiskIndex.FrameIndependence
import Canon.Published2.DiskIndex

/-!
# Tests for the index of a holomorphic disk

* A disk has at most one index, and every frame along the disk gives it.
* The constant disk at the crossing of the two axes of the plane has index zero, and the bigon
  between the real axis and the unit circle has index one.
* A constant disk on a line that is met by itself is holomorphic and has no index.
-/

namespace Published2.DiskIndexSanity

open scoped ContDiff ENNReal Manifold

open FloerAnalysis HeegaardFloer MeasureTheory Set FloerAnalysis.Orientation
  HeegaardFloer.PlaneModel Published2.DiskIndex

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {n m : ℤ}

/-- Property. The frame does not matter: at a disk of index `n` the linearised equation is Fredholm
of index `n` in every frame. -/
theorem isFredholm_of_hasIndex (h : HasIndex p J φ u n) {r : StripRep d X} (hr : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hl : r.IsLinearization J)
    {D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors d))
      (fun _ => Submodule.span ℝ (realVectors d)) p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}
    (hD : CauchyRiemannType.IsRealCauchyRiemann
      (fun q => (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q))) r.potential D) :
    D.IsFredholm ∧ D.toLinearMap.index = n := by
  obtain ⟨hu, r', D', hr', hm', hl', hD', hF, rfl⟩ := h
  exact isFredholm_index_eq hr hr' (fun q hq => (hm' q hq).trans (hm q hq).symm) hu.1 hl hl' hD hD'
    hF

/-- Property. A disk has at most one index. -/
theorem hasIndex_unique (h : HasIndex p J φ u n) (h' : HasIndex p J φ u m) : n = m := by
  obtain ⟨-, r, D, hr, hm, hl, hD, -, rfl⟩ := h
  exact (isFredholm_of_hasIndex h' hr hm hl hD).2

end General

/-- Example. The constant disk at the crossing of the two axes of the plane has index zero. -/
theorem hasIndex_crossing (hp : 2 < p) (hp' : p ≠ ⊤) :
    HasIndex p standardStructure crossingClass (ContinuousMap.const _ 0) 0 := by
  obtain ⟨D, hD, hF, hi⟩ := exists_operator_crossing hp hp'
  exact ⟨⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_crossing, rfl,
      isHolomorphicDisk_constDisk _ _⟩, crossingRep, D, isSmoothlyOver_crossingRep.1,
    fun q _ => by unfold diskExtension; split <;> simp [crossingRep], isLinearization_crossingRep,
    hD, hF, hi⟩

/-- Example. The bigon between the real axis and the unit circle has index one. -/
theorem hasIndex_bigon (hp : 2 < p) (hp' : p ≠ ⊤) :
    HasIndex p standardStructure bigonClass (planeDisk bigonDisk) 1 := by
  obtain ⟨D, hD, hF, hi⟩ := exists_operator_bigon hp hp'
  exact ⟨planeDisk_bigonDisk_mem, bigonRep, D, isSmoothlyOver_bigonRep.1,
    fun _ hq => (bigonMap_stripPoint hq).symm, isLinearization_bigonRep, hD, hF, hi⟩

/-- Non-example. A constant disk on a line that is met by itself is holomorphic and has no index. -/
theorem not_hasIndex_line (hp : 2 < p) (hp' : p ≠ ⊤) :
    ContinuousMap.const _ 0 ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus
      realAxisTorus 0 0 StripObstruction.lineClass ∧
    ∀ n, ¬ HasIndex p standardStructure StripObstruction.lineClass (ContinuousMap.const _ 0) n := by
  refine ⟨StripObstruction.const_mem_moduliSpace, fun n h => ?_⟩
  obtain ⟨r, D, hr, hm, hl, hD, hF⟩ := exists_operator_line hp hp'
  exact hF (isFredholm_of_hasIndex h hr (fun q _ => by
    rw [hm q]; unfold diskExtension; split <;> rfl) hl hD).1

end Published2.DiskIndexSanity
