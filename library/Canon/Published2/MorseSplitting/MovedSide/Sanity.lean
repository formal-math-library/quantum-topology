import Canon.Lemmas.Bordism.MorseSurfaceBottom
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Canon.Published2.FlowIsotopy.Basic.Sanity
import Canon.Published2.MorseSplitting.LowerSide.Sanity
import Canon.Published2.MorseSplitting.MovedSide

/-!
# Tests for lower sides up to isotopy

Lower sides of Morse functions and all round unit balls of space are examples; the notion is kept by
flows. On a closed manifold such a set is the image of a lower side under an ambient isotopy, and
the empty set is none.
-/

namespace Published2.MorseSplitting.MovedSideSanity

open scoped Manifold ContDiff Topology
open Manifold Set Filter

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : M → ℝ} {U V : Set M}

/-- Example. A lower side of a Morse function is one up to isotopy. -/
theorem of_isLowerSide (h : IsLowerSide f U) : IsMovedLowerSide U :=
  ⟨f, U, h, .refl⟩

/-- Property. The notion is kept by flows. -/
theorem move (h : IsMovedLowerSide U) (hV : FlowIsotopy.IsFlowMovable (𝓡 3) ∅ U V) :
    IsMovedLowerSide V := by
  obtain ⟨f, W, hW, hU⟩ := h
  exact ⟨f, W, hW, FlowIsotopy.Sanity.trans hU hV⟩

/-- Example. Every closed ball of radius `1` in space is a lower side up to isotopy. -/
theorem isMovedLowerSide_closedBall (c : EuclideanSpace ℝ (Fin 3)) :
    IsMovedLowerSide (Metric.closedBall c 1) := by
  have h := move (of_isLowerSide Sanity.isLowerSide_ball) (FlowIsotopy.Sanity.translate _ c)
  have e : (fun x => x + c) '' Metric.closedBall 0 1 = Metric.closedBall c 1 := by
    ext x
    simp [dist_eq_norm, sub_eq_add_neg]
  rwa [e] at h

/-- Property. On a closed manifold the set is the image of a lower side under an ambient
isotopy. -/
theorem exists_ambientIsotopic [CompactSpace M] (h : IsMovedLowerSide V) :
    ∃ (f : M → ℝ) (U : Set M), IsLowerSide f U ∧ Skein.AmbientIsotopic (𝓡 3) U V := by
  obtain ⟨f, U, hU, hV⟩ := h
  exact ⟨f, U, hU, FlowIsotopy.Sanity.ambientIsotopic hV⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A smooth function has index zero at a local minimum. -/
theorem morseIndexB_eq_zero_of_isLocalMin (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : IsLocalMin f p) : morseIndexB (𝓡 3) f p = 0 := by
  refine morseIndex_eq_zero_of_nonneg fun u => ?_
  simp only [chartHessianB, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p) := by
    have h := (contMDiffAt_iff.1 (hf p)).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    exact h.of_le (by norm_cast)
  have hmin : IsLocalMin (f ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p) := by
    have hc := continuousAt_extChartAt_symm (I := 𝓡 3) p
    rw [ContinuousAt, extChartAt_to_inv] at hc
    filter_upwards [hc.eventually hp] with z hz
    simpa using hz
  exact IsLocalMin.fderiv_fderiv_nonneg hg hmin u

/-- Non-example. The empty set is no lower side of a closed manifold up to isotopy: a lower side
contains the minima of its function. -/
theorem not_isMovedLowerSide_empty [CompactSpace M] [Nonempty M] :
    ¬IsMovedLowerSide (∅ : Set M) := by
  rintro ⟨f, U, hU, hV⟩
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
    obtain ⟨X, h, hh, -⟩ := hU
    exact hh.isPseudoGradient.isMorseFunction.contMDiff
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hmin : IsLocalMin f p := Eventually.of_forall fun x => hp (mem_univ x)
  have hcrit : IsCriticalPoint (𝓡 3) f p := isCriticalPoint_of_isLocalMin
    BoundarylessManifold.isInteriorPoint (hf.mdifferentiableAt (by simp)) hmin
  have hpU : p ∈ U := (Sanity.mem_iff hU hcrit).2
    ((morseIndexB_eq_zero_of_isLocalMin hf hmin).le.trans zero_le_one)
  have key : ∀ W, FlowIsotopy.IsFlowMovable (𝓡 3) ∅ U W → W.Nonempty := fun W hW => by
    induction hW with
    | refl => exact ⟨p, hpU⟩
    | flow _ _ _ _ _ _ _ ih => exact ih.image _
  exact not_nonempty_empty (key ∅ hV)

/-- Non-example. The empty set is no lower side of the 3-sphere up to isotopy. -/
theorem not_isMovedLowerSide_empty_sphere :
    ¬IsMovedLowerSide (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  not_isMovedLowerSide_empty

end Published2.MorseSplitting.MovedSideSanity
