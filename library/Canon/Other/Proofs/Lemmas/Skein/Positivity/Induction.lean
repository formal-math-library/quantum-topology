import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Endgame
import Canon.Other.Proofs.Lemmas.Skein.Positivity.GoodResolution
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Invariance
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Taut
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Diagrams without null segments are sums of bracelets

Among the diagrams to which a diagram without null segments deforms one with the fewest crossings
is taut and has the same class. Either its crossings are cyclic, or it has a crossing both
resolutions of which have no null segment and one crossing less.

## Main results

* `Canon.MarkedSurface.CurveDiagram.Deforms.not_isNullSegment`;
* `Canon.MarkedSurface.CurveDiagram.mk_mem_closure_of_hasNoNullSegment`.
-/

noncomputable section

open Set Function

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D T : CurveDiagram S}

/-- Deformations keep loops from being null-homotopic. -/
lemma Deforms.not_isNullSegment (h : D.Deforms T)
    (hD : ∀ i, D.isArc i = false → ¬IsNullSegment S.freePoints (D.curve i) 0 1) :
    ∀ i, T.isArc i = false → ¬IsNullSegment S.freePoints (T.curve i) 0 1 := by
  obtain ⟨e, he, H, hc, hU, hper, -, h0, h1⟩ := h
  intro j hj hnull
  obtain ⟨i, rfl⟩ := e.surjective j
  have hi : D.isArc i = false := (he i).symm.trans hj
  have hdom : paramDomain (D.isArc i) = univ := by rw [hi]; rfl
  have hin : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hi]; trivial
  have e0 : EqOn (D.curve i) (H i 0) (uIcc 0 1) := fun t _ => (h0 i (hdom ▸ mem_univ t)).symm
  have e1 : EqOn (T.curve (e i)) (H i 1) (uIcc 0 1) := fun t _ => (h1 i (hdom ▸ mem_univ t)).symm
  set x₀ : S.freePoints := ⟨D.curve i 0, D.isTransverse.mem_freePoints (hin 0)⟩
  have hr : RunsIn x₀ (D.curve i) (uIcc 0 1) :=
    D.runsIn_curve (isPreconnected_uIcc) (fun t _ => hin t) left_mem_uIcc (Joined.refl _)
  have hH := (hc i).mono (prod_mono_right (hdom ▸ subset_univ (uIcc (0 : ℝ) 1)))
  have hUi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc (0 : ℝ) 1, H i u t ∈ S.freePoints :=
    fun u hu t _ => hU i u hu t (hin t)
  have hr0 : RunsIn x₀ (H i 0) (uIcc 0 1) :=
    ⟨hr.1.congr e0.symm, fun t ht => e0 ht ▸ hr.2 t ht⟩
  have hr1 := RunsIn.of_family hH hUi hr0 (right_mem_Icc.2 zero_le_one)
  have hconj := isConj_segmentValue_of_homotopy hH hUi hr0 fun u hu => by
    simpa using (hper i hi u hu 0).symm
  have hr1' : RunsIn x₀ (T.curve (e i)) (uIcc 0 1) :=
    ⟨hr1.1.congr e1, fun t ht => (e1 ht).symm ▸ hr1.2 t ht⟩
  rw [segmentValue_congr hr e0, segmentValue_congr hr1' e1, hnull.segmentValue_eq_one hr1',
    isConj_one_left] at hconj
  exact hD i hi
      ((isNullSegment_iff hr (by simpa using (D.isTransverse.periodic hi 0).symm)).2 hconj)

/-- A diagram without null segments has no null-homotopic loop. -/
lemma HasNoNullSegment.not_isNullSegment (h : D.HasNoNullSegment) (i : Fin D.numCurves)
    (hi : D.isArc i = false) : ¬IsNullSegment S.freePoints (D.curve i) 0 1 :=
  h i 0 1 zero_lt_one (by norm_num) (by rw [hi]; trivial) (by rw [hi]; trivial)

/-- **A diagram without null segments is a sum of bracelets.** -/
theorem mk_mem_closure_of_hasNoNullSegment (D : CurveDiagram S) (hD : D.HasNoNullSegment) :
    ClassicalSkeinAlgebra.mk D ∈
      AddSubmonoid.closure (range (IntegerLamination.bracelet (S := S))) := by
  induction hn : D.crossingPoints.ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    obtain ⟨T, hT, hle, hmin⟩ := exists_deforms_minimal D
    have htT : T.IsTaut := ⟨hT.not_isNullSegment hD.not_isNullSegment, hmin⟩
    have hTn := htT.hasNoNullSegment
    rw [← hD.signedClass_eq, hT.signedClass_eq, hTn.signedClass_eq]
    by_cases hc : T.HasCyclicCrossings
    · exact hTn.mk_mem_closure_of_hasCyclicCrossings hc
    obtain ⟨φ, DA, DB, hφ, hA, hB⟩ := exists_good_resolution hTn htT.not_hasSingularBigon hc
    have hx : φ 0 ∈ T.crossingPoints := hφ.isCrossingWindow.mem_crossingPoints
    have hlt : (T.crossingPoints \ {φ 0}).ncard < n :=
      (Set.ncard_sdiff_singleton_lt_of_mem hx (finite_crossingPoints T)).trans_le (hn ▸ hle)
    rw [ClassicalSkeinAlgebra.mk_eq_of_isResolution hφ]
    exact add_mem (ih _ hlt DA hA (by rw [hφ.crossingPoints_eq.1]))
      (ih _ hlt DB hB (by rw [hφ.crossingPoints_eq.2]))

end Canon.MarkedSurface.CurveDiagram
