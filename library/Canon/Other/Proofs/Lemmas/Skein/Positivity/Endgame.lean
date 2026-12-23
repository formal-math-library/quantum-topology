import Canon.Other.Proofs.Lemmas.Skein.Positivity.BraceletExpansion
import Canon.Other.Proofs.Lemmas.Skein.Positivity.CyclicRoots
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Invariance
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralUnion

/-!
# Diagrams with cyclic crossings are sums of bracelets

A loop without null segments whose value is a power of that of a simple loop deforms to a spiral
about it, so its class is the Chebyshev polynomial of the class of the simple loop.

## Main results

* `Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.mk_single_eq_chebyshev`;
* `Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.mk_mem_closure_of_hasCyclicCrossings`.
-/

noncomputable section

open Set Function Polynomial

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D E : CurveDiagram S}

/-- A simple loop has a parametrisation in each direction, with the inverse values. -/
lemma exists_oriented_copy (j : Fin E.numCurves) (hj : E.isArc j = false)
    (hE : (E.single j).IsCrossingless) {x₀ : S.freePoints} (hr : RunsIn x₀ (E.curve j) univ)
    (k : ℤ) :
    ∃ (R : CurveDiagram S) (r : Fin R.numCurves), (R.single r).IsCrossingless ∧
      R.isArc r = false ∧
      ClassicalSkeinAlgebra.mk (R.single r) = ClassicalSkeinAlgebra.mk (E.single j) ∧
      RunsIn x₀ (R.curve r) univ ∧
      IsConj (segmentValue x₀ (R.curve r) 0 1 ^ k.natAbs)
        (segmentValue x₀ (E.curve j) 0 1 ^ k) := by
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨E, j, hE, hj, rfl, hr, ?_⟩
    rw [← zpow_natCast, Int.natAbs_of_nonneg hk]
  · obtain ⟨R, hR, hRc, hRimg, hRj⟩ := E.exists_reverse j hj hE
    let r : Fin R.numCurves := (finCongr hR.symm) 0
    have hRs : (R.single r).image = R.image :=
      (image_single _).trans (Subset.antisymm (subset_iUnion R.component r)
        (iUnion_subset fun q => by
          rw [show q = r from (finCongr hR).injective (Subsingleton.elim _ _)]))
    refine ⟨R, r, (isCrossingless_iff_of_image_eq hRs.symm).1 hRc, (hRj _).1,
      ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (IsIsotopic.of_image_eq (hRs.trans hRimg)), ?_, ?_⟩
    · rw [(hRj _).2]
      simpa using hr.affine 0 (-1)
    · rw [(hRj _).2]
      have e₁ := segmentValue_affine hr 0 (-1) 0 1
      simp only [mul_zero, add_zero, mul_one, zero_add, neg_one_mul] at e₁
      have e₂ := isConj_segmentValue_period hr (E.isTransverse.periodic hj) (-1)
      rw [neg_add_cancel] at e₂
      rw [e₁, segmentValue_inv' hr (-1) 0,
        show k = -(k.natAbs : ℤ) by omega, zpow_neg, zpow_natCast, Int.natAbs_neg,
        Int.natAbs_natCast, ← inv_pow]
      exact (isConj_inv_of_isConj e₂.symm).pow _

/-- **A loop without null segments which is a power of a simple loop** has as class the Chebyshev
polynomial of the simple loop. -/
theorem HasNoNullSegment.mk_single_eq_chebyshev (hns : D.HasNoNullSegment) {i : Fin D.numCurves}
    (hi : D.isArc i = false) {j : Fin E.numCurves} (hj : E.isArc j = false)
    (hE : (E.single j).IsCrossingless)
    (hnull : ¬IsNullSegment S.freePoints (E.curve j) 0 1) {x₀ : S.freePoints}
    (hD : RunsIn x₀ (D.curve i) univ) (hr : RunsIn x₀ (E.curve j) univ) {k : ℤ} (hk : k ≠ 0)
    (hconj : IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ (E.curve j) 0 1 ^ k)) :
    ClassicalSkeinAlgebra.mk (D.single i) =
      aeval (ClassicalSkeinAlgebra.mk (E.single j)) (Chebyshev.C ℤ k.natAbs) := by
  obtain ⟨R, r, hRc, hRa, hRmk, hRrun, hRv⟩ := exists_oriented_copy j hj hE hr k
  obtain ⟨U, e, hUa, hUmk, hUv, hUns⟩ := exists_spiralUnion (fun _ : Fin 1 => R) (fun _ => r)
    (fun _ => hRc) (fun _ => k.natAbs) (fun _ => Int.natAbs_pos.2 hk)
    fun _ h => by simp [hRa] at h
  obtain ⟨x₁, hx₁, hU₁, hv⟩ := hUv 0 hRa
  -- the spiral is freely homotopic to the simple loop wound about itself
  set g : ℝ → S.carrier := fun t => R.curve r (0 + (k.natAbs : ℝ) * t)
  have hgv : ∀ {x : S.freePoints}, RunsIn x (R.curve r) univ →
      IsConj (segmentValue x g 0 1) (segmentValue x (R.curve r) 0 1 ^ k.natAbs) := fun {x} hx => by
    have h := isConj_segmentValue_periods hx (R.isTransverse.periodic hRa) 0 k.natAbs
    rw [zero_add] at h
    rw [show g = fun t => R.curve r (0 + (k.natAbs : ℝ) * t) from rfl, segmentValue_affine hx]
    simpa only [mul_zero, mul_one, zero_add] using h.symm
  have hgp : Periodic g 1 := fun t => by
    simp only [g, zero_add, mul_add, mul_one]
    simpa using (R.isTransverse.periodic hRa).nat_mul k.natAbs ((k.natAbs : ℝ) * t)
  obtain ⟨H, hH, hHU, hHp, hH0, hH1⟩ := exists_periodic_homotopy_of_isConj hU₁
    (hx₁.affine 0 k.natAbs) (U.isTransverse.periodic ((hUa 0).trans hRa)) hgp
    (hv.trans (hgv hx₁).symm)
  have hsame := HasSameLoopValue.of_homotopy (U := S.freePoints) hH.continuousOn
    (fun u _ t => hHU u t) (fun u _ => hHp u) x₀
  rw [hH0, hH1] at hsame
  have hU₀ : RunsIn x₀ (U.curve (e 0)) univ := hsame.1.2 (hRrun.affine 0 k.natAbs)
  have hUconj : IsConj (segmentValue x₀ (U.curve (e 0)) 0 1) (segmentValue x₀ g 0 1) := by
    have h := isConj_segmentValue_of_homotopy (x₀ := x₀) (H := H) (a := 0) (b := 1)
      hH.continuousOn (fun u _ t _ => hHU u t) (hH0 ▸ hU₀.mono (subset_univ _))
      fun u _ => by simpa using (hHp u 0).symm
    rwa [hH0, hH1] at h
  have hUnull : U.HasNoNullSegment := hUns fun _ _ hn => by
    refine hnull ((isNullSegment_iff (hr.mono (subset_univ _))
      (by simpa using (E.isTransverse.periodic hj 0).symm)).2 ?_)
    have h1 := hn.segmentValue_eq_one (hRrun.mono (subset_univ _))
    rw [h1, one_pow, isConj_one_right] at hRv
    have := isMulTorsionFree_freePoints S x₀
    exact zpow_left_injective hk (hRv.trans (one_zpow k).symm)
  have hdef : (D.single i).Deforms U := Deforms.of_segmentValue (D := D.single i) e
    (fun q => by
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (hUa 0).trans (hRa.trans hi.symm))
    (fun q _ => by
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨x₀, hD, hU₀, hconj.trans (hRv.symm.trans ((hgv hRrun).symm.trans hUconj.symm))⟩)
    fun q hq => by simp [single, hi] at hq
  have hs : (D.single i).HasNoNullSegment := fun _ => hns i
  have h := hdef.signedClass_eq
  rw [hs.signedClass_eq, hUnull.signedClass_eq, hUmk, Fin.prod_univ_one, hRmk] at h
  exact h

/-- **A diagram without null segments and with cyclic crossings is a sum of bracelets.** -/
theorem HasNoNullSegment.mk_mem_closure_of_hasCyclicCrossings (hns : D.HasNoNullSegment)
    (hcyc : D.HasCyclicCrossings) :
    ClassicalSkeinAlgebra.mk D ∈
      AddSubmonoid.closure (range (IntegerLamination.bracelet (S := S))) := by
  obtain ⟨E, hE, hroot⟩ := hns.exists_roots hcyc
  choose σ ha hm hl using hroot
  have hw : ∀ i, ∃ n : ℕ, 0 < n ∧ (E.isArc (σ i) = true → n = 1) ∧
      ClassicalSkeinAlgebra.mk (D.single i) =
        aeval (ClassicalSkeinAlgebra.mk (E.single (σ i))) (Chebyshev.C ℤ n) := fun i => by
    cases hi : D.isArc i with
    | true =>
      exact ⟨1, one_pos, fun _ => rfl, by rw [Nat.cast_one, Chebyshev.C_one, aeval_X, hm i hi]⟩
    | false =>
      obtain ⟨hnull, x₀, hD, hr, k, hk, hconj⟩ := hl i hi
      exact ⟨k.natAbs, Int.natAbs_pos.2 hk, fun h => by simp [ha i, hi] at h,
        hns.mk_single_eq_chebyshev hi ((ha i).trans hi)
          (fun a b s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) a b,
            (hE (σ i) (σ i) s hs t ht h).2⟩) hnull hD hr hk hconj⟩
  choose n hn hn1 heq using hw
  rw [mk_eq_prod_single D, Finset.prod_congr rfl fun i _ => heq i]
  exact hE.prod_chebyshev_mem_closure σ n hn hn1 fun i hi => (hl i ((ha i).symm.trans hi)).1

end Canon.MarkedSurface.CurveDiagram
