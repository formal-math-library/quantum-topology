import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Marks

/-!
# Data of marks carried along changes of the coordinates

A smooth change of the coordinates of the positions carries a frame chart to one with the frame
changed by the matrix of the differential.  With the mark pulled back by this differential the
orthonormal frames correspond.

## Main definitions

* `TangleGeneral.Higher.changeTimes Θ`: points with times changed.
* `TangleGeneral.Higher.changeSpace Θ`: the change on points with `k` coordinates of space.

## Main results

* `TangleGeneral.Higher.isFrameChart_changeSpace`: charts move.
* `TangleGeneral.Higher.isOrthoFrame_of_pushMatrix`: frames move.
-/

open Set Filter Canon.Bordism CobordismGeneral HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- Points with times changed by a map. -/
def changeTimes (Θ : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (e : Canon.Bordism.Ambient (k + (n + 1))) : Canon.Bordism.Ambient (k + (n + 1)) :=
  (e.1, Θ e.2)

/-- The change on points with `k` coordinates of space read there. -/
def changeSpace (Θ : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (q : Canon.Bordism.Ambient (n + 1)) : Canon.Bordism.Ambient (n + 1) :=
  (fun j ↦ if h : j < k then Θ (coordVector q) (Fin.castAdd (n + 1) ⟨j, h⟩) else q.1 j,
    fun i ↦ Θ (coordVector q) (Fin.natAdd k i))

/-- It is the change of the times. -/
theorem changeSpace_prependTimesEquiv (Θ : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (p : Canon.Bordism.Ambient (k + (n + 1))) :
    changeSpace Θ (prependTimesEquiv k (n + 1) p) =
      prependTimesEquiv k (n + 1) (changeTimes Θ p) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · by_cases h : j < k <;>
      simp [changeSpace, changeTimes, prependTimesEquiv_fst, h, coordVector]
  · simp [changeSpace, changeTimes, coordVector]
    rfl

/-- **A chart moves with the coordinates and its frame with the differential.** -/
theorem isFrameChart_changeSpace {Θ : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) {M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart S x v c)
    (hM : ∀ u, fderiv ℝ Θ (coordVector x) u = M *ᵥ u) :
    IsFrameChart (changeSpace Θ '' S) (changeSpace Θ x)
      (fun i ↦ linearPointSpace M 0 (v i)) (fun ξ ↦ changeSpace Θ (c ξ)) := by
  obtain ⟨hpos, hd⟩ := hasFDerivAt_position (k := k) hc
  have hsm : ∀ i, ContDiffAt ℝ ∞ (fun ξ ↦ Θ (coordVector (k := k) (c ξ)) i) 0 := fun i ↦
    (contDiffAt_pi.1 (hΘ.contDiffAt.comp 0 hpos) i)
  have hΘd : HasFDerivAt Θ (fderiv ℝ Θ (coordVector x)) (coordVector (k := k) (c 0)) := by
    rw [hc.apply_zero]
    exact (hΘ.differentiable (by simp) _).hasFDerivAt
  have hder : ∀ i w, fderiv ℝ (fun ξ ↦ Θ (coordVector (k := k) (c ξ)) i) 0 w =
      ∑ l, w l * (M *ᵥ coordVector (k := k) (v l)) i := fun i w ↦ by
    have h := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).hasFDerivAt).comp
        (0 : Fin (n + 1) → ℝ) (hΘd.comp (0 : Fin (n + 1) → ℝ) hd)
    refine (congrArg (· w) (HasFDerivAt.fderiv h)).trans ?_
    simp [hM, Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine ⟨by rw [hc.apply_zero], hc.eventually_mem.mono fun _ h ↦ mem_image_of_mem _ h,
    fun j ↦ ?_, contDiffAt_pi.2 fun i ↦ hsm _, fun j w ↦ ?_, fun w ↦ funext fun i ↦ ?_⟩
  · by_cases h : j < k
    · simpa only [changeSpace, dif_pos h] using hsm _
    · simpa only [changeSpace, dif_neg h] using hc.contDiffAt_fst j
  · by_cases h : j < k
    · simp only [changeSpace, linearPointSpace, dif_pos h, add_zero]
      exact hder _ w
    · simpa only [changeSpace, linearPointSpace, dif_neg h] using hc.fderiv_fst j w
  · simp only [changeSpace, linearPointSpace, add_zero]
    rw [fderiv_pi fun i ↦ (hsm (Fin.natAdd k i)).differentiableAt (by simp),
      ContinuousLinearMap.coe_pi']
    simp only [hder, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- An orthonormal frame for a carried mark comes from one with the same labels. -/
theorem isOrthoFrame_of_pushMatrix {M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (hM : IsUnit M) {w : Mark k n} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hf : IsOrthoFrame (w.pushMatrix M).2.1 f) :
    IsOrthoFrame w.2.1 (fun i ↦ linearPointSpace M⁻¹ 0 (f i)) ∧
      readLabels w (fun i ↦ linearPointSpace M⁻¹ 0 (f i)) = readLabels (w.pushMatrix M) f := by
  refine ⟨⟨fun i j hj ↦ by simp [linearPointSpace, not_lt.2 hj, hf.eq_zero i j hj],
    fun i j ↦ ?_⟩, funext fun a ↦ funext fun i ↦ ?_⟩
  · rw [← hf.weightedDot_eq i j]
    simp only [coordVector_linearPointSpace, add_zero, Mark.pushMatrix, weightedDot_pushMatrix hM]
  · simp only [readLabels, coordVector_linearPointSpace, add_zero, Mark.pushMatrix, if_pos hM,
      Matrix.dotProduct_mulVec]

end TangleGeneral.Higher
