import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Meets.JetSaddle
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TopThin

/-!
# The saddles of the top index over paths of frames

Paths of frames whose starts move smoothly give saddles of the top index: centred at the origin,
over the planes of the starts, with the height of the model of the top index.  They are thin in
selected standard intervals around the origin.

## Main definitions

* `TangleGeneral.Higher.topSaddle x hx`: **the saddles.**

## Main results

* `TangleGeneral.Higher.restSlope_zero_topSaddle`: they are not tilted.
* `TangleGeneral.Higher.isThin_topSaddle`: **they are thin in selected standard intervals.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ}

/-- The differential of the height of the model over a frame. -/
theorem fderiv_topHeight (F : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (v : Fin (n + 1) → ℝ) :
    HasFDerivAt (fun u ↦ ∑ r : Fin (k + n), morseWeight k n (n + 1) r * F u r.castSucc ^ 2)
      (∑ r : Fin (k + n), (-8 * F v r.castSucc) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r.castSucc).comp
          F) v := by
  refine HasFDerivAt.fun_sum fun r _ ↦ ?_
  have h := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
    r.castSucc).comp F).hasFDerivAt (x := v)).pow 2
  refine ((h.const_mul (-4 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · simp [morseWeight_top]
  · rw [smul_smul]
    congr 1
    simp
    ring

/-- Its Hessian. -/
theorem fderiv_fderiv_topHeight (F : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (v z y : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ fun u ↦
        ∑ r : Fin (k + n), morseWeight k n (n + 1) r * F u r.castSucc ^ 2) v z y =
      ∑ r : Fin (k + n), -8 * F z r.castSucc * F y r.castSucc := by
  rw [funext fun u ↦ (fderiv_topHeight F u).fderiv,
    (HasFDerivAt.fun_sum fun r _ ↦
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
        r.castSucc).comp F).hasFDerivAt (x := v)).const_mul (-8 : ℝ)).smul_const
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
            r.castSucc).comp F)).fderiv]
  simp [mul_assoc]

section Saddle

variable (x : C(ExtSimplex l, CapFrames k n)) (hx : ExtSimplex.IsSmooth fun s ↦ startDir (x s))

/-- The displacements from the planes of the starts. -/
def topRest (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  (∑ r : Fin (k + n), morseWeight k n (n + 1) r * (x s).1 0 v r.castSucc ^ 2) • lastUnit k n

/-- Their last coordinate is the height. -/
theorem topRest_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    topRest x v s (Fin.last (k + n)) =
      ∑ r : Fin (k + n), morseWeight k n (n + 1) r * (x s).1 0 v r.castSucc ^ 2 := by
  simp [topRest, lastUnit]

include hx in
/-- The starts move smoothly. -/
theorem contDiff_frameStart : ContDiff ℝ ∞ fun y ↦ (x (toSimplex y)).1 0 :=
  (funext fun y ↦ horizontalIncl_comp_startDir (x (toSimplex y))) ▸
    (contDiff_const (c := horizontalIncl k n)).clm_comp (contDiff_toSimplex_of_isSmooth hx)

/-- **The saddle of the top index over paths of frames.** -/
def topSaddle : SaddleGraph k n (n + 1) l where
  centre _ := 0
  frame s := (x s).1 0
  rest := topRest x
  smooth_centre _ := ExtSimplex.isSmooth_const 0
  smooth_frame := ⟨fun y ↦ (x (toSimplex y)).1 0, contDiff_frameStart x hx,
    fun s ↦ by simp only [toSimplex_val]⟩
  injective_frame s := (x s).2.1 0
  frame_last s := (x s).2.2.1
  exists_row_axis _ h := absurd h (Nat.lt_succ_self n).not_ge
  contDiff_rest := (ContDiff.sum fun (r : Fin (k + n)) _ ↦ contDiff_const.mul
    ((contDiff_pi.1 (((contDiff_frameStart x hx).comp contDiff_snd).clm_apply contDiff_fst)
      r.castSucc).pow 2)).smul contDiff_const
  leftInverse_rest s v := by
    simp [topRest, leftInverse_lastUnit_of_last (fun w ↦ (x s).2.2.1 w)]
  rest_zero s := by simp [topRest]
  fderiv_last_zero s := by
    simp only [topRest_last, (fderiv_topHeight ((x s).1 0) 0).fderiv]
    simp
  hessian_pos s v z hz hrow := absurd ((x s).2.1 0 (a₁ := z) (a₂ := 0) (funext fun i ↦ by
    rw [map_zero ((x s).1 0)]
    induction i using Fin.lastCases with
    | last => exact (x s).2.2.1 z
    | cast r =>
      exact hrow r (by rw [morseWeight_top (Nat.lt_succ_self n).not_ge]; norm_num))) hz
  hessian_neg s v z hz _ := by
    simp only [topRest_last, fderiv_fderiv_topHeight]
    obtain ⟨r, hr⟩ : ∃ r : Fin (k + n), (x s).1 0 z r.castSucc ≠ 0 := by
      by_contra! h
      refine hz ((x s).2.1 0 (a₁ := z) (a₂ := 0) (funext fun i ↦ ?_))
      rw [map_zero ((x s).1 0)]
      induction i using Fin.lastCases with
      | last => exact (x s).2.2.1 z
      | cast r => exact h r
    refine Finset.sum_neg' (fun r _ ↦ ?_) ⟨r, Finset.mem_univ r, ?_⟩
    · nlinarith [mul_self_nonneg ((x s).1 0 z r.castSucc)]
    · nlinarith [mul_self_pos.2 hr]

/-- **It is not tilted** at the centres. -/
theorem restSlope_zero_topSaddle (s : ExtSimplex l) : (topSaddle x hx).restSlope 0 s = 0 := by
  refine ((fderiv_topHeight ((x s).1 0) 0).smul_const (lastUnit k n)).fderiv.trans ?_
  simp

variable {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : K.unop ⟶ HigherCat.cellIndex (k + (n + 1)) (k + (n + 1)))

/-- **Thin in selected standard intervals** around the origin. -/
theorem isThin_topSaddle (hbox : ∀ s, ((0 : Fin (k + (n + 1)) → ℝ), s) ∈
    boxFamily (JetFamily.slotIntervals t l)) :
    (topSaddle x hx).IsThin (JetFamily.slotIntervals t l) :=
  (topSaddle x hx).isThin_topModel (Nat.lt_succ_self n) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hbox
    fun s ↦ JetFamily.isStandardSide_slotIntervals t s

end Saddle

end TangleGeneral.Higher

end
