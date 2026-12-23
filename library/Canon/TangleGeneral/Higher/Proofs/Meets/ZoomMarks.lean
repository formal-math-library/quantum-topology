import Canon.TangleGeneral.Higher.Proofs.Meets.JetMark
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetZoom

/-!
# The marks along the stages of straightening in a meet

While the form and the tilt of a saddle are straightened in a meet the marks follow the change of
scales, and in the last stage they run to the mark of the jet at which the straightening ends.
The two stretches meet as the last stage starts where the straightening is over, so the moves are
continuous, and marks matched at the centre stay matched.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.zoomAct`: how the marks move at a progress.

## Main results

* `TangleGeneral.Higher.SaddleGraph.zoomAct_upTo_five`: they end at the marks of the jets.
* `TangleGeneral.Higher.SaddleGraph.exists_isMeetMark_zoomAct`: **they stay matched.**
* `TangleGeneral.Higher.SaddleGraph.zoomAct_spatial`: naturality.
-/

open Matrix Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l m : ℕ}

/-- Weights are twice the logarithms of the exponentials of their halves. -/
theorem two_log_exp_half {d : ℕ} (t : Fin d → ℝ) :
    (fun b ↦ 2 * Real.log (Real.exp (t b / 2))) = t :=
  funext fun b ↦ by simp [mul_div_cancel₀]

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l) {hj : j ≤ n} {ι : Type*} [Finite ι] [Nonempty ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {β : ExtSimplex l → Matrix (Fin j) (Fin (n + 1)) ℝ} (hβ : Continuous β)
  {ε : ExtSimplex l → ℝ} (hε : ExtSimplex.IsSmooth ε) (hpos : ∀ s, 0 < ε s)
  (q : C(ExtSimplex l, matchedData hj g))
  (hrows : ∀ s i, IsMatchedForm (jetRows hj (g i) (q s).1.1)
    (β s * Γ.zoomMatrix s (ε s)) (formMatrixOf (q s).1.2.2))

include hε in
omit [Finite ι] [Nonempty ι] in
/-- The scales along the stages are continuous. -/
theorem continuous_zoomScale_step (ξ : Progress l) :
    Continuous fun p : ExtSimplex l × Mark k n ↦
      offRowScale k n j (zoomScale ε (ξ.step 3 p.1) p.1) := by
  have hz : Continuous fun p : ExtSimplex l × Mark k n ↦ zoomScale ε (ξ.step 3 p.1) p.1 := by
    have hs : Continuous fun p : ExtSimplex l × Mark k n ↦
        Real.smoothTransition (ξ.step 3 p.1) :=
      Real.smoothTransition.continuous.comp
        ((ExtSimplex.IsSmooth.continuous (ξ.smooth 3)).comp continuous_fst)
    exact (continuous_const.sub hs).add
      (hs.mul ((ExtSimplex.IsSmooth.continuous hε).comp continuous_fst))
  refine continuous_pi fun i ↦ ?_
  simp only [offRowScale]
  split_ifs
  exacts [continuous_const, hz]

/-- **How the marks move** at a progress: by the change of scales, then to the mark of the jet. -/
def zoomAct (ξ : Progress l) : C(ExtSimplex l × Mark k n, Mark k n) :=
  ⟨fun p ↦ meetStep (jetTangent (q p.1).1).toLinearMap.toMatrix' (Γ.coordMatrix p.1)
      (hrows p.1 (Classical.arbitrary ι))
      (isMatchedForm_meetRows hj g (q p.1) (Classical.arbitrary ι))
      (fun b ↦ Real.exp (jetWeights (q p.1).1.2.1 b / 2)) (ξ.step 4 p.1)
      (p.2.scale (offRowScale k n j (zoomScale ε (ξ.step 3 p.1) p.1))), by
    have hq : Continuous fun p : ExtSimplex l × Mark k n ↦ (q p.1).1 :=
      continuous_subtype_val.comp (q.continuous.comp continuous_fst)
    have hB : Continuous fun s ↦ Γ.zoomMatrix s (ε s) :=
      continuous_entries (M := fun s ↦ Γ.zoomMatrix s (ε s)) fun a b ↦ by
        simp only [zoomMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
        exact (contDiff_pi.1 ((Γ.contDiff_zoomCoords
          ((contDiff_toSimplex_of_isSmooth hε).inv fun y ↦ (hpos (toSimplex y)).ne')
            contDiff_id).clm_apply contDiff_const) a :)
    have hw : Continuous fun p : ExtSimplex l × Mark k n ↦
        p.2.scale (offRowScale k n j (zoomScale ε (ξ.step 3 p.1) p.1)) :=
      (filtrationCondition k n j).continuous_scale (continuous_zoomScale_step hε ξ)
        (fun p i ↦ (offRowScale_pos (zoomScale_pos hpos _ p.1) i).ne') continuous_snd
    refine continuous_meetStep ((hβ.matrix_mul hB).comp continuous_fst)
      ((meetRows hj g).continuous.comp (q.continuous.comp continuous_fst))
      ((continuous_formMatrixOf_jetRows (k := k) hj).1.comp hq.snd.snd) ?_
      ((continuous_entries Γ.contDiff_coordMatrix).comp continuous_fst) ?_
      (fun _ _ ↦ Real.exp_pos _) ((ExtSimplex.IsSmooth.continuous (ξ.smooth 4)).comp
        continuous_fst) hw _ _
    · exact continuous_pi fun a ↦ continuous_pi fun b ↦ by
        simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
        exact (continuous_apply a).comp
          ((continuous_jetTangent.comp hq).clm_apply continuous_const)
    · exact continuous_pi fun b ↦ (((continuous_apply b).comp
        (continuous_jetWeights hq.snd.fst fun p r ↦ (q p.1).2.1 r)).div_const 2).rexp⟩

/-- **They start where they are.** -/
theorem zoomAct_upTo_zero (s : ExtSimplex l) (x : Mark k n) :
    Γ.zoomAct hβ hε hpos q hrows (Progress.upTo l 0) (s, x) = x := by
  have h : ∀ i, (Progress.upTo l 0).step i s = 0 := fun i ↦ by simp [Progress.upTo]
  simp only [zoomAct, ContinuousMap.coe_mk]
  simp only [h, meetStep_zero, zoomScale_zero, offRowScale_one]
  exact (filtrationCondition k n j).scale_one x

/-- **They end at the marks of the jets.** -/
theorem zoomAct_upTo_five (s : ExtSimplex l) (x : Mark k n) :
    Γ.zoomAct hβ hε hpos q hrows (Progress.upTo l 5) (s, x) =
      jetMark hj g (q s) (Γ.coordMatrix s) := by
  have h : (Progress.upTo l 5).step 4 s = 1 := by simp [Progress.upTo]
  simp only [zoomAct, ContinuousMap.coe_mk]
  rw [h, meetStep_one, two_log_exp_half]
  exact targetMark_congr rfl rfl rfl _ _ rfl

variable {c : ExtSimplex l → ℝ} (hT : ∀ s z, z ∈ Γ.others s → Γ.restSlope 0 s z = 0)
  (hc : ExtSimplex.IsSmooth c) (hend : ∀ s, Γ.IsMeetEnd s (c s, ε s))
  (hL : ∀ s, Γ.planeMatrix s + ε s • Γ.tiltMatrix s =
    (jetTangent (q s).1).toLinearMap.toMatrix')
  (hH : ∀ s, c s • ((Γ.zoomMatrix s (ε s))ᵀ * Γ.hessianMatrix s * Γ.zoomMatrix s (ε s)) =
    formMatrixOf (q s).1.2.2)

include hL hH in
/-- **A mark matched at the centre stays matched** at the centre of every stage. -/
theorem exists_isMeetMark_zoomAct {s : ExtSimplex l} {w : Mark k n}
    (hw : IsMeetMark hj g (β s) (Γ.hessianMatrix s) (Γ.planeMatrix s + Γ.tiltMatrix s) w)
    (ξ : Progress l) :
    ∃ β', IsMeetMark hj g β' ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).hessianMatrix s)
      ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).planeMatrix s +
        (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).tiltMatrix s)
      (Γ.zoomAct hβ hε hpos q hrows ξ (s, w)) := by
  simp only [zoomAct, ContinuousMap.coe_mk]
  rcases eq_or_ne (ξ.step 4 s) 0 with h₄ | h₄
  · simp only [h₄, meetStep_zero]
    exact Γ.isMeetMark_zoomPath hj hT hc hε hend hw ξ
  have h₃ : ξ.step 3 s = 1 := ξ.eq_one_of_ne_zero (i := 3) (j := 4) (by decide) h₄
  have eH : (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).hessianMatrix s =
      formMatrixOf (q s).1.2.2 := by
    rw [hessianMatrix_zoomPath, h₃, zoomScale_one,
      show zoomFactor c 1 s = c s from zoomScale_one (ε := c) s, hH]
  have eL : (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).planeMatrix s +
      (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).tiltMatrix s =
        (jetTangent (q s).1).toLinearMap.toMatrix' := by
    rw [tiltMatrix, restSlope_staged, zoomPath_tilt, h₃, zoomScale_one, ← hL,
      show (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).planeMatrix s = Γ.planeMatrix s from rfl,
      tiltMatrix]
    simp
  have hw' : IsMeetMark hj g (β s * Γ.zoomMatrix s (ε s)) (formMatrixOf (q s).1.2.2)
      (jetTangent (q s).1).toLinearMap.toMatrix' (w.scale (offRowScale k n j (ε s))) := by
    rw [← hH, ← eL]
    refine hw.scale (fun i ↦ offRowScale_pos (hpos s) i) (Γ.isUnit_det_zoomMatrix s (hpos s).ne')
      ?_ (one_pos.trans (hend s).one_lt)
    have := Γ.diagonal_mul_tangent_zoomPath hj hT hc hε hend ξ s
    rwa [h₃, zoomScale_one] at this
  rw [eH, eL, h₃, zoomScale_one]
  have hPL : Γ.coordMatrix s * (jetTangent (q s).1).toLinearMap.toMatrix' = 1 := by
    rw [← hL, Matrix.mul_add, Matrix.mul_smul, coordMatrix_mul_planeMatrix,
      coordMatrix_mul_tiltMatrix, smul_zero, add_zero]
  refine hw'.meetStep (hrows s _) (isMatchedForm_meetRows hj g (q s) _) hPL
    (fun _ ↦ Real.exp_pos _) (fun i ↦ ?_) (fun i ↦ ?_) _
  · rw [two_log_exp_half, scaledMeetRows_jetTangent hj _ (q s).2.1]
    exact hrows s i
  · rw [two_log_exp_half, scaledMeetRows_jetTangent hj _ (q s).2.1]
    exact isMatchedForm_meetRows hj g (q s) i

/-- **The moves pull back.** -/
theorem zoomAct_spatial (f : Fin (m + 1) → Fin (l + 1)) {Γ' : SaddleGraph k n j m}
    (eΓ : Γ' = Γ.spatial f) {β' : ExtSimplex m → Matrix (Fin j) (Fin (n + 1)) ℝ}
    (eβ : β' = β ∘ ExtSimplex.map f) {ε' : ExtSimplex m → ℝ} (eε : ε' = ε ∘ ExtSimplex.map f)
    {q' : C(ExtSimplex m, matchedData hj g)} (eq : ∀ s, q' s = q (ExtSimplex.map f s))
    (hβ' : Continuous β') (hε' : ExtSimplex.IsSmooth ε') (hpos' : ∀ s, 0 < ε' s)
    (hrows' : ∀ s i, IsMatchedForm (jetRows hj (g i) (q' s).1.1)
      (β' s * Γ'.zoomMatrix s (ε' s)) (formMatrixOf (q' s).1.2.2))
    (ξ : Progress l) (s : ExtSimplex m) (x : Mark k n) :
    Γ'.zoomAct hβ' hε' hpos' q' hrows' (ξ.spatial f) (s, x) =
      Γ.zoomAct hβ hε hpos q hrows ξ (ExtSimplex.map f s, x) := by
  subst eΓ eβ eε
  obtain rfl : q' = q.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ := ContinuousMap.ext eq
  rfl

end SaddleGraph

end TangleGeneral.Higher

end
