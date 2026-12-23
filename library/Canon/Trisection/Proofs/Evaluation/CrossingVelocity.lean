/-
The velocities of the squeezed shadow near the axes of the squares.
-/
import Canon.Trisection.Proofs.Evaluation.PlumbingCoords

/-!
# Velocities in coordinates

In the middle strips the squeezed shadow is the chart after a linear map of the coordinates, so
the cross product of two velocities over one point is that in coordinates times a positive factor.

## Main results

* `HandleCalculus.IsPlumbed.hasDerivAt_shadow_below`, `…hasDerivAt_shadow_above`.
* `HandleCalculus.PlumbingCharts.planeCross_map_pos_iff`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HandleCalculus

open Canon.Link (planeCross)

/-- A chart keeps the sign of cross products. -/
theorem PlumbingCharts.planeCross_map_pos_iff {n : ℕ} (P : PlumbingCharts n) (i : Fin n)
    {z : ℝ × ℝ} (hz : z ∈ openSquare 3) (v w : ℝ × ℝ) :
    (0 < planeCross (fderiv ℝ (P.map i) z v) (fderiv ℝ (P.map i) z w) ↔ 0 < planeCross v w) ∧
      (planeCross (fderiv ℝ (P.map i) z v) (fderiv ℝ (P.map i) z w) ≠ 0 ↔ planeCross v w ≠ 0) := by
  rw [HandleCalculus.planeCross_map]
  exact ⟨mul_pos_iff_of_pos_left (P.det_pos i z hz), mul_ne_zero_iff_left (P.det_pos i z hz).ne'⟩

namespace IsPlumbed

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} (h : IsPlumbed P M)

/-- Coordinates inside the square stay over it for a while. -/
theorem eventually_over {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hc : P.coord i (M.curve j t) ∈ openSquare 2) :
    ∀ᶠ s in 𝓝 t, M.curve j s ∈ P.over i 2 := by
  have hsh : Continuous (M.shadow j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (M.smooth j).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (M.smooth j).continuous)
  have hmem : M.shadow j t ∈ P.map i '' openSquare 3 :=
    image_mono (PlumbingCharts.closedSquare_subset (by norm_num)) hi
  filter_upwards [hsh.continuousAt.eventually ((P.isOpen_image i).mem_nhds hmem),
    (contDiffAt_coord hi).continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hc)]
    with s hs hs'
  obtain ⟨z, hz, hzs⟩ := hs
  have hzs' : P.map i z = (M.curve j s 0, M.curve j s 1) := hzs
  refine ⟨z, ?_, hzs'⟩
  have e : P.coord i (M.curve j s) = z := by
    rw [PlumbingCharts.coord, ← hzs', P.inv_map i z hz]
  rw [e] at hs'
  exact ⟨Ioo_subset_Icc_self hs'.1, Ioo_subset_Icc_self hs'.2⟩

include h

/-- The velocity of the squeezed shadow of a strand below in the middle strip. -/
theorem hasDerivAt_shadow_below {u : ℝ} {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hl : M.curve j t 2 < P.level i)
    (hv : |(P.coord i (M.curve j t)).2| < 1) :
    HasDerivAt (fun s => shadowPoint (P.squeeze u (M.curve j s)))
      (fderiv ℝ (P.map i) ((1 - u) * (P.coord i (M.curve j t)).1, (P.coord i (M.curve j t)).2)
        ((1 - u) * (deriv (fun s => P.coord i (M.curve j s)) t).1,
          (deriv (fun s => P.coord i (M.curve j s)) t).2)) t := by
  have hx := h.below_strip i j t hi hl hv.le
  have hc : HasDerivAt (fun s => P.coord i (M.curve j s)) _ t :=
    ((contDiffAt_coord hi).differentiableAt (by simp)).hasDerivAt
  have hlin := (hc.hasFDerivAt.fst.hasDerivAt.const_mul (1 - u)).prodMk
    hc.hasFDerivAt.snd.hasDerivAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hlin
  refine ((((P.contDiff_map i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    hlin)).congr_of_eventuallyEq ?_
  have hz : ∀ᶠ s in 𝓝 t, M.curve j s 2 < P.level i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (M.smooth j).continuous).continuousAt.eventually (eventually_lt_nhds hl)
  filter_upwards [eventually_over hi ⟨abs_lt.1 (hx.trans one_lt_two),
      abs_lt.1 (hv.trans one_lt_two)⟩, hz,
    hc.continuousAt.snd.abs.eventually (eventually_lt_nhds hv)] with s hs hls hvs
  show shadowPoint _ = P.map i _
  rw [shadowPoint, P.squeeze_of_over u hs, h.squareSqueeze_below hs hls hvs.le]

/-- The velocity of the squeezed shadow of a strand above in the middle strip. -/
theorem hasDerivAt_shadow_above {u : ℝ} {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hl : P.level i < M.curve j t 2)
    (hv : |(P.coord i (M.curve j t)).1| < 1) :
    HasDerivAt (fun s => shadowPoint (P.squeeze u (M.curve j s)))
      (fderiv ℝ (P.map i) ((P.coord i (M.curve j t)).1, (1 - u) * (P.coord i (M.curve j t)).2)
        ((deriv (fun s => P.coord i (M.curve j s)) t).1,
          (1 - u) * (deriv (fun s => P.coord i (M.curve j s)) t).2)) t := by
  have hy := h.above_strip i j t hi hl hv.le
  have hc : HasDerivAt (fun s => P.coord i (M.curve j s)) _ t :=
    ((contDiffAt_coord hi).differentiableAt (by simp)).hasDerivAt
  have hlin := hc.hasFDerivAt.fst.hasDerivAt.prodMk
    (hc.hasFDerivAt.snd.hasDerivAt.const_mul (1 - u))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hlin
  refine ((((P.contDiff_map i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    hlin)).congr_of_eventuallyEq ?_
  have hz : ∀ᶠ s in 𝓝 t, P.level i < M.curve j s 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (M.smooth j).continuous).continuousAt.eventually (eventually_gt_nhds hl)
  filter_upwards [eventually_over hi ⟨abs_lt.1 (hv.trans one_lt_two),
      abs_lt.1 (hy.trans one_lt_two)⟩, hz,
    hc.continuousAt.fst.abs.eventually (eventually_lt_nhds hv)] with s hs hls hvs
  show shadowPoint _ = P.map i _
  rw [shadowPoint, P.squeeze_of_over u hs, h.squareSqueeze_above hs hls hvs.le]

end IsPlumbed

end HandleCalculus
