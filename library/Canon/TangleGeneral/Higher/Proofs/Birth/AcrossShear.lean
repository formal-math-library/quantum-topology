import Canon.TangleGeneral.Higher.Proofs.Birth.Across

/-!
# The velocities of a birth chart contracted across its axis

At every scale, also at scale `0`, the points of a birth chart contracted across its axis move
horizontally, along the coordinates across the axis, as the chart at the scaled point, and along
the axis coordinate by its change.  So their tangent planes lie over those of the chart beyond the
axis, and contain no vertical vector where those of the chart contain none.

## Main results

* `TangleGeneral.Higher.IsBirthChart.horizontal_fderiv_acrossPath`: the velocities across the
  axis.
* `TangleGeneral.Higher.IsBirthChart.fderiv_acrossPath_axis`: along it.
* `TangleGeneral.Higher.IsBirthChart.eq_zero_of_horizontal_fderiv_acrossPath`: no vertical vector.
-/

open Set Filter HigherBord
open Canon.Bordism (IsSmoothAlongFibres fibreDeriv)
open CobordismGeneral.Generation
open CobordismGeneral.Sites (hasDerivAt_add_smul)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh) {t : ℝ}
  {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hq : (x, w, t) ∈ blowDom p dom)
include h hq

/-- The points at a scale are differentiable along the coordinates. -/
theorem IsBirthChart.differentiableAt_acrossPath :
    DifferentiableAt ℝ (fun y ↦ acrossPath p φ F t (y, w)) x :=
  ((h.contDiffOn_acrossPath.contDiffAt ((isOpen_blowDom p h.isOpen).mem_nhds hq)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

/-- **Across the axis the horizontal velocities are those of the chart at the scaled point.** -/
theorem IsBirthChart.horizontal_fderiv_acrossPath {v : Fin (n + 1) → ℝ} (hv : v p = 0) :
    horizontal k n (fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) x v) =
      horizontal k n (fderiv ℝ (fun y ↦ φ (y, w)) (axisScale p t x) v) := by
  have hS : IsSmoothAlongFibres (fun r ↦ horizontal k n (φ r)) dom :=
    IsSmoothAlongFibres.of_contDiffOn_prod h.isOpen h.contDiffOn_horizontal
  have hhor : fibreDeriv (fun r ↦ horizontal k n (φ r)) (axisScale p t x, w) v =
      horizontal k n (fderiv ℝ (fun y ↦ φ (y, w)) (axisScale p t x) v) :=
    DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _
      ((h.contDiffAt_slice hq.2).differentiableAt (by simp)).hasFDerivAt).fderiv v
  have hblow : fibreDeriv (axisBlow p fun r ↦ horizontal k n (φ r)) (x, w, t) v =
      fibreDeriv (fun r ↦ horizontal k n (φ r)) (axisScale p t x, w) v := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [fibreDeriv_axisBlow_zero p h.isOpen hS hq hv, axisScale_apply]
      simp
    · rw [fibreDeriv_axisBlow_of_ne p h.isOpen hS hq ht, hv, Pi.single_zero, map_zero, sub_zero,
        show axisScale p t v = t • v by simp [axisScale_apply, hv, axisCross_eq_self p hv],
        map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [← hhor, ← hblow]
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := hasDerivAt_add_smul _ _ _
  have h₁ := (horizontal k n).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((h.differentiableAt_acrossPath hq).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
  have h₂ := (((isSmoothAlongFibres_axisBlow p h.isOpen hS).hasFDerivAt
    hq).comp_hasDerivAt_of_eq 0 hl (by simp)).const_add
      (horizontal k n (φ (Pi.single p (x p), w)))
  exact h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun a ↦ by
    simp [horizontal_acrossPath, hv]))

/-- **Along the axis coordinate they move by its change**, as the chart does. -/
theorem IsBirthChart.fderiv_acrossPath_axis (hn : 1 ≤ n) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) x v ⟨k + n + p - ((p : ℕ) + 1), by omega⟩ =
        v p ∧
      fderiv ℝ (fun y ↦ φ (y, w)) (axisScale p t x) v ⟨k + n + p - ((p : ℕ) + 1), by omega⟩ =
        v p := by
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p
  refine ⟨DFunLike.congr_fun ((hasFDerivAt_pi'.1 (h.differentiableAt_acrossPath hq).hasFDerivAt
    ⟨k + n + p - ((p : ℕ) + 1), by omega⟩).unique (π.hasFDerivAt.congr_of_eventuallyEq ?_)) v, ?_⟩
  · exact ((Continuous.prodMk_left (w, t)).continuousAt.eventually
      ((isOpen_blowDom p h.isOpen).mem_nhds hq)).mono fun y hy ↦
        h.acrossPath_axis hn (q := (y, w)) hy
  · rw [h.fderiv_coord hq.2 _ (fun y hy ↦ h.axis_row hn hy)]
    exact DFunLike.congr_fun π.hasFDerivAt.fderiv v

/-- **The contracted planes contain no vertical vector** where that of the chart contains
none. -/
theorem IsBirthChart.eq_zero_of_horizontal_fderiv_acrossPath (hn : 1 ≤ n)
    (himm : ∀ u, horizontal k n (fderiv ℝ (fun y ↦ φ (y, w)) (axisScale p t x) u) = 0 → u = 0)
    {v : Fin (n + 1) → ℝ}
    (hv : horizontal k n (fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) x v) = 0) : v = 0 := by
  have hvp : v p = 0 := by
    have hr : k + n + p - ((p : ℕ) + 1) < k + n := by omega
    rw [← (h.fderiv_acrossPath_axis hq hn v).1]
    exact congrFun hv ⟨_, hr⟩
  exact himm v ((h.horizontal_fderiv_acrossPath hq hvp).symm.trans hv)

end TangleGeneral.Higher
