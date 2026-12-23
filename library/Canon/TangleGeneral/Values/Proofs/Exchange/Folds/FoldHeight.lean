import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldModels

/-!
# Folded functions of the plane

The square of a linear form in the two coordinates plus a function of the second is critical
along the first on a line, where it is this function: the curve of the fold seen in the last two
directions.  A turn of the curve is a minimum or a saddle of the plane, or, where the curve
inflects, a birth.  So when the curve keeps off the intervals, with its turns of the kinds of the
exchange, the folded function gives allowed models.

## Main definitions

* `TangleGeneral.Values.foldHeight a m`: the folded function.
* `TangleGeneral.Values.IsExchangeTurn a f x`: the turns of the exchange.
* `TangleGeneral.Values.IsFoldModel G a m`: the conditions on intervals, tilt and curve.

## Main results

* `TangleGeneral.Values.IsFoldModel.isSolidModel`, `IsFoldModel.allowed`: **allowed models.**
-/

open CategoryTheory Set Filter
open TangleGeneral.Local (Diagram)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ} {m : ℝ × E → ℝ}

/-- **The folded function**: the square of a tilted coordinate plus a curve of the second. -/
def foldHeight (a : E → ℝ) (m : ℝ × E → ℝ) (z : (Fin 2 → ℝ) × E) : ℝ :=
  (z.1 0 + a z.2 * z.1 1) ^ 2 + m (z.1 1, z.2)

/-- It is smooth. -/
theorem contDiff_foldHeight (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (foldHeight a m) := by
  unfold foldHeight
  fun_prop

/-- Its derivative along the plane. -/
theorem fderiv_foldHeight (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (z : Fin 2 → ℝ) (pt : E)
    (w : Fin 2 → ℝ) :
    fderiv ℝ (foldHeight a m) (z, pt) (w, 0) = 2 * (z 0 + a pt * z 1) * (w 0 + a pt * w 1) +
      deriv (fun x ↦ m (x, pt)) (z 1) * w 1 := by
  have hd : DifferentiableAt ℝ (foldHeight a m) (z, pt) :=
    (contDiff_foldHeight ha hm).differentiable (by simp) _
  have hl : HasDerivAt (fun r : ℝ ↦ foldHeight a m (z + r • w, pt))
      (fderiv ℝ (foldHeight a m) (z, pt) (w, 0)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z).prodMk
        (hasDerivAt_const (0 : ℝ) pt)).congr_deriv (by simp)) (by simp)
  have hc : DifferentiableAt ℝ (fun x ↦ m (x, pt)) (z 1) :=
    (hm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have hr : ∀ i, HasDerivAt (fun r : ℝ ↦ z i + r * w i) (w i) 0 := fun i ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (z i)
  have hf : HasDerivAt (fun r : ℝ ↦ ((z 0 + r * w 0) + a pt * (z 1 + r * w 1)) ^ 2 +
      m (z 1 + r * w 1, pt)) (2 * (z 0 + a pt * z 1) * (w 0 + a pt * w 1) +
        deriv (fun x ↦ m (x, pt)) (z 1) * w 1) 0 :=
    ((((hr 0).add ((hr 1).const_mul (a pt))).pow 2).add
      (hc.hasDerivAt.comp_of_eq 0 (hr 1) (by simp))).congr_deriv (by simp)
  refine hl.unique ?_
  simpa [foldHeight] using hf

/-- Its second derivative along the plane. -/
theorem fderiv_fderiv_foldHeight (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (z : Fin 2 → ℝ)
    (pt : E) (x y : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ fun w ↦ foldHeight a m (w, pt)) z x y =
      2 * (x 0 + a pt * x 1) * (y 0 + a pt * y 1) +
        deriv (deriv fun X ↦ m (X, pt)) (z 1) * x 1 * y 1 := by
  have hm₁ : ContDiff ℝ ∞ fun X ↦ m (X, pt) := hm.comp (contDiff_id.prodMk contDiff_const)
  have hg : ContDiff ℝ ∞ fun w ↦ foldHeight a m (w, pt) :=
    (contDiff_foldHeight ha hm).comp (contDiff_id.prodMk contDiff_const)
  have e : (fun w ↦ fderiv ℝ (fun w ↦ foldHeight a m (w, pt)) w y) = fun w ↦
      2 * (w 0 + a pt * w 1) * (y 0 + a pt * y 1) + deriv (fun X ↦ m (X, pt)) (w 1) * y 1 := by
    funext w
    have h : HasFDerivAt (fun v ↦ foldHeight a m (v, pt)) _ w :=
      ((contDiff_foldHeight ha hm).differentiable (by simp) _).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_left w pt)
    rw [h.fderiv, ← fderiv_foldHeight ha hm]
    simp
  have h1 : fderiv ℝ (fderiv ℝ fun w ↦ foldHeight a m (w, pt)) z x y =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun w ↦ foldHeight a m (w, pt)) w y) z x := by
    rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp) z) (differentiableAt_const y)]
    simp
  have hd : DifferentiableAt ℝ (deriv fun X ↦ m (X, pt)) (z 1) :=
    ((contDiff_infty_iff_deriv.1 hm₁).2).differentiable (by simp) _
  let π : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have h : HasFDerivAt (fun w : Fin 2 → ℝ ↦ 2 * (w 0 + a pt * w 1) * (y 0 + a pt * y 1) +
      deriv (fun X ↦ m (X, pt)) (w 1) * y 1) _ z :=
    ((((π 0).hasFDerivAt.add ((π 1).hasFDerivAt.const_mul (a pt))).const_mul 2).mul_const
      (y 0 + a pt * y 1)).add
        ((HasDerivAt.comp_hasFDerivAt (h₂ := deriv fun X ↦ m (X, pt)) (f := fun w ↦ π 1 w) z
          hd.hasDerivAt (π 1).hasFDerivAt).mul_const (y 1))
  rw [h1, e, h.fderiv]
  simp [π]
  ring

/-- **A turn of the exchange** of a curve at a tilt: convex, concave away from the degenerate
curvature of the tilt, or inflected on the side of the tilt. -/
def IsExchangeTurn (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < deriv (deriv f) x ∨ deriv (deriv f) x < 0 ∧ deriv (deriv f) x ≠ (1 + 2 * a) * (2 - a) ∨
    deriv (deriv f) x = 0 ∧ (1 + 2 * a) * iteratedDeriv 3 f x < 0

/-- A turn of the exchange on the fold is a minimum, a saddle or a birth of the exchange. -/
theorem IsExchangeTurn.hasExchangeForm_or_hasExchangeFold (ha : ContDiff ℝ ∞ a)
    (hm : ContDiff ℝ ∞ m) {z : Fin 2 → ℝ} {pt : E} (hz : z 0 + a pt * z 1 = 0)
    (h : IsExchangeTurn (a pt) (fun x ↦ m (x, pt)) (z 1)) :
    HasExchangeForm (foldHeight a m) z pt ∨ HasExchangeFold (foldHeight a m) z pt := by
  set t := a pt
  set c := deriv (deriv fun X ↦ m (X, pt)) (z 1) with hc
  have hG := fderiv_fderiv_foldHeight ha hm z pt
  obtain h | ⟨h, hne⟩ | ⟨h, h3⟩ :
      0 < c ∨ c < 0 ∧ c ≠ (1 + 2 * t) * (2 - t) ∨
        c = 0 ∧ (1 + 2 * t) * iteratedDeriv 3 (fun X ↦ m (X, pt)) (z 1) < 0 := h
  · refine Or.inl (Or.inl fun v hv ↦ ?_)
    rw [hG, ← hc]
    rcases eq_or_ne (v 1) 0 with h1 | h1
    · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
      rw [h1]
      nlinarith [mul_self_pos.2 h0]
    · nlinarith [mul_self_nonneg (v 0 + t * v 1), mul_pos h (mul_self_pos.2 h1)]
  · refine Or.inl (Or.inr ⟨?_, ?_⟩)
    · simp only [hG, ← hc]
      simp
      nlinarith
    · simp only [hG, ← hc]
      simp
      by_contra! hh
      obtain ⟨h₁, h₂⟩ := hh
      exact hne (by linarith)
  · have hs : 1 + 2 * t ≠ 0 := fun e ↦ by simp [e] at h3
    have hu : 0 < (1 + 2 * t) ^ 2 := sq_pos_of_ne_zero hs
    refine Or.inr ⟨![t / (1 + 2 * t), -1 / (1 + 2 * t)], ?_, fun w ↦ ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · rw [hG, ← hc, h]
      simp
      left
      field_simp
      ring
    · rw [hG, ← hc, h]
      simp
      nlinarith
    · have e : (fun r : ℝ ↦ foldHeight a m
          (z + r • ![t / (1 + 2 * t), -1 / (1 + 2 * t)], pt)) =
          fun r ↦ (fun X ↦ m (z 1 + X, pt)) ((-1 / (1 + 2 * t)) * r) := funext fun r ↦ by
        simp only [foldHeight, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        rw [show z 0 + r * (t / (1 + 2 * t)) + a pt * (z 1 + r * (-1 / (1 + 2 * t))) = 0 by
          linear_combination hz]
        ring_nf
      have hshift : ContDiff ℝ ∞ fun X ↦ m (z 1 + X, pt) := hm.comp
        ((contDiff_const.add contDiff_id).prodMk contDiff_const)
      rw [e, iteratedDeriv_comp_const_mul (hshift.of_le (WithTop.coe_le_coe.2 le_top)),
        iteratedDeriv_comp_const_add 3 (f := fun X ↦ m (X, pt))]
      simp only [mul_zero, add_zero]
      rw [show (-1 / (1 + 2 * t)) ^ 3 * iteratedDeriv 3 (fun X ↦ m (X, pt)) (z 1) =
          -((1 + 2 * t) * iteratedDeriv 3 (fun X ↦ m (X, pt)) (z 1)) / ((1 + 2 * t) ^ 2) ^ 2 by
        field_simp]
      exact div_pos (neg_pos.2 h3) (pow_pos hu 2)

variable {K K' : Fin 3 → SimplexCategory}

/-- **The conditions on intervals, tilt and curve**: the folded function stays bounded and off
the window over the intervals of the first direction, the curve avoids the span of the last over
those of the second and turns outside its intervals, at turns of the exchange within the span. -/
structure IsFoldModel (G : SolidGrid E K) (a : E → ℝ) (m : ℝ × E → ℝ) : Prop where
  /-- The tilt is smooth. -/
  smooth_tilt : ContDiff ℝ ∞ a
  /-- The curve is smooth. -/
  smooth_curve : ContDiff ℝ ∞ m
  /-- The intervals of the last direction are near zero. -/
  window : ∀ p, -1 ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ 1
  /-- The folded function is bounded on the span of the plane. -/
  bound : ∀ p, ∀ z ∈ G.box p, |foldHeight a m (z, p)| ≤ 400
  /-- Over the intervals of the first direction it avoids the span of the last. -/
  outside : ∀ y p, ∀ z ∈ G.box p, z 0 ∈ G.interval 0 y p → foldHeight a m (z, p) ∉ G.span 2 p
  /-- Over those of the second the curve avoids it. -/
  rows : ∀ y p, ∀ x ∈ G.span 1 p, x ∈ G.interval 1 y p → m (x, p) ∉ G.span 2 p
  /-- The curve turns outside the intervals of the last direction. -/
  turns : ∀ y p, ∀ x ∈ G.span 1 p, deriv (fun X ↦ m (X, p)) x = 0 → m (x, p) ∉ G.interval 2 y p
  /-- Its turns in the span are those of the exchange. -/
  exchange : ∀ p, ∀ x ∈ G.span 1 p, deriv (fun X ↦ m (X, p)) x = 0 → m (x, p) ∈ G.span 2 p →
    IsExchangeTurn (a p) (fun X ↦ m (X, p)) x

namespace IsFoldModel

variable {G : SolidGrid E K}

/-- A critical point of the folded function lies on the fold over a turn. -/
theorem critical_iff (h : IsFoldModel G a m) (z : Fin 2 → ℝ) (p : E) :
    (∀ r, fderiv ℝ (foldHeight a m) (z, p) (Pi.single r 1, 0) = 0) ↔
      z 0 + a p * z 1 = 0 ∧ deriv (fun X ↦ m (X, p)) (z 1) = 0 := by
  simp only [fderiv_foldHeight h.smooth_tilt h.smooth_curve, Fin.forall_fin_two]
  simp
  intro e
  simp [e]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On the fold the folded function is the curve. -/
theorem foldHeight_of_fold {z : Fin 2 → ℝ} {p : E} (hz : z 0 + a p * z 1 = 0) :
    foldHeight a m (z, p) = m (z 1, p) := by
  simp [foldHeight, hz]

/-- **The folded function gives models.** -/
theorem isSolidModel (h : IsFoldModel G a m) : IsSolidModel G (foldHeight a m) where
  smooth := contDiff_foldHeight h.smooth_tilt h.smooth_curve
  bound := h.bound
  window := h.window
  first_plane := h.outside
  second_plane y p z hz hy hd := by
    have e : z 0 + a p * z 1 = 0 := by
      simpa [fderiv_foldHeight h.smooth_tilt h.smooth_curve] using hd
    rw [foldHeight_of_fold e]
    exact h.rows y p _ (hz 1) hy
  critical y p z hz hd := by
    obtain ⟨e, ht⟩ := (h.critical_iff z p).1 hd
    rw [foldHeight_of_fold e]
    exact h.turns y p _ (hz 1) ht

/-- **They are allowed** where the Morse points and births of the exchange are. -/
theorem allowed (h : IsFoldModel G a m) {Z : Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsFolds) :
    τ.Allowed G (foldHeight a m) :=
  hτ h.isSolidModel fun p z hz hd hs ↦ by
    obtain ⟨e, ht⟩ := (h.critical_iff z p).1 hd
    rw [foldHeight_of_fold e] at hs
    exact (h.exchange p _ (hz 1) ht hs).hasExchangeForm_or_hasExchangeFold h.smooth_tilt
      h.smooth_curve e

end IsFoldModel

end TangleGeneral.Values

end
