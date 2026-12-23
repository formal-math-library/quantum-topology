/-
Geometric braids as tangles in a box, and their framings by angles.
-/
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Published3.Braid.SmoothIsotopy
import Canon.Tangle.Framed

/-!
# Geometric braids as tangles

When points move in an open rectangle without meeting, their graphs over the time are the strands of
a geometric braid.  If the points start and end on the real line, this braid is a tangle in the box
over the rectangle, which consists of arcs whose tangent vectors are never horizontal.  A framing of
such a braid can be given by horizontal vectors, that is, by one angle at each point of a strand.

## Main definitions

* `Published3.IsSmoothBraid.tangle`: the oriented tangle of a geometric braid.
* `Published3.IsSmoothBraid.framedTangle`: the same tangle with a horizontal framing.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Published3.IsSmoothBraid

/-- The graph of a moving point over the time, in a box of height `H`: at the time `t` the point is
at the height `H t`. -/
def strandCurve (H : ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((γ t).re, (γ t).im, H * t)

/-- The strand of a smoothly moving point is smooth. -/
theorem strandCurve_contDiff (H : ℝ) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (strandCurve H γ) :=
  (Complex.reCLM.contDiff.comp hγ).prodMk
    ((Complex.imCLM.contDiff.comp hγ).prodMk (contDiff_const.mul contDiff_id))

/-- The vertical velocity of a strand, run upwards or downwards, does not vanish. -/
theorem strandCurve_deriv_ne_zero {H : ℝ} (hH : H ≠ 0) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (up : Bool) (t : ℝ) : (deriv (TangleB.Curve.directed up (strandCurve H γ)) t).2.2 ≠ 0 := by
  have h : ∀ t, (deriv (strandCurve H γ) t).2.2 = H := by
    intro t
    have h1 := ((strandCurve_contDiff H hγ).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => H * t) (deriv (strandCurve H γ) t).2.2 t := h1.snd.snd
    exact h2.unique (by simpa using (hasDerivAt_id t).const_mul H)
  cases up
  · have h1 : TangleB.Curve.directed false (strandCurve H γ) =
      fun t => strandCurve H γ (1 - t) := rfl
    rw [h1, deriv_comp_const_sub]
    exact neg_ne_zero.2 ((h _).trans_ne hH)
  · exact (h t).trans_ne hH

/-- The horizontal vector of an angle that is a multiple of the full turn. -/
theorem frame_eq {θ : ℝ} (h : Real.cos θ = 1) :
    (Real.sin θ, -Real.cos θ, (0 : ℝ)) = (0, -1, 0) := by
  rw [Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h), h]

variable {n : ℕ} {W H : ℝ} {P Q : Fin n → ℝ} {γ : Fin n → ℝ → ℂ}

/-- The ends of the strands lie on the end lines of the box. -/
theorem strandCurve_mem_endLines
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    (i : Fin n) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    strandCurve H (γ i) t ∈ TangleB.endLines W H := by
  have h1 := h.mem t (by rcases ht with rfl | rfl <;> simp) i
  refine ⟨h1.1.1, h1.1.2, ?_, ht.imp ?_ ?_⟩
  · rcases ht with rfl | rfl
    · simp [strandCurve, h.apply_zero]
    · simp [strandCurve, h.apply_one]
  · rintro rfl
    simp [strandCurve]
  · rintro rfl
    simp [strandCurve]

/-- The **oriented tangle of a geometric braid**.  The braid is given by points `γ i` that move in
the open rectangle `(0, W) × (-1, 1)`, from places `P i` to places `Q i` of the real line.  The
tangle lies in the box of width `W` and height `H`, has no closed components, and its `i`-th arc is
the graph of `γ i` over the time, directed downwards if `down i` holds and upwards otherwise.

See more: paris-braid-groups-artin p.4
Convention: the paths are smooth, stay in the rectangle and end on the real line, but the top ends need not lie over the bottom ends; the box has the height `H` in place of `1`, and the strands are oriented. -/
def tangle (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    (down : Fin n → Bool) : TangleB n 0 where
  width := W
  height := H
  width_pos := hW
  height_pos := hH
  arc i := TangleB.Curve.directed (!down i) (strandCurve H (γ i))
  circle j := j.elim0
  arc_contDiff i := TangleB.Curve.directed_contDiff _ (strandCurve_contDiff H (h.contDiff i))
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h0 :=
    strandCurve_deriv_ne_zero hH.ne' (h.contDiff i) (!down i) t (congrArg (fun p => p.2.2) h0)
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' e := by
    have hz : (if !down i then t else 1 - t) = if !down i' then t' else 1 - t' :=
      mul_left_cancel₀ hH.ne' (congrArg (fun p => p.2.2) e)
    obtain rfl : i = i' := by
      refine h.injective _ (TangleB.Curve.directed_param_mem (!down i) ht) (Complex.ext ?_ ?_)
      · exact (congrArg Prod.fst e).trans (congrArg (fun t => (γ i' t).re) hz.symm)
      · exact (congrArg (fun p => p.2.1) e).trans (congrArg (fun t => (γ i' t).im) hz.symm)
    exact ⟨rfl, TangleB.Curve.directed_param_injective _ hz⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i t ht := by
    have ht' := TangleB.Curve.directed_param_mem_Ioo (!down i) ht
    have h1 := h.mem _ (Ioo_subset_Icc_self ht') i
    exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2, mul_pos hH ht'.1, mul_lt_of_lt_one_right hH ht'.2⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := by
    rw [TangleB.Curve.directed_zero]
    exact h.strandCurve_mem_endLines i (by cases down i <;> simp)
  arc_one_mem i := by
    rw [TangleB.Curve.directed_one]
    exact h.strandCurve_mem_endLines i (by cases down i <;> simp)

/-- The **framed tangle of a geometric braid** whose framing is horizontal: at the time `t` the
framing vector of the `i`-th strand is the vector `(0, -1, 0)` turned through the angle `θ i t`,
anticlockwise as seen from above.  At both ends of a strand the angle is a multiple of the full
turn.

See more: standard textbooks
Convention: the framing is given by angles `θ i` that are smooth functions of the time; it is the blackboard framing where the angle is zero. -/
def framedTangle (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    {θ : Fin n → ℝ → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hθ₀ : ∀ i, Real.cos (θ i 0) = 1) (hθ₁ : ∀ i, Real.cos (θ i 1) = 1)
    (down : Fin n → Bool) : FramedTangleB n 0 where
  toTangleB := h.tangle hW hH down
  arcFrame i := TangleB.Curve.directed (!down i) fun t => (Real.sin (θ i t), -Real.cos (θ i t), 0)
  circleFrame j := j.elim0
  arcFrame_not_tangent i t _ c e := by
    have hc : c = 0 := (mul_eq_zero.1 (congrArg (fun p => p.2.2) e).symm).resolve_right
      (strandCurve_deriv_ne_zero hH.ne' (h.contDiff i) (!down i) t)
    rw [hc, zero_smul] at e
    have h1 := Real.sin_sq_add_cos_sq (θ i (if !down i then t else 1 - t))
    have h2 : Real.sin (θ i (if !down i then t else 1 - t)) = 0 := congrArg Prod.fst e
    have h3 : -Real.cos (θ i (if !down i then t else 1 - t)) = 0 := congrArg (fun p => p.2.1) e
    rw [h2, neg_eq_zero.1 h3] at h1
    norm_num at h1
  arcFrame_zero i := by
    rw [TangleB.Curve.directed_zero]
    cases down i
    · exact frame_eq (hθ₀ i)
    · exact frame_eq (hθ₁ i)
  arcFrame_one i := by
    rw [TangleB.Curve.directed_one]
    cases down i
    · exact frame_eq (hθ₁ i)
    · exact frame_eq (hθ₀ i)
  arcFrame_contDiff i := TangleB.Curve.directed_contDiff _ ((Real.contDiff_sin.comp (hθ i)).prodMk
    ((Real.contDiff_cos.comp (hθ i)).neg.prodMk contDiff_const))
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

end Published3.IsSmoothBraid
