/-
The circles of the dots of a plumbing.
-/
import Canon.Trisection.Proofs.Evaluation.PlumbingSqueeze
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The circles of the dots

At a handle the circle of a dot goes round the strands below the level: on its arc of smaller
second coordinate it is at the level, on the other below them all.  As the strength of the squeeze
grows it shrinks and moves off the first axis.

## Main definitions

* `HandleCalculus.PlumbingCharts.dot`: the circle at a handle and a strength.

## Main results

* `HandleCalculus.IsPlumbed.squeeze_ne_dot`: it is disjoint from the squeezed link.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Real

namespace HandleCalculus

/-- The offset of the circle of a dot along the first axis. -/
def dotOffset (θ : ℝ) : ℝ := Real.sin θ * (1 + 2 * Real.cos θ ^ 2)

/-- The offset is at most three halves. -/
theorem abs_dotOffset_le (θ : ℝ) : |dotOffset θ| ≤ 3 / 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  have hs := Real.sin_le_one θ
  have hs' := Real.neg_one_le_sin θ
  rw [dotOffset, abs_le]
  constructor <;>
    nlinarith [mul_nonneg (sq_nonneg (Real.sin θ - 7 / 10))
      (show 0 ≤ Real.sin θ + 14 / 10 by linarith), mul_nonneg (sq_nonneg (Real.sin θ + 7 / 10))
      (show 0 ≤ 14 / 10 - Real.sin θ by linarith)]

/-- Where the circle changes its height it is at the sides of the unit square or beyond. -/
theorem one_le_abs_dotOffset {θ : ℝ} (h : |Real.cos θ| ≤ 1 / 2) : 1 ≤ |dotOffset θ| := by
  have hc : Real.cos θ ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ)]
  have h1 : 1 ≤ dotOffset θ ^ 2 := by
    rw [dotOffset, mul_pow, Real.sin_sq]
    nlinarith [sq_nonneg (Real.cos θ), mul_nonneg (sq_nonneg (Real.cos θ)) (sub_nonneg.2 hc)]
  exact (one_le_sq_iff_one_le_abs _).1 h1

/-- The coordinates of the circle of a dot at the strength `u`. -/
def dotShape (u t : ℝ) : ℝ × ℝ :=
  ((1 - u) * dotOffset (2 * π * t), (1 - u) * (3 / 2 * u + Real.cos (2 * π * t) / 8))

/-- The coordinates are smooth, jointly in the strength. -/
theorem contDiff_dotShape : ContDiff ℝ ∞ (uncurry dotShape) := by
  refine ContDiff.prodMk ?_ ?_
  · simp only [dotOffset]
    fun_prop
  · fun_prop

/-- The circle lies in the middle strip of the square. -/
theorem dotShape_mem {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (t : ℝ) :
    |(dotShape u t).1| ≤ 3 / 2 ∧ |(dotShape u t).2| ≤ 1 := by
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * π * t))
  constructor
  · rw [dotShape, abs_mul, abs_of_pos (sub_pos.2 hu.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hu.1)).trans (abs_dotOffset_le _)
  · rw [dotShape, abs_le]
    constructor <;> nlinarith [hu.1, hu.2, sq_nonneg (u - 1 / 2)]

/-- The coordinates trace an embedded circle. -/
theorem dotShape_eq_imp {u : ℝ} (hu : u ≠ 1) {s t : ℝ} (h : dotShape u s = dotShape u t) :
    ∃ k : ℤ, t = s + k := by
  have hu' : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
    have := mul_left_cancel₀ hu' h2
    linarith
  have h1' := mul_left_cancel₀ hu' h1
  rw [dotOffset, dotOffset, hc] at h1'
  have hsin := mul_right_cancel₀ (by positivity) h1'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsin)
  exact ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩

/-- The circle of coordinates is immersed. -/
theorem deriv_dotShape {u : ℝ} (hu : u ≠ 1) (t : ℝ) : deriv (dotShape u) t ≠ 0 := by
  have hθ : HasDerivAt (fun s => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h1 : HasDerivAt (fun s => (dotShape u s).1) _ t :=
    (hθ.sin.mul (((hθ.cos.pow 2).const_mul 2).const_add 1)).const_mul (1 - u)
  have h2 : HasDerivAt (fun s => (dotShape u s).2) _ t :=
    ((hθ.cos.div_const 8).const_add (3 / 2 * u)).const_mul (1 - u)
  intro h0
  have e := (h1.prodMk h2).deriv.symm.trans h0
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
  have hu' : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have hsin : Real.sin (2 * π * t) = 0 := by
    simpa [hu', Real.pi_ne_zero] using e1
  have hc : Real.cos (2 * π * t) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]
  simp [hsin, hc, hu'] at e0
  rcases e0 with h | h <;> nlinarith

/-- The height of the circle of a dot at the level `c` of depth `D`. -/
def dotHeight (c D θ : ℝ) : ℝ := c - D * Real.smoothTransition (Real.cos θ + 1 / 2)

namespace PlumbingCharts

variable {n : ℕ} (P : PlumbingCharts n)

/-- The circle of a dot at the handle `i` and the strength `u`. -/
def dot (u : ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(P.map i (dotShape u t)).1, (P.map i (dotShape u t)).2,
    dotHeight (P.level i) (P.depth i) (2 * π * t)]

/-- The circle is smooth, jointly in the strength. -/
theorem contDiff_dot (i : Fin n) : ContDiff ℝ ∞ (uncurry fun u => P.dot u i) := by
  have h := (P.contDiff_map i).comp contDiff_dotShape
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact h.fst
  · exact h.snd
  · exact contDiff_const.sub (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The circle has period one. -/
theorem periodic_dot (u : ℝ) (i : Fin n) : Periodic (P.dot u i) 1 := fun t => by
  simp [dot, dotShape, dotOffset, dotHeight, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The circle lies over the square of its handle. -/
theorem dot_mem_over {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    P.dot u i t ∈ P.over i 2 := by
  refine ⟨dotShape u t, mem_closedSquare_iff.2 ?_, by simp [dot]⟩
  exact ⟨(dotShape_mem hu t).1.trans (by norm_num), (dotShape_mem hu t).2.trans (by norm_num)⟩

/-- The circle is embedded. -/
theorem dot_eq_imp {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {i j : Fin n} {s t : ℝ}
    (h : P.dot u i s = P.dot u j t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  obtain rfl : i = j := by
    by_contra hne
    have hj := P.dot_mem_over hu j t
    rw [← h] at hj
    exact disjoint_left.1 (P.disjoint hne) (P.dot_mem_over hu i s) hj
  refine ⟨rfl, dotShape_eq_imp hu.2.ne (P.injOn_map i ?_ ?_ ?_)⟩
  · exact closedSquare_subset (r := 2) (by norm_num) (mem_closedSquare_iff.2
      ⟨(dotShape_mem hu s).1.trans (by norm_num), (dotShape_mem hu s).2.trans (by norm_num)⟩)
  · exact closedSquare_subset (r := 2) (by norm_num) (mem_closedSquare_iff.2
      ⟨(dotShape_mem hu t).1.trans (by norm_num), (dotShape_mem hu t).2.trans (by norm_num)⟩)
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    exact Prod.ext (by simpa [dot] using h0) (by simpa [dot] using h1)

/-- The shadow of the circle is immersed. -/
theorem deriv_dot {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    deriv (fun s => (P.dot u i s 0, P.dot u i s 1)) t ≠ 0 := by
  have hd : HasDerivAt (dotShape u) (deriv (dotShape u) t) t :=
    (((contDiff_dotShape.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)) t).hasDerivAt
  have he : (fun s => (P.dot u i s 0, P.dot u i s 1)) = P.map i ∘ dotShape u := by
    funext s
    simp [dot]
  rw [he, (((P.contDiff_map i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).deriv]
  intro h0
  exact deriv_dotShape hu.2.ne t ((injective_iff_map_eq_zero _).1 (P.injective_fderiv_map i
    (closedSquare_subset (r := 2) (by norm_num) (mem_closedSquare_iff.2
      ⟨(dotShape_mem hu t).1.trans (by norm_num), (dotShape_mem hu t).2.trans (by norm_num)⟩)))
    _ h0)

end PlumbingCharts

namespace IsPlumbed

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} (h : IsPlumbed P M)
include h

/-- The circles of the dots miss the squeezed link. -/
theorem squeeze_ne_dot {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (j : Fin M.numComponents) (s : ℝ)
    (i : Fin n) (t : ℝ) : P.squeeze u (M.curve j s) ≠ P.dot u i t := by
  intro he
  have hmem := P.dot_mem_over hu i t
  rw [← he] at hmem
  have hi : M.curve j s ∈ P.over i 2 := by
    by_contra hc
    by_cases hy : ∃ i', M.curve j s ∈ P.over i' 2
    · obtain ⟨i', hy⟩ := hy
      exact disjoint_left.1 (P.disjoint fun e : i = i' => hc (e ▸ hy)) hmem
        (P.squeeze_mem_over hu hy)
    · rw [P.squeeze_of_notMem u (not_exists.1 hy)] at hmem
      exact hc hmem
  have hz : M.curve j s 2 = dotHeight (P.level i) (P.depth i) (2 * π * t) := by
    rw [← P.squeeze_height u, he]
    simp [PlumbingCharts.dot]
  have hT := Real.smoothTransition.nonneg (Real.cos (2 * π * t) + 1 / 2)
  have hlow : M.curve j s 2 < P.level i :=
    lt_of_le_of_ne (hz ▸ sub_le_self _ (mul_nonneg (P.depth_pos i).le hT)) (h.level_ne i j s hi)
  obtain ⟨hq, -⟩ := P.coord_mem (by norm_num) hi
  set z := P.coord i (M.curve j s)
  have e : P.map i (squareSqueeze u false z) = P.map i (dotShape u t) := by
    have e' := P.squeeze_of_over u hi
    rw [decide_eq_false hlow.asymm, he] at e'
    exact e'.symm.trans (by simp [PlumbingCharts.dot])
  have e2 : squareSqueeze u false z = dotShape u t :=
    P.injOn_map i (PlumbingCharts.closedSquare_subset (by norm_num)
      (PlumbingCharts.squareSqueeze_mem hu false hq))
      (PlumbingCharts.closedSquare_subset (r := 2) (by norm_num)
        (PlumbingCharts.mem_closedSquare_iff.2 ⟨(dotShape_mem hu t).1.trans (by norm_num),
          (dotShape_mem hu t).2.trans (by norm_num)⟩)) e
  have hy : z.2 = (dotShape u t).2 := by rw [← e2]; rfl
  have hx := h.below_strip i j s hi hlow (hy ▸ (dotShape_mem hu t).2)
  rw [squareSqueeze_of_abs_le u false (hx.le.trans (by norm_num))
    ((hy ▸ (dotShape_mem hu t).2).trans (by norm_num))] at e2
  have hf : z.1 = dotOffset (2 * π * t) :=
    mul_left_cancel₀ (sub_pos.2 hu.2).ne' (congrArg Prod.fst e2)
  have hcos : 1 / 2 < |Real.cos (2 * π * t)| := by
    by_contra hc
    exact absurd (one_le_abs_dotOffset (not_lt.1 hc)) (not_le.2 (hf ▸ hx))
  have hdep := h.depth_lt i j s hi hlow
  rw [hz, dotHeight] at hdep hlow
  rcases lt_abs.1 hcos with hc | hc
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one] at hdep
    exact lt_irrefl _ hdep
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero] at hlow
    exact lt_irrefl _ hlow

end IsPlumbed

end HandleCalculus
