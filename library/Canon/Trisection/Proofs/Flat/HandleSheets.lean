/-
The two sheets of a handle seen from above.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleModel

/-!
# The two sheets of a handle

In the coordinates `(x, w, h)` of a handle, with `y = h + w ^ 2`, leave out of the handle the part
over the rectangle `|x| ≤ 5 / 8`, `1 / 16 ≤ y ≤ 1`.  What is shown from above is the plane
`h = 0` and, over the middle strip, the upper half of the arch.  Neither sheet is vertical, and
two of their points lie over one another only over the unit square `|w| < 1 / 4`, `|x| ≤ 5 / 8`,
one in the plane and one on the arch.

## Main definitions

* `HandleCalculus.Flat.IsShown`: the points of the handle shown from above.

## Main results

* `HandleCalculus.Flat.IsShown.eq_or_over`: the points over one another.
* `HandleCalculus.Flat.IsShown.exists_deriv_neg`: the sheets are not vertical.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace HandleCalculus.Flat

open Canon.SurgeryDiagram

/-- A point of the handle outside the part over the rectangle about the lower half of the hole. -/
def IsShown (q : ℝ × ℝ × ℝ) : Prop :=
  bump q.1 q.2.1 q.2.2 = q.2.2 ∧
    ¬(|q.1| ≤ 5 / 8 ∧ q.2.2 + q.2.1 ^ 2 ∈ Icc (1 / 16 : ℝ) 1)

/-- Off the support of the bump the handle is the plane. -/
theorem height_eq_zero_of_le_holeDist {x w h : ℝ} (e : bump x w h = h)
    (hd : 3 / 8 ≤ holeDist x (h + w ^ 2)) : h = 0 := by
  rw [← e, bump, weight_eq_one hd]
  ring

/-- A point of the handle off the plane is near the hole. -/
theorem abs_lt_of_height_ne_zero {x w h : ℝ} (e : bump x w h = h) (h0 : h ≠ 0) :
    |x| < 5 / 8 :=
  (holeDist_le_imp (not_le.1 fun hd => h0 (height_eq_zero_of_le_holeDist e hd)).le).1

/-- Above the hole the potential grows. -/
theorem eq_of_potential_eq {x a b : ℝ} (ha : 1 < a) (hb : 1 < b) (h0 : 0 ≤ potential x a)
    (h : potential x a = potential x b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (h ▸ h0) h.symm (le_of_not_ge hab)).symm
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  have hd : holeDist x a < holeDist x b := by unfold holeDist; nlinarith
  have hb' : 0 < weight (holeDist x b) :=
    weight_pos ((potential_nonneg_iff.1 h0).2.trans_lt hd)
  have hm := monotone_weight hd.le
  simp only [potential] at h
  nlinarith

namespace IsShown

variable {q q' : ℝ × ℝ × ℝ}

/-- A shown point over the middle strip is on the ground near the strand or on the arch. -/
theorem ground_or_arch (hq : IsShown q) (hx : |q.1| ≤ 5 / 8) :
    (q.2.2 = 0 ∧ q.2.2 + q.2.1 ^ 2 < 1 / 16) ∨ 1 < q.2.2 + q.2.1 ^ 2 := by
  refine (lt_or_ge (q.2.2 + q.2.1 ^ 2) (1 / 16)).imp (fun hy => ⟨?_, hy⟩) fun hy => ?_
  · refine height_eq_zero_of_le_holeDist hq.1 ?_
    unfold holeDist
    nlinarith [sq_nonneg q.1]
  · exact not_le.1 fun h => hq.2 ⟨hx, hy, h⟩

/-- A shown point off the plane is on the arch over the middle strip. -/
theorem arch_of_ne_zero (hq : IsShown q) (h0 : q.2.2 ≠ 0) :
    |q.1| < 5 / 8 ∧ 1 < q.2.2 + q.2.1 ^ 2 :=
  have hx := abs_lt_of_height_ne_zero hq.1 h0
  ⟨hx, (hq.ground_or_arch hx.le).resolve_left fun h => h0 h.1⟩

/-- Over the square of half side two no shown point is between the two levels. -/
theorem eq_zero_or_high (hq : IsShown q) (hw : |q.2.1| ≤ 1 / 2) :
    q.2.2 = 0 ∨ (3 / 4 < q.2.2 ∧ |q.1| < 5 / 8) := by
  refine (eq_or_ne q.2.2 0).imp_right fun h => ?_
  obtain ⟨hx, hy⟩ := hq.arch_of_ne_zero h
  exact ⟨by nlinarith [sq_abs q.2.1, abs_nonneg q.2.1], hx⟩

/-- Below, the middle strip of the square holds only the strand under the arch. -/
theorem abs_lt_quarter (hq : IsShown q) (hw : |q.2.1| ≤ 1 / 2) (h0 : q.2.2 = 0)
    (hx : |q.1| ≤ 5 / 8) : |q.2.1| < 1 / 4 := by
  rcases hq.ground_or_arch hx with ⟨-, hy⟩ | hy
  · rw [h0, zero_add] at hy
    exact abs_lt_of_sq_lt_sq (hy.trans_le (by norm_num)) (by norm_num)
  · rw [h0, zero_add] at hy
    nlinarith [sq_abs q.2.1, abs_nonneg q.2.1]

/-- Two shown points over one another are one point, or one is on the ground under the arch and
the other one on the arch. -/
theorem eq_or_over (hq : IsShown q) (hq' : IsShown q') (hx : q.1 = q'.1)
    (hw : q.2.1 = q'.2.1) :
    q = q' ∨ (|q.1| ≤ 5 / 8 ∧ |q.2.1| < 1 / 4 ∧
      ((q.2.2 = 0 ∧ 15 / 16 < q'.2.2) ∨ (q'.2.2 = 0 ∧ 15 / 16 < q.2.2))) := by
  rcases eq_or_ne q.2.2 q'.2.2 with h | h
  · exact .inl (Prod.ext hx (Prod.ext hw h))
  right
  wlog h0 : q'.2.2 ≠ 0 generalizing q q'
  · rw [not_not] at h0
    obtain ⟨h1, h2, h3⟩ := this hq' hq hx.symm hw.symm h.symm (fun e => h (e.trans h0.symm))
    exact ⟨hx ▸ h1, hw ▸ h2, h3.symm⟩
  obtain ⟨hx', hy'⟩ := hq'.arch_of_ne_zero h0
  rw [← hx] at hx'
  rcases hq.ground_or_arch hx'.le with ⟨hg, hy⟩ | hy
  · rw [hg, zero_add] at hy
    exact ⟨hx'.le, abs_lt_of_sq_lt_sq (hy.trans_le (by norm_num)) (by norm_num),
      .inl ⟨hg, by rw [← hw] at hy'; linarith⟩⟩
  · have e := bump_eq_iff.1 hq.1
    have e' := bump_eq_iff.1 hq'.1
    rw [← hx, ← hw] at e'
    rw [← hw] at hy'
    have := eq_of_potential_eq hy hy' (e ▸ sq_nonneg _) (e.symm.trans e')
    exact absurd (by linarith) h

/-- The sheets are not vertical: upwards along a vertical line the function decreases. -/
theorem exists_deriv_neg (hq : IsShown q) :
    ∃ d < 0, HasDerivAt (fun h => bump q.1 q.2.1 h - h) d q.2.2 := by
  obtain ⟨x, w, h⟩ := q
  obtain ⟨e, hns⟩ := hq
  dsimp only at e hns ⊢
  rcases lt_or_ge (3 / 8) (holeDist x (h + w ^ 2)) with hd | hd
  · -- off the support
    refine ⟨-1, by norm_num, ((hasDerivAt_id' h).fun_neg).congr_of_eventuallyEq ?_⟩
    have hc : Continuous fun h' => holeDist x (h' + w ^ 2) := by unfold holeDist; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hd)] with h' hh
    rw [bump, weight_eq_one hh.le]
    ring
  · -- on the arch
    obtain ⟨hx, hy'⟩ := holeDist_le_imp hd
    have hy : 1 < h + w ^ 2 :=
      not_le.1 fun h1 => hns ⟨hx.le, by linarith [(abs_lt.1 hy').1], h1⟩
    have hpos : 0 ≤ potential x (h + w ^ 2) := bump_eq_iff.1 e ▸ sq_nonneg w
    set y := h + w ^ 2 with hy_def
    set ρ := holeDist x y with hρ
    have hyd : HasDerivAt (fun h' : ℝ => h' + w ^ 2) 1 h := (hasDerivAt_id' h).add_const _
    have hρd : HasDerivAt (fun h' : ℝ => holeDist x (h' + w ^ 2)) (2 * (y - 1)) h :=
      ((((hyd.sub_const 1).fun_pow 2).const_add (x ^ 2)).congr_deriv (by rw [hy_def]; ring))
    have hw' : HasDerivAt weight (deriv weight ρ) ρ :=
      (contDiff_weight.differentiable (by simp) ρ).hasDerivAt
    have hfull := ((hyd.fun_mul ((hw'.comp h hρd).const_sub 1)).const_mul
      (sideCutoff w)).fun_sub (hasDerivAt_id' h)
    refine ⟨_, ?_, hfull⟩
    have hS0 : 0 ≤ sideCutoff w := Real.smoothTransition.nonneg _
    have hS1 : sideCutoff w ≤ 1 := Real.smoothTransition.le_one _
    have hder := monotone_weight.deriv_nonneg (x := ρ)
    have hge := weight_rim ▸ monotone_weight (potential_nonneg_iff.1 hpos).2
    rw [← hρ] at hge
    simp only [Function.comp_apply, ← hy_def, ← hρ, one_mul]
    rcases hge.eq_or_lt with h0 | h0
    · have := weight_eq_zero_iff.1 h0.symm
      rw [this, hasDerivAt_weight_rim.deriv, weight_rim, sub_zero]
      rcases hS0.eq_or_lt with hS | hS
      · rw [← hS, zero_mul]; norm_num
      · nlinarith [mul_pos hS (mul_pos (show 0 < y by linarith) (show 0 < y - 1 by linarith))]
    · have := mul_le_of_le_one_left (sub_nonneg.2 (weight_le_one ρ)) hS1
      nlinarith [mul_nonneg hS0 (mul_nonneg (show 0 ≤ y by linarith)
        (mul_nonneg hder (show 0 ≤ y - 1 by linarith)))]

end IsShown

end HandleCalculus.Flat

end
