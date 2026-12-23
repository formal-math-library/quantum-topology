import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Paths across the left half plane

A path in the closed left half plane between two points of the imaginary axis, which meets none
of its translates by `2π i`, has ends less than `2π` apart. Otherwise the difference of two of its
points less `2π i` would wind around the origin along the boundary of the square of parameters,
although it has no zero in the square.
-/

noncomputable section

open Complex Set
open scoped Real

namespace Canon.Skein

/-- Along a segment on which `f` is in a closed half plane bounded by the imaginary axis, the
imaginary part of a logarithm of `f` changes as the argument in that half plane does. -/
lemma im_log_sub_eq_arg_sub {f θ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hθ : ContinuousOn θ (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Icc a b, exp (θ t) = f t) {c : ℂ}
    (hc : ∀ t ∈ Icc a b, c * f t ∈ slitPlane) :
    (θ b).im - (θ a).im = (c * f b).arg - (c * f a).arg := by
  have hc0 : c ≠ 0 := fun h0 => slitPlane_ne_zero (hc a (left_mem_Icc.2 hab)) (by simp [h0])
  have key := eqOn_of_isPreconnected isPreconnected_Icc (θ := θ)
    (η := fun t => log (c * f t) + (θ a - log (c * f a))) hθ
    (((continuousOn_const.mul hf).clog hc).add continuousOn_const)
    (fun t ht => by
      rw [exp_add, exp_sub, exp_log (slitPlane_ne_zero (hc t ht)),
        exp_log (slitPlane_ne_zero (hc a (left_mem_Icc.2 hab))), h t ht,
        h a (left_mem_Icc.2 hab)]
      have := slitPlane_ne_zero (hc a (left_mem_Icc.2 hab))
      field_simp [right_ne_zero_of_mul this])
    (left_mem_Icc.2 hab) (by ring)
  rw [key (right_mem_Icc.2 hab)]
  simp [log_im]
  ring

/-- The ends of such a path do not lie `2π` or more apart in the upward direction. -/
lemma not_two_pi_le_im_sub {R : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b)) (hre : ∀ t ∈ Icc a b, (R t).re ≤ 0) (ha : (R a).re = 0)
    (hb : (R b).re = 0) (hne : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, R u - R v ≠ 2 * π * I) :
    ¬2 * π ≤ (R b).im - (R a).im := by
  intro hle
  let F : ℝ × ℝ → ℂ := fun p => R p.1 - R p.2 - 2 * π * I
  have hF : ContinuousOn F (Icc a b ×ˢ Icc a b) :=
    ((hR.comp continuousOn_fst fun p hp => hp.1).sub
      (hR.comp continuousOn_snd fun p hp => hp.2)).sub continuousOn_const
  have h0 : ∀ p ∈ Icc a b ×ˢ Icc a b, F p ≠ 0 := fun p hp =>
    sub_ne_zero.2 (hne _ hp.1 _ hp.2)
  obtain ⟨θ, hθ, he⟩ := hasLogOn_of_convex ((convex_Icc a b).prod (convex_Icc a b)) hF h0
  have hma : a ∈ Icc a b := left_mem_Icc.2 hab
  have hmb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hlt : 2 * π < (R b).im - (R a).im := lt_of_le_of_ne hle fun h => hne b hmb a hma
    (Complex.ext (by simp [ha, hb]) (by simp [h]))
  -- a point of the closed right half plane other than the origin is in the slit plane
  have hs : ∀ z : ℂ, z ≠ 0 → 0 ≤ z.re → z ∈ slitPlane := fun z hz h => by
    rcases h.eq_or_lt with h' | h'
    · exact .inr fun him => hz (Complex.ext h'.symm him)
    · exact .inl h'
  have e1 := im_log_sub_eq_arg_sub hab (θ := fun u => θ (u, a)) (f := fun u => F (u, a)) (c := -1)
    (hθ.comp (by fun_prop) fun u hu => ⟨hu, hma⟩) (hF.comp (by fun_prop) fun u hu => ⟨hu, hma⟩)
    (fun u hu => he _ ⟨hu, hma⟩)
    (fun u hu => hs _ (mul_ne_zero (by simp) (h0 _ ⟨hu, hma⟩)) (by simp [F, ha, hre u hu]))
  have e2 := im_log_sub_eq_arg_sub hab (θ := fun v => θ (b, v)) (f := fun v => F (b, v)) (c := 1)
    (hθ.comp (by fun_prop) fun v hv => ⟨hmb, hv⟩) (hF.comp (by fun_prop) fun v hv => ⟨hmb, hv⟩)
    (fun v hv => he _ ⟨hmb, hv⟩)
    (fun v hv => hs _ (mul_ne_zero (by simp) (h0 _ ⟨hmb, hv⟩)) (by simp [F, hb, hre v hv]))
  have e3 := im_log_sub_eq_arg_sub hab (θ := fun v => θ (a, v)) (f := fun v => F (a, v)) (c := 1)
    (hθ.comp (by fun_prop) fun v hv => ⟨hma, hv⟩) (hF.comp (by fun_prop) fun v hv => ⟨hma, hv⟩)
    (fun v hv => he _ ⟨hma, hv⟩)
    (fun v hv => hs _ (mul_ne_zero (by simp) (h0 _ ⟨hma, hv⟩)) (by simp [F, ha, hre v hv]))
  have e4 := im_log_sub_eq_arg_sub hab (θ := fun u => θ (u, b)) (f := fun u => F (u, b)) (c := -1)
    (hθ.comp (by fun_prop) fun u hu => ⟨hu, hmb⟩) (hF.comp (by fun_prop) fun u hu => ⟨hu, hmb⟩)
    (fun u hu => he _ ⟨hu, hmb⟩)
    (fun u hu => hs _ (mul_ne_zero (by simp) (h0 _ ⟨hu, hmb⟩)) (by simp [F, hb, hre u hu]))
  have hF0 : ∀ u v, (R u).re = 0 → (R v).re = 0 →
      F (u, v) = (((R u).im - (R v).im - 2 * π : ℝ) : ℂ) * I := fun u v hu hv =>
    Complex.ext (by simp [F, hu, hv]) (by simp [F])
  have hneg : ∀ x : ℝ, x < 0 → (↑x * I : ℂ).arg = -(π / 2) := fun x hx => by
    rw [arg_eq_neg_pi_div_two_iff]; simpa using hx
  have hpos : ∀ x : ℝ, 0 < x → (↑x * I : ℂ).arg = π / 2 := fun x hx => by
    rw [arg_eq_pi_div_two_iff]; simpa using hx
  have hflip : ∀ x : ℝ, (-1 : ℂ) * (↑x * I) = ↑(-x) * I := fun x => by push_cast; ring
  have hπ := Real.pi_pos
  set A := (R a).im
  set B := (R b).im
  rw [hF0 b a hb ha, hF0 a a ha ha, hflip, hflip, hneg (-(B - A - 2 * π)) (by linarith),
    hpos (-(A - A - 2 * π)) (by linarith)] at e1
  rw [hF0 b b hb hb, hF0 b a hb ha, one_mul, one_mul, hneg (B - B - 2 * π) (by linarith),
    hpos (B - A - 2 * π) (by linarith)] at e2
  rw [hF0 a b ha hb, hF0 a a ha ha, one_mul, one_mul, hneg (A - B - 2 * π) (by linarith),
    hneg (A - A - 2 * π) (by linarith)] at e3
  rw [hF0 b b hb hb, hF0 a b ha hb, hflip, hflip, hpos (-(B - B - 2 * π)) (by linarith),
    hpos (-(A - B - 2 * π)) (by linarith)] at e4
  linarith

/-- The ends on the imaginary axis of a path in the closed left half plane which meets none of its
translates by `2π i` are less than `2π` apart. -/
theorem abs_im_sub_lt_two_pi {R : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b)) (hre : ∀ t ∈ Icc a b, (R t).re ≤ 0) (ha : (R a).re = 0)
    (hb : (R b).re = 0) (hne : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, R u - R v ≠ 2 * π * I) :
    |(R b).im - (R a).im| < 2 * π := by
  have hm : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := not_two_pi_le_im_sub hab hR hre ha hb hne
  have h' := not_two_pi_le_im_sub hab (R := fun t => R (a + b - t))
    (hR.comp (by fun_prop) hm) (fun t ht => hre _ (hm ht)) (by simpa using hb) (by simpa using ha)
    fun u hu v hv => hne _ (hm hu) _ (hm hv)
  simp only [add_sub_cancel_right, add_sub_cancel_left] at h'
  exact abs_lt.2 ⟨by linarith [not_le.1 h'], not_le.1 h⟩

end Canon.Skein

end
