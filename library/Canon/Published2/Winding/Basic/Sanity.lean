import Canon.Export.LinkHom.WindingColour
import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.Winding.Basic
import Canon.Topology.FibersOverCircle.Sanity

/-!
# Tests for changes of angle and winding numbers

Every continuous choice of the angle gives the same change, which is that of a point running round
the circle as often as it likes; it adds up when paths are joined or multiplied, and is a multiple
of `2π` exactly for closed paths. For a loop the winding number is the one of the fundamental group,
and Cauchy's integral. The winding numbers of the arcs of a cycle add up to an integer. A circle winds
once about the points inside it and not at all about those outside. For components of a plane diagram
the winding number is the one used for link homology.
-/

namespace Published2.WindingTests

open Winding
open scoped unitInterval Real

/-- Any continuous choice of the angle gives the change of angle. -/
theorem angleChange_exp_comp (θ : C(I, ℝ)) :
    angleChange (Circle.exp.comp θ) = θ 1 - θ 0 :=
  angleChange_eq_sub θ.continuous fun _ => rfl

/-- A point that runs along the circle from `e ^ (i a)` with constant speed `x` has the change of
angle `x`, however large: two and a half turns count `5π`, and the same path in the clockwise
direction `-5π`. -/
theorem angleChange_rotation (a x : ℝ) :
    angleChange ⟨fun t => Circle.exp (a + x * t), by fun_prop⟩ = x := by
  rw [angleChange_eq_sub (θ := fun t => a + x * t) (by fun_prop) fun _ => rfl]
  simp

/-- A path that stays at one point has no change of angle. -/
theorem angleChange_const (z : Circle) : angleChange (.const I z) = 0 := by
  rw [angleChange_eq_sub (θ := fun _ => Complex.arg z) continuous_const fun _ => Circle.exp_arg z,
    sub_self]

/-- A path in the circle is closed exactly when its change of angle is a multiple of `2π`. -/
theorem closed_iff (γ : C(I, Circle)) : γ 1 = γ 0 ↔ ∃ k : ℤ, angleChange γ = k * (2 * π) := by
  obtain ⟨θ, hθ⟩ := exists_angle γ
  rw [angleChange_eq_sub θ.continuous hθ, ← hθ, ← hθ, Circle.exp_eq_exp]
  exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The change of angle of a product of two paths is the sum. -/
theorem angleChange_mul (γ δ : C(I, Circle)) :
    angleChange (γ * δ) = angleChange γ + angleChange δ := by
  obtain ⟨θ, hθ⟩ := exists_angle γ
  obtain ⟨η, hη⟩ := exists_angle δ
  rw [angleChange_eq_sub θ.continuous hθ, angleChange_eq_sub η.continuous hη,
    angleChange_eq_sub (θ := fun t => θ t + η t) (by fun_prop) fun t => by
      rw [Circle.exp_add, hθ, hη]; rfl]
  ring

/-- The change of angle along two paths run through one after the other is the sum. -/
theorem angleChange_trans {x y z : Circle} (γ : Path x y) (δ : Path y z) :
    angleChange (γ.trans δ) = angleChange γ + angleChange δ := by
  obtain ⟨θ, hθ⟩ := exists_angle γ
  obtain ⟨η, hη⟩ := exists_angle δ
  have hc : Circle.exp (θ 1 - η 0) = 1 := by
    rw [Circle.exp_sub, hθ, hη]
    simp
  let p : Path (θ 0) (θ 1) := ⟨θ, rfl, rfl⟩
  let q : Path (θ 1) (η 1 + (θ 1 - η 0)) :=
    ⟨⟨fun t => η t + (θ 1 - η 0), by fun_prop⟩, by simp, rfl⟩
  rw [angleChange_eq_sub θ.continuous hθ, angleChange_eq_sub η.continuous hη,
    angleChange_eq_sub (p.trans q).continuous fun t => ?_]
  · simp only [Path.source, Path.target]
    ring
  · change Circle.exp (p.trans q t) = γ.trans δ t
    simp only [Path.trans_apply]
    split_ifs
    · exact hθ _
    · exact (Circle.exp_add _ _).trans (by rw [hη, hc, mul_one]; rfl)

/-- The change of angle of a loop is `2π` times the winding number of its class in the fundamental
group of the circle. -/
theorem angleChange_eq_iff_windingNumber {z : Circle} (γ : Path z z) (k : ℤ) :
    angleChange γ = k * (2 * π) ↔
      Circle.windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd k := by
  obtain ⟨θ, hθ⟩ := exists_angle γ
  rw [Circle.windingNumber_eq_iff γ θ hθ, angleChange_eq_sub θ.continuous hθ, sub_eq_iff_eq_add,
    add_comm]

/-- Any continuous logarithm gives the change of the logarithm. -/
theorem logChange_exp_comp (l : C(I, ℂ)) :
    logChange ⟨fun t => ⟨Complex.exp (l t), Complex.exp_ne_zero _⟩, by fun_prop⟩ = l 1 - l 0 :=
  logChange_eq_sub l.continuous fun _ => rfl

/-- The real part of the change of the logarithm is that of the logarithm of the absolute value. -/
theorem re_logChange (γ : C(I, {z : ℂ // z ≠ 0})) :
    (logChange γ).re = Real.log ‖(γ 1 : ℂ)‖ - Real.log ‖(γ 0 : ℂ)‖ := by
  obtain ⟨l, hl⟩ := exists_log γ
  rw [logChange_eq_sub l.continuous hl, ← hl, ← hl, Complex.norm_exp, Complex.norm_exp,
    Real.log_exp, Real.log_exp, Complex.sub_re]

/-- For a path in the unit circle the change of the logarithm is `i` times the change of angle. -/
theorem logChange_of_circle (γ : C(I, Circle)) :
    logChange ⟨fun t => ⟨γ t, (γ t).coe_ne_zero⟩, by fun_prop⟩ = angleChange γ * Complex.I :=
  logChange_circle γ

/-- For a loop in the punctured plane the change of the logarithm is `2πi` times the degree of its
class in the fundamental group. -/
theorem logChange_eq_loopDegree {w : {z : ℂ // z ≠ 0}} (γ : Path w w) :
    logChange γ = 2 * π * Complex.I * (Multiplicative.toAdd (BraidGroup.loopDegree w
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) := by
  obtain ⟨l, hl⟩ := exists_log γ
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (l 1) = Complex.exp (l 0) by rw [hl, hl]; simp)
  have h : l 1 = l 0 + 2 * π * Complex.I * k := by rw [hk]; ring
  rw [BraidGroup.loopDegree_eq_ofAdd_of_exp_lift γ l hl k h, logChange_eq_sub l.continuous hl, h]
  simp

/-- Along a smooth path the change of the logarithm is the integral of `dz / z`. -/
theorem logChange_integral {γ : C(I, {z : ℂ // z ≠ 0})} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (h : ∀ t : I, (γ t : ℂ) = f t) : logChange γ = ∫ t in (0 : ℝ)..1, deriv f t / f t :=
  logChange_eq_integral hf h

/-- For a smooth loop the winding number is Cauchy's integral of `dz / (z - q)`, divided by `2πi`. -/
theorem windingNumber_integral {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (h : ∀ t : I, (γ t : ℂ) = f t) (hγ : γ 0 = γ 1) :
    (windingNumber q γ : ℂ) =
      (∫ t in (0 : ℝ)..1, deriv f t / (f t - q)) / (2 * π * Complex.I) := by
  obtain ⟨l, hl, h1⟩ := exists_log_integral (q := q) hf fun t ht => (h ⟨t, ht⟩).symm.trans_ne
    (γ ⟨t, ht⟩).2
  have hre : (l 1 - l 0).re = 0 := by
    have h0 := congrArg norm ((hl 0).trans (by rw [← h, hγ, h, ← hl 1]))
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h0
    rw [Complex.sub_re, h0, sub_self]
  rw [← h1, windingNumber_eq_of_exp l.continuous fun t => (hl t).trans (by rw [h]),
    eq_div_iff Complex.two_pi_I_ne_zero]
  conv_rhs => rw [← Complex.re_add_im (l 1 - l 0), hre]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- In polar coordinates about `q`, the winding number is the change of any continuous angle,
divided by `2π`. -/
theorem windingNumber_polar {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} {θ : I → ℝ}
    (hθ : Continuous θ) (h : ∀ t, (γ t : ℂ) - q = ‖(γ t : ℂ) - q‖ * Complex.exp (θ t * Complex.I)) :
    windingNumber q γ = (θ 1 - θ 0) / (2 * π) :=
  windingNumber_eq_of_polar hθ h

/-- A quarter of a circle about `q`, run through counterclockwise, has winding number `1 / 4`. -/
theorem windingNumber_quarter {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})}
    (h : ∀ t : I, (γ t : ℂ) = q + Complex.exp ((π / 2 * t : ℝ) * Complex.I)) :
    windingNumber q γ = 1 / 4 := by
  rw [windingNumber_eq_of_polar (θ := fun t : I => π / 2 * t) (by fun_prop) fun t => ?_]
  · have := Real.pi_ne_zero
    simp
    field_simp
    norm_num
  · rw [h, add_sub_cancel_left, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]

/-- A closed path has an integral winding number. -/
theorem windingNumber_closed {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} (h : γ 0 = γ 1) :
    ∃ k : ℤ, windingNumber q γ = k :=
  exists_windingNumber_eq_int h

/-- A path run backwards has the opposite winding number. -/
theorem windingNumber_symm {q : ℂ} {x y : {z : ℂ // z ≠ q}} (γ : Path x y) :
    windingNumber q γ.symm = -windingNumber q γ := by
  obtain ⟨θ, hθ⟩ := exists_polar (γ : C(I, {z : ℂ // z ≠ q}))
  rw [windingNumber_eq_of_polar θ.continuous hθ,
    windingNumber_eq_of_polar (θ := fun t => θ (σ t)) (by fun_prop) fun t => hθ (σ t),
    unitInterval.symm_zero, unitInterval.symm_one, ← neg_div, neg_sub]

/-- The winding numbers of two paths run through one after the other add up. -/
theorem windingNumber_trans {q : ℂ} {x y z : {z : ℂ // z ≠ q}} (γ : Path x y) (δ : Path y z) :
    windingNumber q (γ.trans δ) = windingNumber q γ + windingNumber q δ := by
  have hlog (γ : C(I, {z : ℂ // z ≠ q})) : ∃ l : C(I, ℂ), ∀ t, Complex.exp (l t) = γ t - q :=
    exists_log ⟨fun t => ⟨γ t - q, sub_ne_zero.2 (γ t).2⟩, by fun_prop⟩
  obtain ⟨l, hl⟩ := hlog γ
  obtain ⟨m, hm⟩ := hlog δ
  have hc : Complex.exp (l 1 - m 0) = 1 := by
    rw [Complex.exp_sub, hl, hm]
    simpa using div_self (sub_ne_zero.2 y.2)
  let p : Path (l 0) (l 1) := ⟨l, rfl, rfl⟩
  let p' : Path (l 1) (m 1 + (l 1 - m 0)) := ⟨⟨fun t => m t + (l 1 - m 0), by fun_prop⟩, by simp, rfl⟩
  rw [windingNumber_eq_of_exp l.continuous hl, windingNumber_eq_of_exp m.continuous hm,
    windingNumber_eq_of_exp (p.trans p').continuous fun t => ?_]
  · simp only [Path.source, Path.target, Complex.sub_im, Complex.add_im]
    ring
  · change Complex.exp (p.trans p' t) = γ.trans δ t - q
    simp only [Path.trans_apply]
    split_ifs
    · exact hl _
    · exact (Complex.exp_add _ _).trans (by rw [hm, hc, mul_one]; rfl)

/-- The winding numbers of the arcs of a cycle, with their coefficients, add up to an integer. This
sum is the winding number of the cycle. -/
theorem exists_sum_windingNumber_eq_int {ι : Type*} [Fintype ι] {q : ℂ}
    (γ : ι → C(I, {z : ℂ // z ≠ q})) (n : ι → ℤ)
    (h : ∑ i, n i • (Finsupp.single (γ i 1) (1 : ℤ) - Finsupp.single (γ i 0) 1) = 0) :
    ∃ k : ℤ, ∑ i, n i * windingNumber q (γ i) = k := by
  have key (i : ι) : ∃ m : ℤ, windingNumber q (γ i) =
      (Complex.arg (γ i 1 - q) - Complex.arg (γ i 0 - q)) / (2 * π) + m := by
    obtain ⟨θ, hθ⟩ := exists_polar (γ i)
    have harg (t : I) : ∃ m : ℤ, θ t = Complex.arg (γ i t - q) + m * (2 * π) := by
      have h0 : (‖(γ i t : ℂ) - q‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (γ i t).2))
      have h1 := (hθ t).symm.trans (Complex.norm_mul_exp_arg_mul_I _).symm
      exact Circle.exp_eq_exp.1 (Circle.ext (mul_left_cancel₀ h0 h1))
    obtain ⟨a, ha⟩ := harg 1
    obtain ⟨b, hb⟩ := harg 0
    refine ⟨a - b, ?_⟩
    rw [windingNumber_eq_of_polar θ.continuous hθ, ha, hb]
    have := Real.pi_ne_zero
    push_cast
    field_simp
    ring
  choose m hm using key
  have h0 := congrArg (Finsupp.linearCombination ℤ fun z : {z : ℂ // z ≠ q} =>
    Complex.arg (z - q)) h
  simp only [map_sum, map_zsmul, map_sub, Finsupp.linearCombination_single, one_smul, map_zero,
    zsmul_eq_mul] at h0
  refine ⟨∑ i, n i * m i, ?_⟩
  push_cast
  simp only [hm, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div, h0, zero_div,
    zero_add]

/-- A circle run through `k` times counterclockwise winds `k` times about each point inside. -/
theorem windingNumber_inside {c q : ℂ} {r : ℝ} (k : ℤ) (hq : ‖c - q‖ < r)
    {γ : C(I, {z : ℂ // z ≠ q})}
    (h : ∀ t : I, (γ t : ℂ) = c + r * Complex.exp (2 * π * k * t * Complex.I)) :
    windingNumber q γ = k := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hq
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : ∀ t : I, 1 + (c - q) / r * Complex.exp (-(2 * π * k * t * Complex.I)) ∈
      Complex.slitPlane := fun t => by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    have he : ‖Complex.exp (-(2 * π * k * t * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, he, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_lt_one hr]
    exact hq
  rw [windingNumber_eq_of_exp (l := fun t : I => Real.log r + 2 * π * k * t * Complex.I +
    Complex.log (1 + (c - q) / r * Complex.exp (-(2 * π * k * t * Complex.I))))
    (Continuous.add (by fun_prop) (Continuous.clog (by fun_prop) hs)) fun t => ?_]
  · have h₁ : Complex.exp (-(2 * π * k * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨-k, by push_cast; ring⟩
    have := Real.pi_ne_zero
    simp [h₁]
  · rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs t)),
      ← Complex.ofReal_exp, Real.exp_log hr, mul_add, mul_one, Complex.exp_neg]
    field_simp
    ring

/-- A circle does not wind about a point outside. -/
theorem windingNumber_outside {c q : ℂ} {r : ℝ} (k : ℤ) (hr : 0 ≤ r) (hq : r < ‖c - q‖)
    {γ : C(I, {z : ℂ // z ≠ q})}
    (h : ∀ t : I, (γ t : ℂ) = c + r * Complex.exp (2 * π * k * t * Complex.I)) :
    windingNumber q γ = 0 := by
  have hc : c - q ≠ 0 := norm_pos_iff.1 (hr.trans_lt hq)
  have hs : ∀ t : I, 1 + r / (c - q) * Complex.exp (2 * π * k * t * Complex.I) ∈
      Complex.slitPlane := fun t => by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    have he : ‖Complex.exp (2 * π * k * t * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, he, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hr,
      div_lt_one (hr.trans_lt hq)]
    exact hq
  rw [windingNumber_eq_of_exp (l := fun t : I => Complex.log (c - q) +
    Complex.log (1 + r / (c - q) * Complex.exp (2 * π * k * t * Complex.I)))
    (Continuous.add (by fun_prop) (Continuous.clog (by fun_prop) hs)) fun t => ?_]
  · have h₁ : Complex.exp (2 * π * k * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨k, by ring⟩
    simp [h₁]
  · rw [h, Complex.exp_add, Complex.exp_log hc, Complex.exp_log (Complex.slitPlane_ne_zero (hs t))]
    field_simp
    ring

/-- Closed paths that are deformed into each other through closed paths, none of which meets `q`,
have the same winding number about `q`. -/
theorem windingNumber_homotopy {q : ℂ} (H : C(I × I, {z : ℂ // z ≠ q}))
    (hH : ∀ s, H (s, 0) = H (s, 1)) :
    windingNumber q (H.comp ⟨fun t => (0, t), by fun_prop⟩) =
      windingNumber q (H.comp ⟨fun t => (1, t), by fun_prop⟩) := by
  obtain ⟨L, hL⟩ := exists_log_homotopy ⟨fun p => ⟨H p - q, sub_ne_zero.2 (H p).2⟩, by fun_prop⟩
  have hL' : ∀ p, Complex.exp (L p) = H p - q := hL
  have h₀ := logChange_eq_sub (γ := ⟨fun s => ⟨H (s, 0) - q, sub_ne_zero.2 (H (s, 0)).2⟩,
    by fun_prop⟩) (l := fun s => L (s, 0)) (by fun_prop) fun s => hL' _
  have h₁ := logChange_eq_sub (γ := ⟨fun s => ⟨H (s, 0) - q, sub_ne_zero.2 (H (s, 0)).2⟩,
    by fun_prop⟩) (l := fun s => L (s, 1)) (by fun_prop) fun s => by rw [hL', ← hH]; rfl
  rw [windingNumber_eq_of_exp (l := fun t => L (0, t)) (by fun_prop) fun t => hL' _,
    windingNumber_eq_of_exp (l := fun t => L (1, t)) (by fun_prop) fun t => hL' _]
  have h := congrArg Complex.im (h₀.symm.trans h₁)
  simp only [Complex.sub_im] at h ⊢
  congr 1
  linarith

/-- The component of a plane diagram that winds `k` times about a point has the winding number `k`,
as the path that it runs through in one period. -/
theorem windingNumber_eq_of_isWindingNumber {n : ℕ} {D : Diagram.PlaneDiagram n} {i : Fin n}
    {q : EuclideanSpace ℝ (Fin 2)} {k : ℤ} (h : Export.IsWindingNumber D i q k)
    {γ : C(I, {z : ℂ // z ≠ ⟨q 0, q 1⟩})}
    (hγ : ∀ t : I, (γ t : ℂ) = ⟨D i (2 * π * t) 0, D i (2 * π * t) 1⟩) :
    windingNumber ⟨q 0, q 1⟩ γ = k := by
  obtain ⟨-, θ, hc, hθ, hk⟩ := h
  rw [windingNumber_eq_of_polar (θ := fun t : I => θ (2 * π * t)) (by fun_prop) fun t => ?_]
  · have := Real.pi_ne_zero
    simp [hk]
  · have h₁ : (γ t : ℂ) - ⟨q 0, q 1⟩ =
        ‖D i (2 * π * t) - q‖ * Complex.exp (θ (2 * π * t) * Complex.I) := by
      have h₀ := congrFun (congrArg WithLp.ofLp (hθ (2 * π * t))) 0
      have h₁ := congrFun (congrArg WithLp.ofLp (hθ (2 * π * t))) 1
      rw [hγ, Complex.exp_mul_I]
      apply Complex.ext
      · simpa [Complex.cos_ofReal_re] using h₀
      · simpa [Complex.sin_ofReal_re] using h₁
    conv_rhs =>
      rw [h₁, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_norm, mul_one]
    exact h₁

end Published2.WindingTests
