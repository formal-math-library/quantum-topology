import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace BraidGroup

open unitInterval

/-- Sign check for Bigelow's winding integrals (the displayed `a` and `b`, built from `1/2πi`
and `1/πi` times contour integrals of `dz/(z − pj)` and `dz/z`), which give `+1` on the
counterclockwise circle by direct computation. That the loop degree is `1/2πi` times the contour
integral of `dz/z` on every piecewise `C¹` loop is `loopDegree_toAdd_eq_integral`. Here: for
every point `w ≠ 0`, the loop `s ↦ w e^{2πis}` at `w` in `ℂ ∖ {0}` has loop degree `ofAdd 1`.
Bigelow interprets these exponents as winding numbers.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem loopDegree_eq_ofAdd_one_of_circle (w : {z : ℂ // z ≠ 0}) (γ : Path w w)
    (hγ : ∀ s : I, (γ s : ℂ) = w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  refine loopDegree_eq_ofAdd_of_exp_lift γ
    ⟨fun s => Complex.log w + 2 * Real.pi * Complex.I * (s : ℝ), by fun_prop⟩ ?_ 1 ?_
  · intro s
    simp only [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log w.2, hγ s]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_zero, add_zero, mul_one, Int.cast_one]

/-- Sign check for Bigelow's `a` (`1/2πi` times the sum over the punctures `pj` of the contour
integrals of `dz/(z − pj)` along `α1` and `α2`) and for the related convention in the source:
a loop of `C` in which one point runs once counterclockwise round a circle `p + r e^{2πis}` about
a puncture `p` (with no other puncture and not the other point inside it), while the other point
stands still, maps to `q`, not `q⁻¹`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem windingHom_eq_q_of_circle_puncture {D : Set ℂ} (P : Finset ℂ) (p : ℂ) (hp : p ∈ P)
    (r : ℝ) (hr : 0 < r) (hP : ∀ p' ∈ P, p' ≠ p → r < ‖p - p'‖)
    (x : C(I, ↥(D \ (P : Set ℂ)))) (y : ↥(D \ (P : Set ℂ)))
    (hx : ∀ s : I, (x s : ℂ) = p + r * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))
    (hy : r < ‖p - (y : ℂ)‖) (h : ∀ s, x s ≠ y) (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ)))
    (γ : Path c₀ c₀) (hγ : ∀ s, γ s = pairPathPoint x y h s) :
    windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.q := by
  have hyP : ∀ p' ∈ P, (y : ℂ) - p' ≠ 0 := fun p' hp' h0 =>
    y.2.2 (by rw [sub_eq_zero.1 h0]; exact hp')
  obtain ⟨La, hLa, hLa1⟩ := exists_lift_prod P (fun p' s => ((x s : ℂ) - p') * ((y : ℂ) - p'))
    (fun p' => if p' = p then 1 else 0) (by
      intro p' hp'
      by_cases hpp' : p' = p
      · subst hpp'
        obtain ⟨L, hL, hL1⟩ := exists_lift_of_circle (r * ((y : ℂ) - p'))
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (hyP p' hp'))
        exact ⟨L, fun s => by rw [hL s, hx s]; ring, by simpa using hL1⟩
      · obtain ⟨L, hL, hL1⟩ := exists_lift_of_norm_lt ((p - p') * ((y : ℂ) - p'))
          (r * ((y : ℂ) - p')) (by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
            exact mul_lt_mul_of_pos_right (hP p' hp' hpp') (norm_pos_iff.2 (hyP p' hp')))
        exact ⟨L, fun s => by rw [hL s, hx s]; ring, by simp [hpp', hL1]⟩)
  obtain ⟨Lb, hLb, hLb1⟩ := exists_lift_of_norm_lt (p - y) r
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hr.le])
  have ha : loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 1 := by
    refine loopDegree_eq_ofAdd_of_exp_lift (γ.map (punctureProduct P).continuous) La
      (fun s => ?_) 1 ?_
    · rw [hLa s]
      show _ = (punctureProduct P (γ s) : ℂ)
      rw [hγ s]
      rfl
    · rw [hLa1, Finset.sum_ite_eq', if_pos hp]
  have hb : loopDegree _ (FundamentalGroup.map (discriminant P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 0 := by
    refine loopDegree_eq_ofAdd_of_exp_lift (γ.map (discriminant P).continuous)
      ⟨fun s => Lb s + Lb s, Lb.continuous.add Lb.continuous⟩ (fun s => ?_) 0 ?_
    · show Complex.exp (Lb s + Lb s) = (discriminant P (γ s) : ℂ)
      rw [hγ s, Complex.exp_add, hLb s]
      show _ = ((x s : ℂ) - y) ^ 2
      rw [hx s]
      ring
    · simp only [ContinuousMap.coe_mk, hLb1, Int.cast_zero, mul_zero, add_zero]
  show Multiplicative.ofAdd ((loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd,
    (loopDegree _ (FundamentalGroup.map (discriminant P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd) = _
  rw [ha, hb]
  rfl

/-- Sign check for Bigelow's `b` (`1/πi` times the contour integral of `dz/z` along `α1 − α2`)
and for the related convention in the source: a loop of `C` in which the two points
`m ± r e^{πis}` exchange places by a counterclockwise half-twist, about a disc containing no
puncture, maps to `t`, not `t⁻¹`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem windingHom_eq_t_of_half_twist {D : Set ℂ} (P : Finset ℂ) (m : ℂ) (r : ℝ) (hr : 0 < r)
    (hP : ∀ p ∈ P, r < ‖m - p‖) (x y : C(I, ↥(D \ (P : Set ℂ))))
    (hx : ∀ s : I, (x s : ℂ) = m + r * Complex.exp (Real.pi * Complex.I * (s : ℝ)))
    (hy : ∀ s : I, (y s : ℂ) = m - r * Complex.exp (Real.pi * Complex.I * (s : ℝ)))
    (h : ∀ s, x s ≠ y s) (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) (γ : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPath x y h s) :
    windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.t := by
  have hE : ∀ s : ℝ, Complex.exp (Real.pi * Complex.I * s) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * s) := fun s => by
    rw [sq, ← Complex.exp_add]
    ring_nf
  obtain ⟨La, hLa, hLa1⟩ := exists_lift_prod P
    (fun p s => ((x s : ℂ) - p) * ((y s : ℂ) - p)) (fun _ => 0) (by
      intro p hp
      obtain ⟨L, hL, hL1⟩ := exists_lift_of_norm_lt ((m - p) ^ 2) (-((r : ℂ) ^ 2)) (by
        rw [norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
        have := hP p hp
        nlinarith)
      exact ⟨L, fun s => by rw [hL s, hx s, hy s, ← hE]; ring, by simp [hL1]⟩)
  obtain ⟨Lb, hLb, hLb1⟩ := exists_lift_of_circle (4 * (r : ℂ) ^ 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr.ne')))
  have ha : loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 0 := by
    refine loopDegree_eq_ofAdd_of_exp_lift (γ.map (punctureProduct P).continuous) La
      (fun s => ?_) 0 ?_
    · rw [hLa s]
      show _ = (punctureProduct P (γ s) : ℂ)
      rw [hγ s]
      rfl
    · rw [hLa1, Finset.sum_const_zero]
  have hb : loopDegree _ (FundamentalGroup.map (discriminant P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 1 := by
    refine loopDegree_eq_ofAdd_of_exp_lift (γ.map (discriminant P).continuous) Lb
      (fun s => ?_) 1 hLb1
    show Complex.exp (Lb s) = (discriminant P (γ s) : ℂ)
    rw [hγ s, hLb s]
    show _ = ((x s : ℂ) - y s) ^ 2
    rw [hx s, hy s, ← hE]
    ring
  show Multiplicative.ofAdd ((loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd,
    (loopDegree _ (FundamentalGroup.map (discriminant P) c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd) = _
  rw [ha, hb]
  rfl

section IntegralForms

open MeasureTheory Set

/-- Helper lemma: for a function `g` on `[0, 1]` that is continuous, never zero, and
continuously differentiable with derivative `g'` off a countable set, with `g'` integrable, the
primitive `s ↦ ∫₀ˢ g'/g` is continuous on `[0, 1]` and `g s = g 0 · exp (∫₀ˢ g'/g)`. -/
theorem eq_mul_exp_integral_logDeriv (g g' : ℝ → ℂ) (hc : ContinuousOn g (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) (S : Set ℝ) (hS : S.Countable)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt g (g' t) t ∧ ContinuousAt g' t)
    (hi : IntervalIntegrable g' volume 0 1) :
    ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, g' t / g t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g s = g 0 * Complex.exp (∫ t in (0 : ℝ)..s, g' t / g t) := by
  have hfi : IntervalIntegrable (fun t => g' t / g t) volume 0 1 := by
    simp only [div_eq_mul_inv]
    refine hi.mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    exact hc.inv₀ h0
  have hΛc : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, g' t / g t) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (f := fun t => g' t / g t) (by
        rw [uIcc_of_le zero_le_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hfi)
    rwa [uIcc_of_le zero_le_one] at this
  refine ⟨hΛc, ?_⟩
  have hΛd : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, g' x / g x) (g' t / g t) t := by
    intro t ht
    refine intervalIntegral.integral_hasDerivAt_right
      (hfi.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1.1.le]
        exact Icc_subset_Icc_right ht.1.2.le)) ?_ ?_
    · refine ⟨Ioo 0 1, Ioo_mem_nhds ht.1.1 ht.1.2, ?_⟩
      exact hfi.1.aestronglyMeasurable.mono_set Ioo_subset_Ioc_self
    · exact (hd t ht).2.div (hc.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2))
        (h0 t (Ioo_subset_Icc_self ht.1))
  let h : ℝ → ℂ := fun s => g s * Complex.exp (-∫ t in (0 : ℝ)..s, g' t / g t)
  have hhc : ContinuousOn h (Icc 0 1) :=
    hc.mul (Complex.continuous_exp.comp_continuousOn hΛc.neg)
  have hhd : ∀ t ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt h 0 t := by
    intro t ht
    have key : g t * (g' t / g t) = g' t := mul_div_cancel₀ _ (h0 t (Ioo_subset_Icc_self ht.1))
    refine ((hd t ht).1.mul (hΛd t ht).neg.cexp).congr_deriv ?_
    simp only [Pi.neg_apply]
    linear_combination (-Complex.exp (-∫ x in (0 : ℝ)..t, g' x / g x)) * key
  intro s hs
  have hconst : h s = h 0 := by
    rcases hs.1.eq_or_lt with hs0 | hs0
    · rw [← hs0]
    have := integral_eq_of_hasDerivAt_off_countable_of_le h (fun _ => 0) hs.1 hS
      (hhc.mono (Icc_subset_Icc_right hs.2))
      (fun x hx => hhd x ⟨⟨hx.1.1, hx.1.2.trans_le hs.2⟩, hx.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hh0 : h 0 = g 0 := by simp [h]
  have := hconst.trans hh0
  simp only [h] at this
  rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Helper lemma: if a loop `γ` at `w` in `ℂ ∖ {0}` is `w · exp (Λ s - Λ 0)` for a function
`Λ` continuous on `[0, 1]`, then `Λ 1 - Λ 0 = 2πin` for an integer `n`, and the loop degree of
`γ` is `n`. -/
theorem exists_loopDegree_eq_of_exp_sub {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (Λ : ℝ → ℂ)
    (hΛ : ContinuousOn Λ (Icc 0 1)) (h : ∀ s : I, (γ s : ℂ) = w * Complex.exp (Λ s - Λ 0)) :
    ∃ n : ℤ, Λ 1 - Λ 0 = 2 * Real.pi * Complex.I * n ∧
      loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd n := by
  have h1 : Complex.exp (Λ 1 - Λ 0) = 1 := by
    have := h 1
    rw [γ.target, Set.Icc.coe_one] at this
    exact (mul_eq_left₀ w.2).1 this.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, by rw [hn]; ring, ?_⟩
  refine loopDegree_eq_ofAdd_of_exp_lift γ ⟨fun s => Complex.log w + (Λ s - Λ 0),
    continuous_const.add ((hΛ.comp_continuous continuous_subtype_val fun s => s.2).sub
      continuous_const)⟩ (fun s => ?_) n ?_
  · simp only [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log w.2, h s]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self, add_zero, hn]
    ring

/-- The loop degree compared with the winding integral `(1/2πi) ∫ dz/z` (the integrand of
Bigelow's displayed `a` and `b`, which he interprets as winding numbers). Let `γ` be a
piecewise `C¹` loop at `w` in `ℂ ∖ {0}`: its extension to `ℝ` is continuously differentiable at
every point of `(0, 1)` outside a finite set `S` of corners, and its derivative is integrable on
`[0, 1]` (every loop that is `C¹` on each closed piece of a partition of `[0, 1]` is such).
Then, for every integer `n`, the loop degree of `[γ]` is `ofAdd n` exactly when `2πi · n` is the
contour integral `∮_γ dz/z = ∫₀¹ γ'(t)/γ(t) dt`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem loopDegree_eq_ofAdd_iff_integral {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (S : Set ℝ)
    (hS : S.Finite)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ (fun t => (γ.extend t : ℂ)) t ∧
      ContinuousAt (deriv fun t => (γ.extend t : ℂ)) t)
    (hi : IntervalIntegrable (deriv fun t => (γ.extend t : ℂ)) volume 0 1) (n : ℤ) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd n ↔
      2 * Real.pi * Complex.I * n =
        ∫ t in (0 : ℝ)..1, deriv (fun t => (γ.extend t : ℂ)) t / (γ.extend t : ℂ) := by
  obtain ⟨hΛc, hexp⟩ := eq_mul_exp_integral_logDeriv (fun t => (γ.extend t : ℂ))
    (deriv fun t => (γ.extend t : ℂ))
    (continuous_subtype_val.comp γ.continuous_extend).continuousOn
    (fun t _ => (γ.extend t).2) S hS.countable
    (fun t ht => ⟨(hd t ht).1.hasDerivAt, (hd t ht).2⟩) hi
  obtain ⟨m, hm, hdeg⟩ := exists_loopDegree_eq_of_exp_sub γ _ hΛc (fun s => by
    have := hexp s s.2
    simp only [Path.extend_extends', Path.extend_zero] at this
    simp only [intervalIntegral.integral_same, sub_zero]
    exact this)
  simp only [intervalIntegral.integral_same, sub_zero] at hm
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hdeg, hm]
  constructor
  · intro h
    rw [Multiplicative.ofAdd.injective h]
  · intro h
    congr 1
    exact_mod_cast (mul_left_cancel₀ h2pi h).symm

/-- The winding homomorphism compared with Bigelow's definition of `φ` via the winding
integrals `a` and `b`. Let `γ` be a loop of `C` at `c₀` written as `{x(s), y(s)}` with arcs `x`,
`y` in `D ∖ P` that are piecewise `C¹` (continuously differentiable on `(0, 1)` outside a finite
set `S`, with integrable derivatives); the arcs need not be closed and may switch places. Then,
for all integers `a`, `b`, `windingHom P c₀ [γ] = ofAdd (a, b)` (that is, `q^a t^b`) exactly
when `2πi · a` is Bigelow's sum of contour integrals and `πi · b` is his contour integral of
`dz/z` along `x − y`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem windingHom_eq_ofAdd_iff_integrals {D : Set ℂ} (P : Finset ℂ)
    (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) (γ : Path c₀ c₀)
    (x y : C(I, ↥(D \ (P : Set ℂ)))) (h : ∀ s, x s ≠ y s)
    (hγ : ∀ s, γ s = pairPath x y h s) (S : Set ℝ) (hS : S.Finite)
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      DifferentiableAt ℝ (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t ∧
      ContinuousAt (deriv fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t)
    (hy : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      DifferentiableAt ℝ (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t ∧
      ContinuousAt (deriv fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t)
    (hxi : IntervalIntegrable (deriv fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) volume 0 1)
    (hyi : IntervalIntegrable (deriv fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) volume 0 1)
    (a b : ℤ) :
    windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd (a, b) ↔
      2 * Real.pi * Complex.I * a = ∑ p ∈ P,
        ((∫ t in (0 : ℝ)..1, deriv (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t /
            ((x (Set.projIcc 0 1 zero_le_one t) : ℂ) - p)) +
          ∫ t in (0 : ℝ)..1, deriv (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t /
            ((y (Set.projIcc 0 1 zero_le_one t) : ℂ) - p)) ∧
      Real.pi * Complex.I * b = ∫ t in (0 : ℝ)..1,
        (deriv (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t -
            deriv (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t) /
          ((x (Set.projIcc 0 1 zero_le_one t) : ℂ) - y (Set.projIcc 0 1 zero_le_one t)) := by
  set X : ℝ → ℂ := fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ) with hXdef
  set Y : ℝ → ℂ := fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ) with hYdef
  have hXc : Continuous X :=
    continuous_subtype_val.comp (x.continuous.comp continuous_projIcc)
  have hYc : Continuous Y :=
    continuous_subtype_val.comp (y.continuous.comp continuous_projIcc)
  have hXs : ∀ s : I, X s = x s := fun s => by simp only [hXdef, Set.projIcc_val]
  have hYs : ∀ s : I, Y s = y s := fun s => by simp only [hYdef, Set.projIcc_val]
  have hX0 : X 0 = x 0 := by simpa using hXs 0
  have hY0 : Y 0 = y 0 := by simpa using hYs 0
  have hmemX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, X t - p ≠ 0 := fun t ht p hp h0 => by
    have := hXs ⟨t, ht⟩
    rw [sub_eq_zero] at h0
    exact (x ⟨t, ht⟩).2.2 (by rw [← this, h0]; exact hp)
  have hmemY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, Y t - p ≠ 0 := fun t ht p hp h0 => by
    have := hYs ⟨t, ht⟩
    rw [sub_eq_zero] at h0
    exact (y ⟨t, ht⟩).2.2 (by rw [← this, h0]; exact hp)
  have hXY : ∀ t ∈ Icc (0 : ℝ) 1, X t - Y t ≠ 0 := fun t ht h0 => by
    rw [sub_eq_zero, hXs ⟨t, ht⟩, hYs ⟨t, ht⟩] at h0
    exact h ⟨t, ht⟩ (Subtype.ext h0)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hLX := fun p (hp : p ∈ P) => eq_mul_exp_integral_logDeriv (fun t => X t - p) (deriv X)
    (hXc.sub continuous_const).continuousOn (fun t ht => hmemX t ht p hp) S hS.countable
    (fun t ht => ⟨(hx t ht).1.hasDerivAt.sub_const p, (hx t ht).2⟩) hxi
  have hLY := fun p (hp : p ∈ P) => eq_mul_exp_integral_logDeriv (fun t => Y t - p) (deriv Y)
    (hYc.sub continuous_const).continuousOn (fun t ht => hmemY t ht p hp) S hS.countable
    (fun t ht => ⟨(hy t ht).1.hasDerivAt.sub_const p, (hy t ht).2⟩) hyi
  obtain ⟨ma, hma, hdega⟩ := exists_loopDegree_eq_of_exp_sub
    (γ.map (punctureProduct P).continuous)
    (fun s => ∑ p ∈ P, ((∫ t in (0 : ℝ)..s, deriv X t / (X t - p)) +
      ∫ t in (0 : ℝ)..s, deriv Y t / (Y t - p)))
    (continuousOn_finsetSum _ fun p hp => (hLX p hp).1.add (hLY p hp).1) (fun s => by
      simp only [intervalIntegral.integral_same, add_zero, Finset.sum_const_zero, sub_zero]
      have hw : (punctureProduct P c₀ : ℂ) = ∏ p ∈ P, ((x 0 : ℂ) - p) * ((y 0 : ℂ) - p) := by
        rw [← γ.source, hγ]
        rfl
      show (punctureProduct P (γ s) : ℂ) = _
      rw [hγ, hw, Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have e1 := (hLX p hp).2 s s.2
      have e2 := (hLY p hp).2 s s.2
      rw [hXs, hX0] at e1
      rw [hYs, hY0] at e2
      show ((x s : ℂ) - p) * ((y s : ℂ) - p) = _
      rw [e1, e2, Complex.exp_add]
      ring)
  have hLD := eq_mul_exp_integral_logDeriv (fun t => X t - Y t) (fun t => deriv X t - deriv Y t)
    (hXc.sub hYc).continuousOn hXY S hS.countable
    (fun t ht => ⟨(hx t ht).1.hasDerivAt.sub (hy t ht).1.hasDerivAt,
      (hx t ht).2.sub (hy t ht).2⟩) (hxi.sub hyi)
  obtain ⟨mb, hmb, hdegb⟩ := exists_loopDegree_eq_of_exp_sub
    (γ.map (discriminant P).continuous)
    (fun s => 2 * ∫ t in (0 : ℝ)..s, (deriv X t - deriv Y t) / (X t - Y t))
    (continuousOn_const.mul hLD.1) (fun s => by
      simp only [intervalIntegral.integral_same, mul_zero, sub_zero]
      have hw : (discriminant P c₀ : ℂ) = ((x 0 : ℂ) - y 0) ^ 2 := by
        rw [← γ.source, hγ]
        rfl
      show (discriminant P (γ s) : ℂ) = _
      rw [hγ, hw]
      have e := hLD.2 s s.2
      rw [hXs, hYs, hX0, hY0] at e
      show ((x s : ℂ) - y s) ^ 2 = _
      rw [e, two_mul, Complex.exp_add]
      ring)
  simp only [intervalIntegral.integral_same, add_zero, Finset.sum_const_zero, sub_zero,
    mul_zero] at hma hmb
  have hφ : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (ma, mb) := by
    show Multiplicative.ofAdd ((loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd,
      (loopDegree _ (FundamentalGroup.map (discriminant P) c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toAdd) = _
    have hA : loopDegree _ (FundamentalGroup.map (punctureProduct P) c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        Multiplicative.ofAdd ma := hdega
    have hB : loopDegree _ (FundamentalGroup.map (discriminant P) c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        Multiplicative.ofAdd mb := hdegb
    rw [hA, hB]
    rfl
  rw [hφ, hma]
  have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hb' : ∫ t in (0 : ℝ)..1, (deriv X t - deriv Y t) / (X t - Y t) =
      Real.pi * Complex.I * mb := by
    linear_combination hmb / 2
  rw [hb']
  constructor
  · intro hab
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 (Multiplicative.ofAdd.injective hab)
    simp only at ha hb
    rw [ha, hb]
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    have ha' : (a : ℂ) = ma := mul_left_cancel₀ h2pi ha
    have hb'' : (b : ℂ) = mb := mul_left_cancel₀ hpi hb
    norm_cast at ha' hb''
    rw [ha', hb'']

/-- The loop degree as the printed normalised winding integral ⸤(1/2πi) ∫ dz/z⸥: for a
piecewise `C¹` loop `γ` at `w` in `ℂ ∖ {0}` (continuously differentiable on `(0, 1)` outside a
finite set `S`, with integrable derivative), the integer of `loopDegree w [γ]` equals
`(1/2πi) ∮_γ dz/z = (1/2πi) ∫₀¹ γ'(t)/γ(t) dt`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem loopDegree_toAdd_eq_integral {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (S : Set ℝ)
    (hS : S.Finite)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ (fun t => (γ.extend t : ℂ)) t ∧
      ContinuousAt (deriv fun t => (γ.extend t : ℂ)) t)
    (hi : IntervalIntegrable (deriv fun t => (γ.extend t : ℂ)) volume 0 1) :
    ((Multiplicative.toAdd
        (loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℂ) =
      1 / (2 * Real.pi * Complex.I) *
        ∫ t in (0 : ℝ)..1, deriv (fun t => (γ.extend t : ℂ)) t / (γ.extend t : ℂ) := by
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h := (loopDegree_eq_ofAdd_iff_integral γ S hS hd hi (Multiplicative.toAdd
    (loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))).1 rfl
  rw [← h, one_div, inv_mul_cancel_left₀ h2pi]

/-- The exponents of `windingHom` as Bigelow's winding integrals. For a loop `γ = {x, y}` of `C`
at `c₀` with piecewise `C¹` arcs `x`, `y` (as in `windingHom_eq_ofAdd_iff_integrals`), the
exponent of `q` in `windingHom P c₀ [γ]` is Bigelow's `a` and the exponent of `t` is his `b`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered. -/
theorem windingHom_toAdd_eq_integrals {D : Set ℂ} (P : Finset ℂ)
    (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) (γ : Path c₀ c₀)
    (x y : C(I, ↥(D \ (P : Set ℂ)))) (h : ∀ s, x s ≠ y s)
    (hγ : ∀ s, γ s = pairPath x y h s) (S : Set ℝ) (hS : S.Finite)
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      DifferentiableAt ℝ (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t ∧
      ContinuousAt (deriv fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t)
    (hy : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      DifferentiableAt ℝ (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t ∧
      ContinuousAt (deriv fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t)
    (hxi : IntervalIntegrable (deriv fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ))
      volume 0 1)
    (hyi : IntervalIntegrable (deriv fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ))
      volume 0 1) :
    (((Multiplicative.toAdd (windingHom P c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).1 : ℤ) : ℂ) =
      1 / (2 * Real.pi * Complex.I) * ∑ p ∈ P,
        ((∫ t in (0 : ℝ)..1, deriv (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t /
            ((x (Set.projIcc 0 1 zero_le_one t) : ℂ) - p)) +
          ∫ t in (0 : ℝ)..1, deriv (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t /
            ((y (Set.projIcc 0 1 zero_le_one t) : ℂ) - p)) ∧
    (((Multiplicative.toAdd (windingHom P c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).2 : ℤ) : ℂ) =
      1 / (Real.pi * Complex.I) * ∫ t in (0 : ℝ)..1,
        (deriv (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t -
            deriv (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t) /
          ((x (Set.projIcc 0 1 zero_le_one t) : ℂ) - y (Set.projIcc 0 1 zero_le_one t)) := by
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpi : (Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨ha, hb⟩ := (windingHom_eq_ofAdd_iff_integrals P c₀ γ x y h hγ S hS hx hy hxi hyi
    (Multiplicative.toAdd (windingHom P c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).1
    (Multiplicative.toAdd (windingHom P c₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).2).1 rfl
  exact ⟨by rw [← ha, one_div, inv_mul_cancel_left₀ h2pi],
    by rw [← hb, one_div, inv_mul_cancel_left₀ hpi]⟩

end IntegralForms

end BraidGroup
