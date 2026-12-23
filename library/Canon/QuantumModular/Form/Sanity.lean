/-
Tests of quantum modular forms.
-/
import Canon.QuantumModular.Form
import Canon.Lemmas.EichlerIntegral.StrangeIdentity
import Canon.Lemmas.EichlerIntegral.TorusKashaev
import Canon.Lemmas.EichlerIntegral.TorusModular
import Canon.Lemmas.EichlerIntegral.TrefoilBranch
import Canon.Lemmas.QuantumModular.Automorphy
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Finiteness
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Tests of quantum modular forms

The automorphy factor is the limit from the lower half-plane, with the value `i` at `x = -1` for
the inversion in weight `1/2`.  The square of the denominator of a rational number is a quantum
modular form of weight `2` on the whole modular group, and it is one of no continuous kind.  The radial limits of
the weight `3/2` Eichler integral of the trefoil are one of weight `3/2` with a multiplier: their
value at `a/N` is a sum of Bernoulli polynomials, they agree with no function continuous at `0`, and with the
other branch of the power they are no form.  The
indicator function of one rational number is none, in any weight.  The multiplier is a multiplier
system: the weighted action composes, and a constant function with a multiplier that is not
multiplicative is no form.
-/

namespace QuantumModular.FormSanity

open Matrix Filter Topology Complex ComplexConjugate MatrixGroups

/-- Property. The automorphy factor is the limit, from the lower half-plane, of the principal
power of `cz + d`. -/
theorem tendsto_automorphyFactor (w : ℝ) (γ : SL(2, ℤ)) {x : ℝ}
    (hx : (γ.1 1 0 : ℝ) * x + γ.1 1 1 ≠ 0) :
    Tendsto (fun y : ℝ => ((γ.1 1 0 : ℂ) * (x + y * I) + γ.1 1 1) ^ (-(w : ℂ))) (𝓝[<] 0)
      (𝓝 (automorphyFactor w γ x)) := by
  set c : ℤ := γ.1 1 0
  set r : ℝ := (c : ℝ) * x + γ.1 1 1 with hr
  have hz : ∀ y : ℝ, (c : ℂ) * (x + y * I) + γ.1 1 1 = (r : ℂ) + ((c : ℝ) * y : ℝ) * I := by
    intro y; rw [hr]; push_cast; ring
  simp only [hz]
  have hcont : Tendsto (fun y : ℝ => (r : ℂ) + ((c : ℝ) * y : ℝ) * I) (𝓝[<] 0) (𝓝 (r : ℂ)) := by
    have h := (show Continuous fun y : ℝ => (r : ℂ) + ((c : ℝ) * y : ℝ) * I by fun_prop).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hx with hneg | hpos
  swap
  · have e : automorphyFactor w γ x = (r : ℂ) ^ (-(w : ℂ)) := by
      unfold automorphyFactor
      split_ifs with hc
      · change conj ((r : ℂ) ^ (-(w : ℂ))) = _
        rw [← ofReal_neg, ← ofReal_cpow hpos.le, conj_ofReal]
      · rfl
    rw [e]
    exact Tendsto.cpow hcont tendsto_const_nhds (ofReal_mem_slitPlane.2 hpos)
  have hne : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hneg.ne
  have hlog : Complex.log (r : ℂ) = Real.log ‖(r : ℂ)‖ + Real.pi * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, arg_ofReal_of_neg hneg]
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have e : automorphyFactor w γ x = (r : ℂ) ^ (-(w : ℂ)) := if_neg (not_lt.2 hc.le)
    rw [e, cpow_def_of_ne_zero hne, hlog]
    have hs : Tendsto (fun y : ℝ => (r : ℂ) + ((c : ℝ) * y : ℝ) * I) (𝓝[<] 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] (r : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : (0 : ℝ) ≤ (c : ℝ) * y :=
        mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast hc.le) (le_of_lt hy)
      simpa using this
    have h := ((Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := (r : ℂ)) (by simpa using hneg) (by simp)).comp hs).mul_const (-(w : ℂ))
    refine (h.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Function.comp_apply, cpow_def_of_ne_zero]
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  · have e : automorphyFactor w γ x = (r : ℂ) ^ (-(w : ℂ)) := if_neg (not_lt.2 hc.le)
    rw [e, hc]
    simp
  · have e : automorphyFactor w γ x = conj ((r : ℂ) ^ (-(w : ℂ))) := if_pos hc
    rw [e, cpow_def_of_ne_zero hne, hlog, ← exp_conj]
    simp only [map_mul, map_add, map_neg, conj_ofReal, conj_I]
    have hs : Tendsto (fun y : ℝ => (r : ℂ) + ((c : ℝ) * y : ℝ) * I) (𝓝[<] 0)
        (𝓝[{z : ℂ | z.im < 0}] (r : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : (c : ℝ) * y < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hc) hy
      simpa using this
    have h := ((Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := (r : ℂ)) (by simpa using hneg) (by simp)).comp hs).mul_const (-(w : ℂ))
    rw [show (Real.pi : ℂ) * -I = -(Real.pi * I) by ring, ← sub_eq_add_neg]
    refine (h.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Function.comp_apply, cpow_def_of_ne_zero]
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith

/-- Value. In weight `1/2` the inversion `x ↦ -1/x` has the factor `i` at `x = -1`, the limit of
`z^(-1/2)` from below. -/
theorem automorphyFactor_inversion :
    automorphyFactor (1 / 2) ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩ (-1) = I := by
  have h : ((-1 : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) = -I := by
    rw [cpow_def_of_ne_zero (by norm_num)]
    have hl : Complex.log ((-1 : ℝ) : ℂ) = Real.pi * I := by simp [Complex.log_neg_one]
    rw [hl, show (Real.pi : ℂ) * I * -((1 / 2 : ℝ) : ℂ) = (-Real.pi / 2) * I by push_cast; ring]
    exact exp_neg_pi_div_two_mul_I
  simp [automorphyFactor]
  norm_num at h ⊢
  rw [h]
  simp

/-- The shearing matrix `(1 0; n 1)` is the `n`-th power of `(1 0; 1 1)`. -/
theorem coe_lower_pow (n : ℕ) :
    ((show SL(2, ℤ) from ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩) ^ n).1 =
      !![1, 0; (n : ℤ), 1] := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A subgroup of finite index contains a shearing matrix `(1 0; n 1)` with `0 < n`. -/
theorem exists_lower_mem (Γ : Subgroup SL(2, ℤ)) (hΓ : Γ.FiniteIndex) :
    ∃ γ : Γ, ∃ n : ℕ, 0 < n ∧ γ.1.1 = !![1, 0; (n : ℤ), 1] := by
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero
    (show SL(2, ℤ) from ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩)
  exact ⟨⟨_, hmem⟩, n, hn, coe_lower_pow n⟩

/-- The rational numbers `1 + 1/(k+1)` tend to `1` as real numbers. -/
theorem tendsto_one_add :
    Tendsto (fun k : ℕ => (((1 + 1 / ((k : ℚ) + 1)) : ℚ) : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  simpa using h

/-- The rational number `1 + 1/(k+1)` has the denominator `k + 1`. -/
theorem den_one_add (k : ℕ) : (1 + 1 / ((k : ℚ) + 1)).den = k + 1 := by
  rw [show (1 : ℚ) + 1 / ((k : ℚ) + 1) = (((k : ℤ) + 2 : ℤ) : ℚ) / (((k : ℤ) + 1 : ℤ) : ℚ) by
    push_cast; field_simp; ring]
  have h : Nat.Coprime ((k : ℤ) + 2).natAbs ((k : ℤ) + 1).natAbs := by
    rw [show ((k : ℤ) + 2).natAbs = (k + 1) + 1 by omega,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega]
    simp
  have := Rat.den_div_eq_of_coprime (by omega : (0 : ℤ) < (k : ℤ) + 1) h
  omega

/-- A matrix of `SL₂(ℤ)` multiplies the square of the denominator by `(cx + d)²`. -/
theorem den_moebius_sq (γ : SL(2, ℤ)) (x : ℚ) (hx : (γ.1 1 0 : ℚ) * x + γ.1 1 1 ≠ 0) :
    ((((γ.1 0 0 : ℚ) * x + γ.1 0 1) / ((γ.1 1 0 : ℚ) * x + γ.1 1 1)).den : ℚ) ^ 2 =
      ((γ.1 1 0 : ℚ) * x + γ.1 1 1) ^ 2 * (x.den : ℚ) ^ 2 := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  set a := γ.1 0 0; set b := γ.1 0 1; set c := γ.1 1 0; set d := γ.1 1 1
  have hq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  set A : ℤ := a * x.num + b * x.den with hA
  set B : ℤ := c * x.num + d * x.den with hB
  have hcop : IsCoprime A B := by
    obtain ⟨u, v, huv⟩ := x.isCoprime_num_den
    exact ⟨u * d - v * c, v * a - u * b, by
      rw [hA, hB]; linear_combination huv + (u * x.num + v * x.den) * hdet⟩
  have hn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hBq : (B : ℚ) = ((c : ℚ) * x + d) * x.den := by rw [hB]; push_cast [hn]; ring
  have hdiv : ((a : ℚ) * x + b) / ((c : ℚ) * x + d) = (A : ℚ) / B := by
    rw [hBq, show (A : ℚ) = ((a : ℚ) * x + b) * x.den by rw [hA]; push_cast [hn]; ring,
      mul_div_mul_right _ _ hq]
  have hB0 : B ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hBq
    exact mul_ne_zero hx hq hBq.symm
  have hden : ((((A : ℚ) / B).den : ℚ)) ^ 2 = (B : ℚ) ^ 2 := by
    rcases lt_or_gt_of_ne hB0 with hneg | hpos
    · have h := Rat.den_div_eq_of_coprime (a := -A) (by omega : (0 : ℤ) < -B)
        (Int.isCoprime_iff_gcd_eq_one.1 hcop.neg_neg)
      push_cast [neg_div_neg_eq] at h
      have h' := congrArg (fun z : ℤ => (z : ℚ) ^ 2) h
      simpa using h'
    · have h := Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_gcd_eq_one.1 hcop)
      have h' := congrArg (fun z : ℤ => (z : ℚ) ^ 2) h
      simpa using h'
  rw [hdiv, hden, hBq, mul_pow]

/-- In an integral weight the factor is the integral power, whatever the branch. -/
theorem automorphyFactor_intCast (n : ℤ) (γ : SL(2, ℤ)) (x : ℝ) :
    automorphyFactor n γ x = (((γ.1 1 0 : ℝ) * x + γ.1 1 1 : ℝ) : ℂ) ^ (-n) := by
  have e : ∀ r : ℝ, (r : ℂ) ^ (-(((n : ℝ)) : ℂ)) = (r : ℂ) ^ (-n) := fun r => by
    rw [ofReal_intCast, ← Int.cast_neg, cpow_intCast]
  unfold automorphyFactor
  split_ifs <;> rw [e]
  rw [map_zpow₀, conj_ofReal]

/-- In an integral weight a homomorphism to the circle is a multiplier system. -/
theorem multiplier_system_intCast (n : ℤ) {Γ : Subgroup SL(2, ℤ)} {v : Γ → Circle}
    (hv : ∀ γ δ, v (γ * δ) = v γ * v δ) (γ δ : Γ) (x : ℝ)
    (hδ : (δ.1.1 1 0 : ℝ) * x + δ.1.1 1 1 ≠ 0) :
    (v (γ * δ) : ℂ) * automorphyFactor n (γ * δ).1 x =
      (v γ : ℂ) * v δ *
          automorphyFactor n γ.1
            (((δ.1.1 0 0 : ℝ) * x + δ.1.1 0 1) / ((δ.1.1 1 0 : ℝ) * x + δ.1.1 1 1)) *
        automorphyFactor n δ.1 x := by
  show (v (γ * δ) : ℂ) * automorphyFactor n (γ.1 * δ.1) x =
    (v γ : ℂ) * v δ * automorphyFactor n γ.1 (EichlerIntegral.moeb δ.1 x) *
      automorphyFactor n δ.1 x
  simp only [automorphyFactor_intCast, hv, Circle.coe_mul]
  show _ * ((EichlerIntegral.moebDen (γ.1 * δ.1) x : ℝ) : ℂ) ^ (-n) = _
  rw [EichlerIntegral.moebDen_mul γ.1 δ.1 x hδ, ofReal_mul, mul_zpow, ← mul_assoc]
  rfl

/-- Example. The zero function is a quantum modular form of every integral weight, with the
trivial character. -/
theorem isQuantumModularForm_zero (n : ℤ) :
    IsQuantumModularForm n (⊤ : Subgroup SL(2, ℤ)) (fun _ => 1) (fun _ => 0) := by
  refine ⟨inferInstance,
    fun γ δ x h _ => multiplier_system_intCast n (v := fun _ : (⊤ : Subgroup SL(2, ℤ)) => 1)
      (fun _ _ => (one_mul 1).symm) γ δ x h,
    fun γ => ⟨fun _ => 0, analyticOnNhd_const, fun x _ => ?_⟩⟩
  simp

/-- Example. The square of the denominator of a rational number is a quantum modular form of
weight `2` on the whole modular group: it is exactly modular, and nowhere continuous. -/
theorem isQuantumModularForm_den_sq :
    IsQuantumModularForm 2 (⊤ : Subgroup SL(2, ℤ)) (fun _ => 1)
      (fun x => (x.den : ℂ) ^ 2) := by
  refine ⟨inferInstance, fun γ δ x h _ => by
      simpa using multiplier_system_intCast 2 (v := fun _ : (⊤ : Subgroup SL(2, ℤ)) => 1)
        (fun _ _ => (one_mul 1).symm) γ δ x h,
    fun γ => ⟨fun _ => 0, analyticOnNhd_const, fun x hx => ?_⟩⟩
  have hj : automorphyFactor 2 γ.1 x = ((((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1) ^ 2)⁻¹ : ℂ) := by
    have e : ∀ r : ℝ, (r : ℂ) ^ (-((2 : ℝ) : ℂ)) = ((r : ℂ) ^ 2)⁻¹ := fun r => by
      rw [cpow_neg, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    unfold automorphyFactor
    split_ifs <;> rw [e] <;> simp
  have h2 := congrArg (fun z : ℚ => (z : ℂ)) (den_moebius_sq γ.1 x hx)
  push_cast at h2
  have hx' : (γ.1.1 1 0 : ℂ) * x + γ.1.1 1 1 ≠ 0 := by exact_mod_cast hx
  beta_reduce
  rw [hj, Circle.coe_one, one_mul, h2]
  push_cast
  field_simp
  ring

/-- Non-example. The square of the denominator is no quantum modular form of weight `0`. -/
theorem not_isQuantumModularForm_den_sq_zero (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle) :
    ¬ IsQuantumModularForm 0 Γ v (fun x => (x.den : ℂ) ^ 2) := by
  rintro ⟨hΓ, -, hf⟩
  obtain ⟨γ, n, hn, hγ⟩ := exists_lower_mem Γ hΓ
  obtain ⟨h, hana, heq⟩ := hf γ
  simp only [hγ, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_one, Int.cast_zero, Int.cast_natCast] at hana heq
  have hmem : ((1 : ℝ)) ∈ {x : ℝ | (n : ℝ) * x + 1 ≠ 0} := by
    show (n : ℝ) * 1 + 1 ≠ 0
    positivity
  have hlim := ((hana 1 hmem).continuousAt.tendsto.comp tendsto_one_add).norm
  have hbig : Tendsto (fun k : ℕ => ‖h (((1 + 1 / ((k : ℚ) + 1)) : ℚ) : ℝ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    set x : ℚ := 1 + 1 / ((k : ℚ) + 1) with hxdef
    have hxp : (1 : ℚ) ≤ x := by rw [hxdef]; simp; positivity
    have hne : (n : ℚ) * x + 1 ≠ 0 := by positivity
    have hd : x.den = k + 1 := den_one_add k
    have hm := den_moebius_sq γ.1 x (by simpa [hγ] using hne)
    simp only [hγ, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Int.cast_one, Int.cast_zero, Int.cast_natCast] at hm
    have hm' := congrArg (fun z : ℚ => (z : ℂ)) hm
    push_cast at hm'
    have hj : automorphyFactor 0 γ.1 x = 1 := by simp [automorphyFactor]
    rw [heq x hne, hj, mul_one, hm', hd]
    have hA : (1 : ℝ) + 1 ≤ (n : ℝ) * x + 1 := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ x := by exact_mod_cast hxp
      nlinarith
    have hK : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast k.succ_pos
    have hnorm : ‖(v γ : ℂ) * ((((n : ℂ) * x + 1)) ^ 2 * ((k + 1 : ℕ) : ℂ) ^ 2)‖ =
        ((n : ℝ) * x + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        show (n : ℂ) * x + 1 = (((n : ℝ) * x + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hrev := norm_sub_norm_le ((v γ : ℂ) * ((((n : ℂ) * x + 1)) ^ 2 * ((k + 1 : ℕ) : ℂ) ^ 2))
      (((k + 1 : ℕ) : ℂ) ^ 2)
    rw [hnorm, norm_pow, Complex.norm_natCast, norm_sub_rev] at hrev
    simp only [one_mul, add_zero] at *
    push_cast at hrev ⊢
    nlinarith [mul_self_le_mul_self (by linarith : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ (n : ℝ) * x + 1)]
  exact not_tendsto_atTop_of_tendsto_nhds hlim hbig

/-- Non-example. The indicator function of the rational number `1` is no quantum modular form, of
any weight, on any subgroup, with any multiplier. -/
theorem not_isQuantumModularForm_single (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle) :
    ¬ IsQuantumModularForm w Γ v (fun x => if x = 1 then 1 else 0) := by
  rintro ⟨hΓ, -, hf⟩
  obtain ⟨γ, n, hn, hγ⟩ := exists_lower_mem Γ hΓ
  obtain ⟨h, hana, heq⟩ := hf γ
  simp only [hγ, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_one, Int.cast_zero, Int.cast_natCast, one_mul, add_zero] at hana heq
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : h 1 = 1 := by
    have e := heq 1 (by positivity)
    have hne : (1 : ℚ) / ((n : ℚ) * 1 + 1) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (by positivity)]
      linarith
    rw [if_pos rfl, if_neg hne, mul_zero, sub_zero] at e
    simpa using e
  have hmem : ((1 : ℝ)) ∈ {x : ℝ | (n : ℝ) * x + 1 ≠ 0} := by
    show (n : ℝ) * 1 + 1 ≠ 0
    positivity
  have hlim := (hana 1 hmem).continuousAt.tendsto.comp tendsto_one_add
  have hzero : ∀ k : ℕ, h (((1 + 1 / ((k : ℚ) + 1)) : ℚ) : ℝ) = 0 := by
    intro k
    set x : ℚ := 1 + 1 / ((k : ℚ) + 1) with hxdef
    have hx1 : (1 : ℚ) < x := by
      have : (0 : ℚ) < 1 / ((k : ℚ) + 1) := by positivity
      linarith
    have hne : (n : ℚ) * x + 1 ≠ 0 := by positivity
    have hne' : x / ((n : ℚ) * x + 1) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hne]
      nlinarith
    rw [heq x hne, if_neg hx1.ne', if_neg hne', mul_zero, sub_zero]
  have h0 : h 1 = 0 := tendsto_nhds_unique hlim (by
    simp only [Function.comp_def, hzero]
    exact tendsto_const_nhds)
  exact one_ne_zero (h1.symm.trans h0)

/-- Non-example. The indicator of the denominators `≡ 1` modulo `3` is invariant under `Γ₁(3)` where
`cx + d` is positive, whereas at `x` with `cx + d < 0` the new denominator is `≡ -q` for the old
one `q`. So in weight `0` with the multiplier `1` it is no quantum modular form: the period
function of `(1 0; 3 1)` is `1` at `-1` and `0` at points tending to `-1`. -/
theorem not_isQuantumModularForm_den_indicator :
    ¬ IsQuantumModularForm 0 (CongruenceSubgroup.Gamma1 3) (fun _ => 1)
      (fun x => if x.den % 3 = 1 then 1 else 0) := by
  rintro ⟨-, -, hf⟩
  have hg : (⟨!![1, 0; 3, 1], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ)) ∈
      CongruenceSubgroup.Gamma1 3 :=
    (CongruenceSubgroup.Gamma1_mem 3 _).mpr ⟨by simp, by simp, by simpa using by decide⟩
  obtain ⟨h, hana, heq⟩ := hf ⟨_, hg⟩
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul, add_zero, Circle.coe_one] at hana heq
  have hone : h (((-1 : ℚ)) : ℝ) = 1 := by
    rw [heq (-1) (by norm_num), show ((-1 : ℚ) / (3 * -1 + 1)) = 1 / 2 by norm_num]
    simp
  let u : ℕ → ℚ := fun k => -1 - 1 / (3 * ((k : ℚ) + 1))
  have hzero : ∀ k : ℕ, h ((u k : ℚ) : ℝ) = 0 := fun k => by
    have hu : u k = ((-(3 * k + 4) : ℤ) : ℚ) / ((3 * k + 3 : ℤ) : ℚ) := by
      simp only [u]; push_cast; field_simp; ring
    have hu' : u k < -1 := by
      have : (0 : ℚ) < 1 / (3 * ((k : ℚ) + 1)) := by positivity
      simp only [u]; linarith
    have hne : 3 * u k + 1 ≠ 0 := by linarith
    have himage : u k / (3 * u k + 1) = ((3 * k + 4 : ℤ) : ℚ) / ((6 * k + 9 : ℤ) : ℚ) := by
      rw [div_eq_div_iff hne (by push_cast; positivity), hu]
      push_cast
      field_simp
      ring
    have cop : Nat.Coprime (-(3 * k + 4 : ℤ)).natAbs (3 * k + 3 : ℤ).natAbs :=
      Int.isCoprime_iff_gcd_eq_one.1 ⟨-1, -1, by ring⟩
    have cop' : Nat.Coprime (3 * k + 4 : ℤ).natAbs (6 * k + 9 : ℤ).natAbs :=
      Int.isCoprime_iff_gcd_eq_one.1 ⟨-2, 1, by ring⟩
    have d₁ := Rat.den_div_eq_of_coprime (by positivity) cop
    have d₂ := Rat.den_div_eq_of_coprime (by positivity) cop'
    rw [← hu] at d₁
    rw [← himage] at d₂
    rw [heq (u k) hne, if_neg (by omega), if_neg (by omega)]
    simp
  have hu : Tendsto (fun k => ((u k : ℚ) : ℝ)) atTop (𝓝 (((-1 : ℚ)) : ℝ)) := by
    have e := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 3).const_sub (-1 : ℝ)
    rw [zero_div, sub_zero] at e
    simp only [u]
    push_cast
    refine e.congr fun k => ?_
    rw [div_div, mul_comm]
  have hc := (hana _ (by show (3 : ℝ) * _ + 1 ≠ 0; norm_num)).continuousAt.tendsto.comp hu
  simp only [Function.comp_def, hzero, hone] at hc
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hc)

/-- Non-example. The period functions of the constant `1` in weight `0` are constants whatever the
multiplier, yet with the constant multiplier `-1`, which is not multiplicative, it is no quantum
modular form. -/
theorem not_isQuantumModularForm_one (v : (⊤ : Subgroup SL(2, ℤ)) → Circle)
    (hv : (v 1 : ℂ) = -1) : ¬ IsQuantumModularForm 0 ⊤ v (fun _ => 1) := by
  rintro ⟨-, hlaw, -⟩
  have h := hlaw 1 1 0 (by simp) (by simp)
  rw [mul_one, hv] at h
  simp [automorphyFactor] at h
  norm_num at h

/-- Non-example. In weight `1/2` even the zero function is no form with the multiplier `1`, which
is no multiplier system: `(S S)` has the factor `-i` where the factors of `S` multiply to `i`. -/
theorem not_isQuantumModularForm_zero_half :
    ¬ IsQuantumModularForm (1 / 2) (⊤ : Subgroup SL(2, ℤ)) (fun _ => 1) (fun _ => 0) := by
  rintro ⟨-, hlaw, -⟩
  let g : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  have hgg : (g * g).1 = !![-1, 0; 0, -1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [g]
  have h := hlaw ⟨g, Subgroup.mem_top g⟩ ⟨g, Subgroup.mem_top g⟩ (-1) (by simp [g])
    (by show ((g * g).1 1 0 : ℝ) * -1 + (g * g).1 1 1 ≠ 0; simp [hgg])
  change _ * automorphyFactor (1 / 2) (g * g) (-1) = _ at h
  have hc : ((-1 : ℂ)) ^ (-(1 / 2 : ℂ)) = -I := by
    rw [cpow_def_of_ne_zero (by norm_num), log_neg_one,
      show (Real.pi : ℂ) * I * -(1 / 2 : ℂ) = (-Real.pi / 2) * I by ring]
    exact exp_neg_pi_div_two_mul_I
  simp [automorphyFactor, hgg] at h
  simp [g] at h
  norm_num at h hc
  rw [hc] at h
  have := congrArg Complex.im h
  norm_num at this

/-- Property. The weighted action composes: the translate by `γ` of a function, translated by
`δ`, is the translate by `γ δ`. -/
theorem translate_mul {w : ℝ} {Γ : Subgroup SL(2, ℤ)} {v : Γ → Circle} {f : ℚ → ℂ}
    (hf : IsQuantumModularForm w Γ v f) (g : ℚ → ℂ) (γ δ : Γ) {x : ℚ}
    (hδ : EichlerIntegral.moebDen δ.1 x ≠ 0) (hγδ : EichlerIntegral.moebDen (γ.1 * δ.1) x ≠ 0) :
    (v δ : ℂ) * automorphyFactor w δ.1 x *
        ((v γ : ℂ) * automorphyFactor w γ.1 (EichlerIntegral.moeb δ.1 x : ℚ) *
          g (EichlerIntegral.moeb γ.1 (EichlerIntegral.moeb δ.1 x))) =
      (v (γ * δ) : ℂ) * automorphyFactor w (γ * δ).1 x *
        g (EichlerIntegral.moeb (γ.1 * δ.1) x) := by
  have hR : ∀ σ : SL(2, ℤ), EichlerIntegral.moebDen σ x ≠ 0 →
      EichlerIntegral.moebDen σ (x : ℝ) ≠ 0 := fun σ h => by
    rw [← EichlerIntegral.moebDen_ratCast]
    exact_mod_cast h
  have h := hf.2.1 γ δ x (hR _ hδ) (hR _ hγδ)
  rw [h, EichlerIntegral.moeb_mul _ _ _ hδ, EichlerIntegral.moeb_ratCast]
  simp only [EichlerIntegral.moeb, EichlerIntegral.moebDen]
  ring

/-- Non-example. On the trivial subgroup, which has infinite index, the zero function is no quantum
modular form. -/
theorem not_isQuantumModularForm_bot (w : ℝ) (v : (⊥ : Subgroup SL(2, ℤ)) → Circle) :
    ¬ IsQuantumModularForm w (⊥ : Subgroup SL(2, ℤ)) v (fun _ => 0) := by
  rintro ⟨hΓ, -⟩
  obtain ⟨γ, n, hn, hγ⟩ := exists_lower_mem (⊥ : Subgroup SL(2, ℤ)) hΓ
  have h1 : γ.1 = 1 := Subgroup.mem_bot.1 γ.2
  rw [h1] at hγ
  have h2 := congrFun (congrFun hγ 1) 0
  simp at h2
  omega

/-- The factor of the weight `2` is the inverse square of `cx + d`, whatever the branch. -/
theorem automorphyFactor_two (γ : SL(2, ℤ)) (x : ℝ) :
    automorphyFactor 2 γ x = (((((γ.1 1 0 : ℝ) * x + γ.1 1 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have e : ∀ r : ℝ, (r : ℂ) ^ (-((2 : ℝ) : ℂ)) = ((r : ℂ) ^ 2)⁻¹ := fun r => by
    rw [cpow_neg, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  unfold automorphyFactor
  split_ifs <;> rw [e] <;> simp

/-- Example. The square of the denominator plus `1` is a quantum modular form of weight `2` on the
whole modular group, and not modular: its period function is `1 - (cx + d)^(-2)`, real-analytic
outside the pole. -/
theorem isQuantumModularForm_den_sq_add_one :
    IsQuantumModularForm 2 (⊤ : Subgroup SL(2, ℤ)) (fun _ => 1)
      (fun x => (x.den : ℂ) ^ 2 + 1) := by
  refine ⟨inferInstance, fun γ δ x h _ => by
      simpa using multiplier_system_intCast 2 (v := fun _ : (⊤ : Subgroup SL(2, ℤ)) => 1)
        (fun _ _ => (one_mul 1).symm) γ δ x h, fun γ =>
    ⟨fun x => ((1 - (((γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1) ^ 2)⁻¹ : ℝ) : ℂ), ?_, fun x hx => ?_⟩⟩
  · intro x hx
    exact (ofRealCLM.analyticAt _).comp (analyticAt_const.sub
      ((((analyticAt_const.mul analyticAt_id).add analyticAt_const).pow 2).inv
        (pow_ne_zero 2 hx)))
  · have h2 := congrArg (fun z : ℚ => (z : ℂ)) (den_moebius_sq γ.1 x hx)
    push_cast at h2
    have hx' : (γ.1.1 1 0 : ℂ) * x + γ.1.1 1 1 ≠ 0 := by exact_mod_cast hx
    beta_reduce
    rw [automorphyFactor_two, Circle.coe_one, one_mul, h2]
    push_cast
    field_simp
    ring

/-- Non-example. For the square of the denominator plus `1` and `γ = (1 0; 1 1)` no period
function is continuous at the pole `-1`, and none is identically zero. -/
theorem not_continuousAt_den_sq_add_one :
    ¬ ∃ h : ℝ → ℂ, (ContinuousAt h (-1) ∨ h = 0) ∧ ∀ x : ℚ, x + 1 ≠ 0 →
      h x = ((x.den : ℂ) ^ 2 + 1) -
        automorphyFactor 2 ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩ x *
          (((x / (x + 1)).den : ℂ) ^ 2 + 1) := by
  rintro ⟨h, hc, heq⟩
  set γ : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩ with hγ
  have hval : ∀ k : ℕ, h ((-1 + 1 / ((k : ℚ) + 1) : ℚ) : ℝ) = 1 - ((k : ℂ) + 1) ^ 2 := by
    intro k
    set x : ℚ := -1 + 1 / ((k : ℚ) + 1) with hxdef
    have hx1 : x + 1 = 1 / ((k : ℚ) + 1) := by rw [hxdef]; ring
    have hne : x + 1 ≠ 0 := by rw [hx1]; positivity
    have hm : (((x / (x + 1)).den : ℚ)) ^ 2 = (x + 1) ^ 2 * (x.den : ℚ) ^ 2 := by
      have h0 := den_moebius_sq γ x (by simpa [hγ] using hne)
      simpa [hγ] using h0
    have h2 := congrArg (fun z : ℚ => (z : ℂ)) hm
    push_cast at h2
    rw [heq x hne, h2, automorphyFactor_two]
    have hne' : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hne
    have hx1' : (x : ℂ) + 1 = 1 / ((k : ℂ) + 1) := by
      have := congrArg (fun z : ℚ => (z : ℂ)) hx1
      push_cast at this
      exact this
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [hγ, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Int.cast_one, one_mul]
    push_cast
    rw [hx1']
    field_simp
    ring
  rcases hc with hc | hc
  · have hlim := (hc.tendsto.comp (show Tendsto
        (fun k : ℕ => ((-1 + 1 / ((k : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 (-1)) by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (-1)
      simpa using h0)).norm
    refine not_tendsto_atTop_of_tendsto_nhds hlim ?_
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards with k
    rw [Function.comp_apply, hval k]
    have h1 := norm_sub_norm_le (((k : ℂ) + 1) ^ 2) 1
    rw [norm_sub_rev, norm_one, norm_pow, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast] at h1
    push_cast at h1 ⊢
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have h1 := hval 1
    rw [hc] at h1
    norm_num at h1

/-- Non-example. A corner is no quantum modular form of weight `0`: the period functions of
`x ↦ |x - 1|` are continuous near `1` but not real-analytic there. -/
theorem not_isQuantumModularForm_abs (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle) :
    ¬ IsQuantumModularForm 0 Γ v (fun x => ((|x - 1| : ℚ) : ℂ)) := by
  rintro ⟨hΓ, -, hf⟩
  obtain ⟨γ, n, hn, hγ⟩ := exists_lower_mem Γ hΓ
  obtain ⟨h, hana, heq⟩ := hf γ
  simp only [hγ, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_one, Int.cast_zero, Int.cast_natCast, one_mul, add_zero] at hana heq
  have hmem : ((1 : ℝ)) ∈ {x : ℝ | (n : ℝ) * x + 1 ≠ 0} := by
    show (n : ℝ) * 1 + 1 ≠ 0
    positivity
  let a : ℝ → ℂ := fun x => (v γ : ℂ) * ((((n : ℝ) - 1) * x + 1) / ((n : ℝ) * x + 1) : ℝ)
  let φ : ℝ → ℂ := fun x => h x + a x
  have hφd : DifferentiableAt ℝ φ 1 := by
    refine (hana 1 hmem).differentiableAt.add (DifferentiableAt.const_mul ?_ _)
    exact ofRealCLM.differentiableAt.comp 1
      (DifferentiableAt.div (by fun_prop) (by fun_prop) hmem)
  have hφ : ∀ x : ℚ, 0 ≤ x → φ x = ((|x - 1| : ℚ) : ℂ) := by
    intro x hx
    have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hne : (n : ℚ) * x + 1 ≠ 0 := by positivity
    have habs : |x / ((n : ℚ) * x + 1) - 1| = (((n : ℚ) - 1) * x + 1) / ((n : ℚ) * x + 1) := by
      have hle : x / ((n : ℚ) * x + 1) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one (by positivity)]
        nlinarith
      rw [abs_of_nonpos hle]
      field_simp
      ring
    have hj : automorphyFactor 0 γ.1 x = 1 := by simp [automorphyFactor]
    simp only [φ, a]
    rw [heq x hne, hj, mul_one, habs]
    push_cast
    ring
  have hd := hφd.hasDerivAt.tendsto_slope
  have h0 : φ 1 = 0 := by simpa using hφ 1 zero_le_one
  have hseq : ∀ ε : ℚ, ε = 1 ∨ ε = -1 →
      Tendsto (fun k : ℕ => slope φ 1 (((1 + ε / ((k : ℚ) + 2)) : ℚ) : ℝ)) atTop
        (𝓝 (deriv φ 1)) := by
    intro ε hε
    refine hd.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
    · have h1 : Tendsto (fun k : ℕ => (ε : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using h1.const_add 1
    · have h2 : (ε : ℝ) / ((k : ℝ) + 2) ≠ 0 := by
        rcases hε with rfl | rfl <;> norm_num <;> positivity
      simpa using h2
  have hslope : ∀ ε : ℚ, ε = 1 ∨ ε = -1 → ∀ k : ℕ,
      slope φ 1 (((1 + ε / ((k : ℚ) + 2)) : ℚ) : ℝ) = (ε : ℂ) := by
    intro ε hε k
    have hk : (0 : ℚ) < 1 / ((k : ℚ) + 2) := by positivity
    have hx : (0 : ℚ) ≤ 1 + ε / ((k : ℚ) + 2) := by
      have : (1 : ℚ) / ((k : ℚ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
      rcases hε with rfl | rfl <;> rw [show ∀ t : ℚ, t / ((k : ℚ) + 2) = t * (1 / ((k : ℚ) + 2))
        from fun t => by ring] <;> linarith
    rw [slope_def_module, hφ _ hx, h0, sub_zero]
    have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    have habs : |1 + ε / ((k : ℚ) + 2) - 1| = 1 / ((k : ℚ) + 2) := by
      rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℚ) < (k : ℚ) + 2 by positivity)]
      rcases hε with rfl | rfl <;> norm_num
    rw [habs]
    rcases hε with rfl | rfl <;> push_cast <;> simp <;> field_simp
  have e1 := tendsto_nhds_unique (hseq 1 (Or.inl rfl))
    (tendsto_const_nhds.congr fun k => (hslope 1 (Or.inl rfl) k).symm)
  have e2 := tendsto_nhds_unique (hseq (-1) (Or.inr rfl))
    (tendsto_const_nhds.congr fun k => (hslope (-1) (Or.inr rfl) k).symm)
  rw [e1] at e2
  norm_num at e2

/-- Property. The multiplier is forced: if the square of the denominator is a quantum modular
form of weight `2`, its multiplier is the trivial character. -/
theorem multiplier_eq_one_of_den_sq (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle)
    (hf : IsQuantumModularForm 2 Γ v (fun x => (x.den : ℂ) ^ 2)) (γ : Γ) : v γ = 1 := by
  obtain ⟨h, hana, heq⟩ := hf.2.2 γ
  obtain ⟨m, hm⟩ : ∃ m : ℤ, γ.1.1 1 0 * m + γ.1.1 1 1 ≠ 0 := by
    by_cases hd : γ.1.1 1 1 = 0
    · refine ⟨1, fun h0 => ?_⟩
      have hdet := γ.1.2
      rw [Matrix.det_fin_two] at hdet
      rw [hd, mul_one, add_zero] at h0
      rw [h0, hd] at hdet
      simp at hdet
    · exact ⟨0, by simpa using hd⟩
  have hmR : (γ.1.1 1 0 : ℝ) * m + γ.1.1 1 1 ≠ 0 := by exact_mod_cast hm
  have hlim : Tendsto (fun k : ℕ => (((m : ℚ) + 1 / ((k : ℚ) + 1) : ℚ) : ℝ)) atTop (𝓝 (m : ℝ)) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (m : ℝ)
    simpa using h0
  have hev : ∀ᶠ k : ℕ in atTop,
      (((m : ℚ) + 1 / ((k : ℚ) + 1) : ℚ) : ℝ) ∈
        {x : ℝ | (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 ≠ 0} :=
    hlim.eventually ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hmR)
  have hden : ∀ k : ℕ, ((m : ℚ) + 1 / ((k : ℚ) + 1)).den = k + 1 := by
    intro k
    rw [show (m : ℚ) + 1 / ((k : ℚ) + 1) = (((m * ((k : ℤ) + 1) + 1 : ℤ)) : ℚ) /
      (((k : ℤ) + 1 : ℤ) : ℚ) by push_cast; field_simp]
    have hcop : IsCoprime (m * ((k : ℤ) + 1) + 1) ((k : ℤ) + 1) := ⟨1, -m, by ring⟩
    have := Rat.den_div_eq_of_coprime (by omega : (0 : ℤ) < (k : ℤ) + 1)
      (Int.isCoprime_iff_gcd_eq_one.1 hcop)
    omega
  by_contra hv
  have hv' : (1 : ℂ) - (v γ : ℂ) ≠ 0 := fun h0 => hv (Circle.ext (sub_eq_zero.1 h0).symm)
  refine not_tendsto_atTop_of_tendsto_nhds ((hana _ hmR).continuousAt.tendsto.comp hlim).norm ?_
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (norm_pos_iff.2 hv') tendsto_natCast_atTop_atTop)
  filter_upwards [hev] with k hk
  have hk' : (γ.1.1 1 0 : ℚ) * ((m : ℚ) + 1 / ((k : ℚ) + 1)) + γ.1.1 1 1 ≠ 0 := by
    intro h0
    apply hk
    have := congrArg (fun z : ℚ => (z : ℝ)) h0
    push_cast at this ⊢
    exact this
  have h2 := congrArg (fun z : ℚ => (z : ℂ)) (den_moebius_sq γ.1 _ hk')
  push_cast at h2
  have hne : (γ.1.1 1 0 : ℂ) * (((m : ℚ) + 1 / ((k : ℚ) + 1) : ℚ) : ℂ) + γ.1.1 1 1 ≠ 0 := by
    exact_mod_cast hk'
  have e : h (((m : ℚ) + 1 / ((k : ℚ) + 1) : ℚ) : ℝ) = (1 - (v γ : ℂ)) * ((k : ℂ) + 1) ^ 2 := by
    rw [heq _ hk', automorphyFactor_two]
    push_cast at hne ⊢
    rw [h2, hden k]
    push_cast
    rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hne)]
    ring
  rw [Function.comp_apply, e, norm_mul, norm_pow, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by
    push_cast; rfl, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  push_cast
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open EichlerIntegral in
/-- Example. Fractional weight: the radial limits of `∑ n χ(n) exp (2πiτn²/24)`, with `χ` the odd
character of conductor `12` of the trefoil, are a quantum modular form of weight `3/2` on a
congruence subgroup, with roots of unity as multipliers; the value at `0` is `-2`. -/
theorem exists_isQuantumModularForm_trefoil :
    ∃ (f : ℚ → ℂ) (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
      (∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
        exp (2 * Real.pi * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x))) ∧
      f 0 = -2 ∧ IsQuantumModularForm (3 / 2) Γ v f ∧ ∀ γ, IsOfFinOrder (v γ) := by
  have hco : Nat.Coprime 2 3 := by norm_num
  choose f hf using fun x : ℚ => exists_tendsto_torusEichler le_rfl (by norm_num : 2 ≤ 3) hco x
  have : NeZero (4 * 2 * 3) := ⟨by norm_num⟩
  obtain ⟨ε, hε, hmod, hlaw⟩ := exists_quantum_modular_torus le_rfl (by norm_num : 2 ≤ 3) hco hf
  obtain ⟨Γ, v, hv, hord⟩ := exists_isQuantumModularForm (k := 3) hε hmod hlaw
  refine ⟨f, Γ, v, fun x => by convert hf x using 7; norm_num, ?_, by simpa using hv, hord⟩
  have hu : Tendsto (fun y : ℝ => 2 * Real.pi * y) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun y (hy : (0 : ℝ) < y) =>
        Set.mem_Ioi.2 (by positivity)⟩
  have hpre : Tendsto (fun y : ℝ => exp (-(Real.pi * y / 12 : ℂ))) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun y : ℝ => exp (-(Real.pi * y / 12 : ℂ))).tendsto'
      0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have hlim := (hpre.mul (((tendsto_strange IsPrimitiveRoot.one one_pos).comp hu).const_mul (-2)))
  refine tendsto_nhds_unique (hf 0) ?_
  convert hlim using 1
  · funext y
    simp only [Function.comp_apply, ← mul_assoc, ← tsum_mul_left, one_mul]
    refine tsum_congr fun n => ?_
    have hsign : (torusSign 2 3 n : ℤ) = sign12 n := by
      simp only [torusSign, residueInd, sign12]
      split_ifs <;> omega
    rw [hsign]
    by_cases hn : sign12 n = 0
    · simp [hn]
    have h := sq_sub_one_div_mul hn
    have h' : (24 : ℂ) * ((n * n - 1) / 24 : ℕ) + 1 = (n : ℂ) * n := by exact_mod_cast h
    rw [← exp_nat_mul, show ∀ a b c d : ℂ, a * -2 * -(1 / 2) * b * c * d = b * c * (a * d) by
      intros; ring, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (Real.pi * y / 12 : ℂ) * h' + (Real.pi * y * (n : ℂ) ^ 2 / 12) * I_sq
  · simp

open EichlerIntegral in
/-- Value. The radial limit of the trefoil at `a/N` is
`-(L/2) ∑ χ(k) exp (2πi a k²/(24N)) B₂(k/L)` over the period `L = 12 N`, `B₂(t) = t² - t + 1/6`. -/
theorem tendsto_trefoil_bernoulli (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      exp (2 * Real.pi * I * ((((a : ℚ) / N : ℚ) : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0)
      (𝓝 (-((12 * N : ℂ) / 2) * ∑ k ∈ Finset.range (12 * N), (torusSign 2 3 k : ℂ) *
        exp (2 * Real.pi * I * a * (k : ℂ) ^ 2 / (24 * N)) *
          (((k : ℂ) / (12 * N)) ^ 2 - (k : ℂ) / (12 * N) + 1 / 6))) := by
  convert tendsto_trefoil_div a hN using 2
  have h0 := congrArg (fun z : ℂ => z * ((12 * N : ℂ) ^ 2 / 6)) (sum_trefoilCoeff a hN)
  simp only [zero_mul, Finset.sum_mul, trefoilCoeff] at h0
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.mul_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ k ∈ Finset.range (12 * N), (torusSign 2 3 k : ℂ) *
        exp (2 * Real.pi * I * a * (k : ℂ) ^ 2 / (24 * N)) * ((12 * N : ℂ) ^ 2 / 6) *
          (-(1 / (24 * N))) := Finset.sum_congr rfl fun k _ => by
            simp only [trefoilCoeff]; field_simp; ring
    _ = 0 := by rw [← Finset.sum_mul, h0, zero_mul]

open EichlerIntegral in
/-- Property. A quantum modular form need have no continuity: the radial limits of the trefoil
agree with no function continuous at `0` on the rational numbers near `0`. -/
theorem trefoil_not_continuous {f : ℚ → ℂ}
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      exp (2 * Real.pi * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x)))
    (g : ℝ → ℂ) (hg : ContinuousAt g 0) :
    ¬ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : ℚ, (x : ℝ) = r → f x = g r :=
  trefoil_not_continuousAt_zero hf hg

/-- Non-example. A flat bump is no quantum modular form of weight `0`: the period functions of
`x ↦ exp (-1/(x - 1))`, zero for `x ≤ 1`, are smooth near `1` but not real-analytic there. -/
theorem not_isQuantumModularForm_flat (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle) :
    ¬ IsQuantumModularForm 0 Γ v (fun x => ((expNegInvGlue ((x : ℝ) - 1) : ℝ) : ℂ)) := by
  rintro ⟨hΓ, -, hf⟩
  obtain ⟨γ, n, hn, hγ⟩ := exists_lower_mem Γ hΓ
  obtain ⟨h, hana, heq⟩ := hf γ
  simp only [hγ, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_one, Int.cast_zero, Int.cast_natCast, one_mul, add_zero] at hana heq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem : ((1 : ℝ)) ∈ {x : ℝ | (n : ℝ) * x + 1 ≠ 0} := by
    show (n : ℝ) * 1 + 1 ≠ 0
    positivity
  have hval : ∀ x : ℚ, 0 < x → h x = ((expNegInvGlue ((x : ℝ) - 1) : ℝ) : ℂ) := by
    intro x hx
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    rw [heq x (by positivity)]
    have hle : ((x / ((n : ℚ) * x + 1) : ℚ) : ℝ) - 1 ≤ 0 := by
      push_cast
      rw [sub_nonpos, div_le_one (by positivity)]
      nlinarith
    rw [expNegInvGlue.zero_of_nonpos hle]
    simp
  let φ : ℝ → ℂ := fun x => ((expNegInvGlue (x - 1) : ℝ) : ℂ)
  have hφc : Continuous φ :=
    continuous_ofReal.comp (expNegInvGlue.contDiff (n := 0).continuous.comp (by fun_prop))
  have hIoo : Set.Ioo (1 / 2 : ℝ) 2 ⊆ {x : ℝ | (n : ℝ) * x + 1 ≠ 0} := fun x hx => by
    have : (0 : ℝ) < x := lt_trans (by norm_num) hx.1
    show (n : ℝ) * x + 1 ≠ 0
    positivity
  -- equality on rational points extends to the interval
  have heqOn : Set.EqOn h φ (Set.Ioo (1 / 2 : ℝ) 2) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ioo (1 / 2 : ℝ) 2 ∩ Set.range ((↑) : ℚ → ℝ)) ?_
      (hana.continuousOn.mono hIoo) hφc.continuousOn Set.inter_subset_left
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
    rintro _ ⟨hq, q, rfl⟩
    exact hval q (by exact_mod_cast lt_trans (by norm_num : (0:ℝ) < 1/2) hq.1)
  have hflat : AnalyticOnNhd ℝ φ (Set.Ioo (1 / 2 : ℝ) 2) := fun x hx =>
    ((hana x (hIoo hx)).congr (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heqOn))
  have hzero := hflat.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
    (z₀ := 3 / 4) (by constructor <;> norm_num) ?_ (show (3 / 2 : ℝ) ∈ _ by constructor <;> norm_num)
  · simp only [φ, Pi.zero_apply, ofReal_eq_zero] at hzero
    exact (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2 - 1)).ne' hzero
  · filter_upwards [Iio_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)] with x hx
    simp [φ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (le_of_lt hx))]

/-- Example. Weight `1` with a multiplier that is not real: for the odd character `χ` modulo `5`
with `χ 2 = i`, the function `x ↦ q χ(q)`, `q` the denominator of `x`, is a quantum modular form on
`Γ₀(5)` with the multiplier `γ ↦ conj (χ d)`; it is exactly modular. -/
theorem exists_isQuantumModularForm_character :
    let χ : ZMod 5 → ℂ := ![0, 1, I, -I, -1]
    ∃ v : CongruenceSubgroup.Gamma0 5 → Circle, (∀ γ : CongruenceSubgroup.Gamma0 5, (v γ : ℂ) = conj (χ (γ.1.1 1 1 : ℤ))) ∧
      IsQuantumModularForm 1 (CongruenceSubgroup.Gamma0 5) v (fun x => (x.den : ℂ) * χ x.den) := by
  intro χ
  have h0 : χ 0 = 0 := rfl
  have h1 : χ 1 = 1 := rfl
  have h2 : χ 2 = I := rfl
  have h3 : χ 3 = -I := rfl
  have h4 : χ 4 = -1 := rfl
  have hall : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  have hneg : ∀ a, χ (-a) = -χ a := fun a => by
    rcases hall a with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;>
      simp [h0, h1, h2, h3, h4]
  have hmul : ∀ a b, χ (a * b) = χ a * χ b := fun a b => by
    rcases hall a with rfl | rfl | rfl | rfl | rfl <;>
      rcases hall b with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;>
        simp [h0, h1, h2, h3, h4]
  have hnorm : ∀ a, a ≠ 0 → ‖χ a‖ = 1 := fun a ha => by
    rcases hall a with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hd : ∀ γ : CongruenceSubgroup.Gamma0 5, ((γ.1.1 1 1 : ℤ) : ZMod 5) ≠ 0 := fun γ h0 => by
    have hc := CongruenceSubgroup.Gamma0_mem.1 γ.2
    have hdet := congrArg (fun z : ℤ => (z : ZMod 5)) γ.1.2
    rw [Matrix.det_fin_two] at hdet
    push_cast at hdet
    rw [h0, hc] at hdet
    simp at hdet
    exact absurd hdet (by decide)
  let v : CongruenceSubgroup.Gamma0 5 → Circle := fun γ => ⟨conj (χ (γ.1.1 1 1 : ℤ)),
    mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_conj]; exact hnorm _ (hd γ))⟩
  refine ⟨v, fun γ => rfl, inferInstance, fun γ δ x h _ => ?_,
    fun γ => ⟨fun _ => 0, analyticOnNhd_const, fun x hx => ?_⟩⟩
  · have hv : ∀ γ δ, v (γ * δ) = v γ * v δ := fun γ δ => Circle.ext ?_
    · simpa using multiplier_system_intCast 1 hv γ δ x h
    show conj (χ _) = conj (χ _) * conj (χ _)
    rw [← map_mul, ← hmul]
    congr 2
    show (((γ.1 * δ.1).1 1 1 : ℤ) : ZMod 5) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add,
      Int.cast_mul, Int.cast_mul, CongruenceSubgroup.Gamma0_mem.1 γ.2, zero_mul, zero_add]
  set a := γ.1.1 0 0; set b := γ.1.1 0 1; set c := γ.1.1 1 0; set d := γ.1.1 1 1
  set y : ℚ := ((a : ℚ) * x + b) / ((c : ℚ) * x + d) with hy
  -- `den y = ± (c num x + d den x)`
  set B : ℤ := c * x.num + d * x.den with hB
  have hBq : (B : ℚ) = ((c : ℚ) * x + d) * x.den := by
    rw [hB]; push_cast; linear_combination (c : ℚ) * (Rat.mul_den_eq_num x).symm
  have hsq : ((y.den : ℤ)) ^ 2 = B ^ 2 := by
    have h := den_moebius_sq γ.1 x hx
    rw [← mul_pow, ← hBq] at h
    exact_mod_cast h
  have hχB : χ (B : ℤ) = χ (d : ℤ) * χ x.den := by
    rw [← hmul, hB]
    have hc : (c : ZMod 5) = 0 := CongruenceSubgroup.Gamma0_mem.1 γ.2
    push_cast [hc]
    simp
  have hfy : (y.den : ℂ) * χ y.den = (B : ℂ) * (χ (d : ℤ) * χ x.den) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · have e : ((y.den : ℤ) : ZMod 5) = (B : ZMod 5) := by rw [h]
      rw [Int.cast_natCast] at e
      have e' : (y.den : ℂ) = (B : ℂ) := by exact_mod_cast h
      rw [e, e', hχB]
    · have e : ((y.den : ℤ) : ZMod 5) = -(B : ZMod 5) := by rw [h]; push_cast; rfl
      rw [Int.cast_natCast] at e
      have e' : (y.den : ℂ) = -(B : ℂ) := by exact_mod_cast h
      rw [e, e', hneg, hχB]; ring
  have hj : automorphyFactor 1 γ.1 x = (((c : ℂ) * x + d))⁻¹ := by
    unfold automorphyFactor
    split_ifs <;> simp [cpow_neg_one]
    all_goals rfl
  have hBc : (B : ℂ) = ((c : ℂ) * x + d) * x.den := by exact_mod_cast hBq
  have hne : (c : ℂ) * x + d ≠ 0 := by exact_mod_cast hx
  have hχd : conj (χ (d : ℤ)) * χ (d : ℤ) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hnorm _ (hd γ)]; simp
  show (0 : ℂ) = _ - conj (χ (d : ℤ)) * automorphyFactor 1 γ.1 x * ((y.den : ℂ) * χ y.den)
  rw [hfy, hj, hBc]
  field_simp
  linear_combination ((x.den : ℂ) * χ x.den) * hχd

end QuantumModular.FormSanity
