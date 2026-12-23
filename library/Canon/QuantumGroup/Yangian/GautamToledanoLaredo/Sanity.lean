/-
Tests of the action of Gautam and Toledano Laredo on the evaluation modules of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignCentral
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignWeight
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwoDouble
import Canon.Lemmas.SpecialFunctions.RegularisedProduct
import Canon.Lemmas.QuantumGroup.Yangian.LoopEvalSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.TrivialActions
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Canon.Analysis.RationalSeries.Sanity
import Canon.QuantumGroup.Yangian.Poles.Sanity
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecificLimits.Normed
import Canon.Lemmas.QuantumGroup.Yangian.ScaledSlTwo

/-!
# Tests of the action of Gautam and Toledano Laredo

With the constants `Γ(ħ)` the evaluation module at `a` of the Yangian of `𝔰𝔩₂` goes to the
evaluation module at `exp(2πia)` of the quantum loop algebra at `q = exp(πiħ)`, and not to the one
at `-exp(2πia)`; with the constants `2Γ(ħ)`, `Γ(ħ)/2` the identification is rescaled by `diag(1, 2)`.
For the symmetrizer `2` the constants and the regularisation see `ħ d_i` in place of `ħ`.  The trivial
line goes to the trivial line, and to no other line with vanishing currents.  On every non-congruent
module the formulas define an action and determine it, and the weights of the Yangian are those of the
loop algebra.
-/

noncomputable section

namespace GTLActionTests

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo YangianEvalSlTwoDouble LoopEvalSlTwo
  RegularisedProduct

/-! ### The evaluation modules -/

variable {h a : ℂ}

/-- The field `ξ(u)` on the evaluation module. -/
theorem xiField_eval {u : ℂ} (hu : u ≠ a) :
    xiField CartanDatum.slTwo h (Eval h a) 0 u =
      evalDiag h a ![(u - a + h) / (u - a), (u - a - h) / (u - a)] := by
  have h0 : u - a ≠ 0 := sub_ne_zero.2 hu
  rw [xiField, show xiOp CartanDatum.slTwo h (Eval h a) 0 = _ from funext fun r => xiOp_eval r,
    RationalSeries.value_pow_smul a _ hu, smul_smul, ← map_smul, ← map_one (evalEnd h a),
    ← map_add]
  refine congrArg (evalEnd h a) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp
  all_goals ring

/-- The field `x^±(u)` on the evaluation module. -/
theorem xField_eval (s : Bool) {u : ℂ} (hu : u ≠ a) :
    xField CartanDatum.slTwo h (Eval h a) s 0 u =
      (h / (u - a)) • evalEnd h a (if s then !![0, 1; 0, 0] else !![0, 0; 1, 0]) := by
  rw [xField, show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r,
    RationalSeries.value_pow_smul a _ hu, smul_smul, div_eq_mul_inv]

/-- A product of fields `ξ(u)` on the evaluation module. -/
theorem xiField_prod {ι : Type} (l : List ι) (g : ι → ℂ) (hg : ∀ n ∈ l, g n ≠ a) :
    (l.map fun n => xiField CartanDatum.slTwo h (Eval h a) 0 (g n)).prod =
      evalDiag h a ![(l.map fun n => (g n - a + h) / (g n - a)).prod,
        (l.map fun n => (g n - a - h) / (g n - a)).prod] := by
  rw [List.map_congr_left fun n hn => xiField_eval (hg n hn)]
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [← map_one (evalDiag h a)]
    congr 1
    ext j
    fin_cases j <;> simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih fun n hn => hg n (List.mem_cons_of_mem _ hn), ← map_mul]
    congr 1
    ext j
    fin_cases j <;> simp

/-- A symmetric product, regrouped around its middle factor. -/
theorem prod_symm (f : ℂ → ℂ) (u : ℂ) (N : ℕ) :
    ((List.range N).map fun n : ℕ => f (u + 1 * ((n : ℂ) + 1))).prod * f u *
        ((List.range N).map fun n : ℕ => f (u + -1 * ((n : ℂ) + 1))).prod =
      f u * ∏ j ∈ Finset.range N, f (u + ((j : ℂ) + 1)) * f (u + -((j : ℂ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Finset.prod_range_succ, one_mul, neg_one_mul]
    simp only [one_mul, neg_one_mul] at ih
    linear_combination (f (u + ((N : ℂ) + 1)) * f (u + -((N : ℂ) + 1))) * ih

/-- The poles of `x^±(u)` on the evaluation module. -/
theorem xOp_poles (s : Bool) :
    RationalSeries.poles (xOp CartanDatum.slTwo h (Eval h a) s 0) = {a} := by
  rw [show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r]
  cases s
  · exact RationalSeries.Sanity.poles_geometric a (evalEnd_ne_zero 1 0 (by simp))
  · exact RationalSeries.Sanity.poles_geometric a (evalEnd_ne_zero 0 1 (by simp))

/-- Near the pole the coefficient of `g^±(u) x^±(u)` is a quotient of Gamma values times a simple
pole. -/
theorem gxCoeff_eval (s : Bool) (m : ℂ) (φ : Module.Dual ℂ (Eval h a)) (v : Eval h a)
    (hm : unitOp h a s v = 0 ∨ m = -sgn s) {z : ℂ} (hza : z ≠ a)
    (hw : ∀ n : ℕ, sgn s * (z - a) + n + 1 ≠ 0)
    (hwh : ∀ n : ℕ, sgn s * (z - a) + h + n + 1 ≠ 0) :
    gxCoeff CartanDatum.slTwo h s 0 m φ v z =
      Complex.Gamma (1 + sgn s * (z - a)) / Complex.Gamma (1 + sgn s * (z - a) + h) *
        (h / (z - a) * φ (unitOp h a s v)) := by
  refine Filter.Tendsto.limUnder_eq ?_
  have hg : ∀ (N : ℕ) (n : ℕ), n ∈ List.range N → z + sgn s * ((n : ℂ) + 1) ≠ a := by
    intro N n _ e
    refine hw n ?_
    cases s <;> simp [sgn] at e ⊢
    · linear_combination -e
    · linear_combination e
  have happ : ∀ N : ℕ, φ (shiftedProduct CartanDatum.slTwo h (Eval h a) 0 z (sgn s) N
      (xField CartanDatum.slTwo h (Eval h a) s 0 z v)) =
      (∏ n ∈ Finset.range N, (sgn s * (z - a) + h + n + 1) / (sgn s * (z - a) + n + 1)) *
        (h / (z - a) * φ (unitOp h a s v)) := by
    intro N
    rw [shiftedProduct, xiField_prod _ _ (hg N), xField_eval s hza, LinearMap.smul_apply, map_smul, map_smul,
      ← Module.End.mul_apply, evalDiag_unitOp, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul]
    have hp : (if s then
        ((List.range N).map fun n : ℕ =>
          (z + sgn s * (n + 1) - a + h) / (z + sgn s * (n + 1) - a)).prod
        else ((List.range N).map fun n : ℕ =>
          (z + sgn s * (n + 1) - a - h) / (z + sgn s * (n + 1) - a)).prod) =
        ∏ n ∈ Finset.range N, (sgn s * (z - a) + h + n + 1) / (sgn s * (z - a) + n + 1) := by
      cases s <;> rw [Finset.prod_eq_multiset_prod, Finset.range_val, Multiset.range,
        Multiset.map_coe, Multiset.prod_coe] <;> simp [sgn] <;>
        refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
      · rw [← neg_div_neg_eq]
        congr 1 <;> ring
      · congr 1 <;> ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp]
    ring
  rcases hm with hm | hm
  · simp [happ, hm]
  · refine ((tendsto_regularisedProduct _ h hw hwh).mul_const
      (h / (z - a) * φ (unitOp h a s v))).congr fun N => ?_
    rw [happ, mul_assoc]
    congr 2
    have e : sgn s * (h * 1 * (-sgn s + 2 * sgn s)) = h := by cases s <;> simp [sgn] <;> ring
    rw [hm, show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, e]

/-- Away from the line of its pole the monodromy on the evaluation module is a quotient of two
linear functions of `y = exp(2πi(u - a))` on each of the two weight lines. -/
theorem monodromyCoeff_eval (φ : Module.Dual ℂ (Eval h a)) (v : Eval h a) {u : ℂ}
    (him : u.im ≠ a.im) :
    monodromyCoeff CartanDatum.slTwo h 0 φ v u =
      ((qOf h : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u - a)) - (qOf h : ℂ)⁻¹) /
          (Complex.exp (2 * Real.pi * Complex.I * (u - a)) - 1) *
          (coord v 0 * φ (topVector h a)) +
        ((qOf h : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (u - a)) - (qOf h : ℂ)) /
          (Complex.exp (2 * Real.pi * Complex.I * (u - a)) - 1) *
          (coord v 1 * φ (bottomVector h a)) := by
  set Q : ℂ := (qOf h : ℂ) with hQ
  have him' : (u - a).im ≠ 0 := by simpa [sub_eq_zero] using him
  have htop := tendsto_monodromy (u - a) h him'
  have hbot := tendsto_monodromy (u - a) (-h) him'
  rw [sin_div_sin] at htop hbot
  refine Filter.Tendsto.limUnder_eq ?_
  have hlim := (htop.mul_const (coord v 0 * φ (topVector h a))).add
    (hbot.mul_const (coord v 1 * φ (bottomVector h a)))
  have eQ : (Complex.exp (Real.pi * Complex.I * -h)) = Q⁻¹ := by
    rw [hQ, Units.val_mk0, ← Complex.exp_neg]; congr 1; ring
  rw [eQ, inv_inv] at hlim
  refine hlim.congr fun N => ?_
  rw [shiftedProduct, shiftedProduct,
    xiField_prod _ _ fun n _ e => him (by simpa using congrArg Complex.im e),
    xiField_prod _ _ fun n _ e => him (by simpa using congrArg Complex.im e),
    xiField_eval (fun e => him (congrArg Complex.im e)), ← map_mul, ← map_mul, dual_evalDiag]
  simp only [Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e₁ := prod_symm (fun x => (x - a + h) / (x - a)) u N
  have e₂ := prod_symm (fun x => (x - a - h) / (x - a)) u N
  rw [e₁, e₂]
  congr 2 <;> ring_nf

/-- The central element acts trivially on the evaluation module. -/
theorem cHalf_eval (hh : ∀ n : ℤ, h ≠ n) (w : LoopEval hh a) :
    QuantumAffine.cHalf CartanDatum.slTwo (qOf h) 1 • w = w := by
  have e : QuantumAffine.evalRep CartanDatum.slTwo (qOf h) (alphaOf a) (qPow_ne hh)
      (QuantumAffine.cHalf CartanDatum.slTwo (qOf h) 1) = 1 := by
    simp [QuantumAffine.evalRep, QuantumAffine.cHalf, QuantumAffine.freeC, QuantumAffine.evalGen]
  obtain ⟨v, rfl⟩ := (evalEquiv hh a a).surjective w
  refine (evalEquiv hh a a).symm.injective ?_
  rw [evalEquiv_smul, e, map_one, LinearEquiv.symm_apply_apply]
  rfl

/-- The operators `X^±_k` on the evaluation module are the residues at `a`. -/
theorem apply_x_eval (hh : ∀ n : ℤ, h ≠ n) (s : Bool) (i : Fin 1) (k : ℤ) (m : ℂ) (v : Eval h a)
    (hv : xi CartanDatum.slTwo h i 0 • v = ((CartanDatum.slTwo.d i : ℂ) * m) • v)
    (φ : Module.Dual ℂ (Eval h a)) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      φ ((evalEquiv hh a a).symm (QuantumAffine.x CartanDatum.slTwo (qOf h) (if s then 1 else -1) i k •
        evalEquiv hh a a v)) = Complex.Gamma h *
        ∑ᶠ p ∈ RationalSeries.poles (xOp CartanDatum.slTwo h (Eval h a) s i),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
            Complex.exp (2 * Real.pi * Complex.I * k * z) *
              gxCoeff CartanDatum.slTwo h s i m φ v z := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h0 : h ≠ 0 := by simpa using hh 0
  have hv' : xiOp CartanDatum.slTwo h (Eval h a) 0 0 v = m • v := by
    refine hv.trans ?_
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul]
  have hm := unitOp_eq_zero_or_eigenvalue s m v hv'
  obtain ⟨δ, hδ, hδh⟩ : ∃ δ > (0 : ℝ), ∀ x : ℂ, ‖x - h‖ < δ → x ∈ Complex.integerComplement := by
    have hmem : h ∈ Complex.integerComplement := fun ⟨n, hn⟩ => hh n hn.symm
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Complex.isOpen_compl_range_intCast h hmem
    exact ⟨δ, hδ, fun x hx => hsub (by rwa [Metric.mem_ball, dist_eq_norm])⟩
  have hsg : sgn s = 1 ∨ sgn s = -1 := by cases s <;> simp [sgn]
  have hne : ∀ z : ℂ, ‖z - a‖ < min δ 1 → ∀ n : ℕ,
      sgn s * (z - a) + n + 1 ≠ 0 ∧ sgn s * (z - a) + h + n + 1 ≠ 0 := by
    intro z hz n
    have hw : ‖sgn s * (z - a)‖ < min δ 1 := by
      rcases hsg with e | e <;> simp only [e, one_mul, neg_one_mul, norm_neg] <;> exact hz
    constructor
    · intro e
      have h2 : sgn s * (z - a) = -((n + 1 : ℕ) : ℂ) := by push_cast; linear_combination e
      rw [h2, norm_neg, Complex.norm_natCast] at hw
      have := lt_of_lt_of_le hw (min_le_right δ 1)
      have h3 : n + 1 < 1 := by exact_mod_cast this
      omega
    · intro e
      have := hδh (sgn s * (z - a) + h) (by simpa using lt_of_lt_of_le hw (min_le_left δ 1))
      exact this ⟨-((n : ℤ) + 1), by push_cast; linear_combination -e⟩
  have hd : DifferentiableOn ℂ (fun z => Complex.exp (2 * Real.pi * Complex.I * k * z) *
      (Complex.Gamma (1 + sgn s * (z - a)) * (Complex.Gamma (1 + sgn s * (z - a) + h))⁻¹) *
      (h * φ (unitOp h a s v))) (Metric.ball a (min δ 1)) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have g1 : DifferentiableAt ℂ Complex.Gamma (1 + sgn s * (z - a)) :=
      Complex.differentiableAt_Gamma _ fun n e => (hne z hz n).1 <| by
        rcases n with _ | n
        · exfalso
          have hw : ‖sgn s * (z - a)‖ < 1 := by
            rcases hsg with e' | e' <;> simp only [e', one_mul, neg_one_mul, norm_neg] <;>
              exact lt_of_lt_of_le hz (min_le_right δ 1)
          rw [show sgn s * (z - a) = -1 by simp at e; linear_combination e] at hw
          simp at hw
        · exfalso
          have hn := (hne z hz n).1
          exact (hne z hz (n + 1)).1 (by push_cast at e ⊢; linear_combination e)
    refine DifferentiableAt.differentiableWithinAt ?_
    have g1' : DifferentiableAt ℂ (fun z => Complex.Gamma (1 + sgn s * (z - a))) z :=
      g1.comp z (by fun_prop)
    have g2 : DifferentiableAt ℂ
        (fun z => (Complex.Gamma (1 + sgn s * (z - a) + h))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        (by fun_prop : DifferentiableAt ℂ (fun z => 1 + sgn s * (z - a) + h) z)
    exact ((by fun_prop : DifferentiableAt ℂ
      (fun z => Complex.exp (2 * Real.pi * Complex.I * k * z)) z).mul (g1'.mul g2)).mul_const _
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε
  rw [xOp_poles, finsum_mem_singleton]
  have hint : ∮ z in C(a, ε), Complex.exp (2 * Real.pi * Complex.I * k * z) *
      gxCoeff CartanDatum.slTwo h s 0 m φ v z =
      (2 * Real.pi * Complex.I) * (Complex.exp (2 * Real.pi * Complex.I * k * a) *
        (Complex.Gamma 1 * (Complex.Gamma (1 + h))⁻¹) * (h * φ (unitOp h a s v))) := by
    have hc := (hd.mono (Metric.closedBall_subset_ball hε.2)).circleIntegral_sub_inv_smul
      (Metric.mem_ball_self hε.1)
    simp only [sub_self, mul_zero, add_zero, smul_eq_mul] at hc
    rw [← hc]
    refine circleIntegral.integral_congr hε.1.le fun z hz => ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hza : z ≠ a := fun e => by rw [e, sub_self, norm_zero] at hz; linarith [hε.1]
    have hzlt : ‖z - a‖ < min δ 1 := hz ▸ hε.2
    rw [gxCoeff_eval s m φ v hm hza (fun n => (hne z hzlt n).1) fun n => (hne z hzlt n).2]
    simp only [div_eq_mul_inv]
    ring
  rw [hint, evalEquiv_smul, evalRep_x hh, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    Complex.Gamma_one, add_comm (1 : ℂ) h, Complex.Gamma_add_one h h0]
  have hΓ : Complex.Gamma h ≠ 0 := Complex.Gamma_ne_zero fun n e => hh (-n) (by simp [e])
  have hπ := Complex.two_pi_I_ne_zero
  field_simp

/-- The operators `φ^±_k` on the evaluation module expand the monodromy. -/
theorem apply_phi_eval (hh : ∀ n : ℤ, h ≠ n) (i : Fin 1) (v : Eval h a)
    (φ : Module.Dual ℂ (Eval h a)) : ∃ T : ℝ, ∀ u : ℂ,
    (u.im < -T → HasSum
      (fun k : ℕ => φ ((evalEquiv hh a a).symm
          (QuantumAffine.phi CartanDatum.slTwo (qOf h) 1 i k • evalEquiv hh a a v)) *
        (Complex.exp (2 * Real.pi * Complex.I * u))⁻¹ ^ k)
      (monodromyCoeff CartanDatum.slTwo h i φ v u)) ∧
    (T < u.im → HasSum
      (fun k : ℕ => φ ((evalEquiv hh a a).symm
          (QuantumAffine.phi CartanDatum.slTwo (qOf h) (-1) i (-(k : ℤ)) • evalEquiv hh a a v)) *
        Complex.exp (2 * Real.pi * Complex.I * u) ^ k)
      (monodromyCoeff CartanDatum.slTwo h i φ v u)) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨|a.im|, fun u => ?_⟩
  set Q : ℂ := (qOf h : ℂ) with hQ
  set y : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u - a)) with hy
  have hmono : u.im ≠ a.im → monodromyCoeff CartanDatum.slTwo h 0 φ v u =
      (Q * y - Q⁻¹) / (y - 1) * (coord v 0 * φ (topVector h a)) +
        (Q⁻¹ * y - Q) / (y - 1) * (coord v 1 * φ (bottomVector h a)) :=
    monodromyCoeff_eval φ v
  have hyz : Complex.exp (2 * Real.pi * Complex.I * u) = (alphaOf a : ℂ) * y := by
    rw [Units.val_mk0, hy, ← Complex.exp_add]; congr 1; ring
  have hnorm : ‖y‖ = Real.exp (-(2 * Real.pi * (u.im - a.im))) := by
    rw [hy, Complex.norm_exp]; simp
  have ha0 : (alphaOf a : ℂ) ≠ 0 := (alphaOf a).ne_zero
  constructor
  · intro hu
    have him : u.im < a.im := lt_of_lt_of_le hu (neg_abs_le a.im)
    have hy1 : 1 < ‖y‖ := by
      rw [hnorm, Real.one_lt_exp_iff]; nlinarith [Real.pi_pos]
    rw [hmono him.ne]
    have hsum := ((hasSum_top Q y hy1).mul_right (coord v 0 * φ (topVector h a))).add
      ((hasSum_top Q⁻¹ y hy1).mul_right (coord v 1 * φ (bottomVector h a)))
    rw [inv_inv] at hsum
    refine hsum.congr_fun fun n => ?_
    rw [evalEquiv_smul, evalRep_phi_pos hh, hyz]
    change φ (evalDiag h a _ v) * _ = _
    rw [dual_evalDiag, mul_inv, mul_pow, ← hQ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_pow]
    field_simp
  · intro hu
    have him : a.im < u.im := lt_of_le_of_lt (le_abs_self a.im) hu
    have hy1 : ‖y‖ < 1 := by
      rw [hnorm, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    rw [hmono him.ne']
    have hsum := ((hasSum_bottom Q y hy1).mul_right (coord v 0 * φ (topVector h a))).add
      ((hasSum_bottom Q⁻¹ y hy1).mul_right (coord v 1 * φ (bottomVector h a)))
    rw [inv_inv] at hsum
    refine hsum.congr_fun fun n => ?_
    rw [evalEquiv_smul, evalRep_phi_neg hh, hyz]
    change φ (evalDiag h a _ v) * _ = _
    rw [dual_evalDiag, mul_pow, ← hQ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_pow]
    field_simp

/-- The product of the two constants `Γ(ħ)`. -/
theorem const_eval (h : ℂ) (i : Fin 1) :
    Complex.Gamma h * Complex.Gamma h =
      CartanDatum.slTwo.d i * Complex.Gamma (h * CartanDatum.slTwo.d i) ^ 2 := by
  have hd : CartanDatum.slTwo.d i = 1 := rfl
  simp [hd, sq]

/-- The evaluation modules are non-congruent: both fields `x^±(u)` have the one pole `a`. -/
theorem isNonCongruentModule_eval (hh : ∀ n : ℤ, h ≠ n) :
    IsNonCongruentModule CartanDatum.slTwo h (Eval h a) := by
  refine ⟨inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ)), fun s i x hx y hy n hn => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [xPoles, RationalSeries.poles_const_smul (by simpa using hh 0), xOp_poles,
    Set.mem_singleton_iff] at hx hy
  rw [hx, hy, sub_self] at hn
  exact_mod_cast hn.symm

/-- Example: for `ħ` not rational the evaluation module at `exp(2πia)` is the action of Gautam and
Toledano Laredo on the evaluation module at `a`, with both constants `Γ(ħ)`. -/
theorem isGTLAction_eval (hh : ∀ n : ℤ, h ≠ n) (hr : ∀ r : ℚ, h ≠ r) :
    IsGTLAction (q := qOf h) CartanDatum.slTwo h (fun _ _ => Complex.Gamma h) (evalEquiv hh a a) :=
  ⟨hr, isNonCongruentModule_eval hh, rfl, cHalf_eval hh, const_eval h, apply_x_eval hh, apply_phi_eval hh,
    fun r w => algebraMap_smul _ r w⟩

/-- The evaluation module at `-exp(2πia)` is not the action for the evaluation module at `a`. -/
theorem not_isGTLAction_eval_half (hh : ∀ n : ℤ, h ≠ n) (c : Bool → Fin 1 → ℂ)
    (hc : c true 0 = Complex.Gamma h) :
    ¬ IsGTLAction (q := qOf h) CartanDatum.slTwo h c (evalEquiv hh a (a + 1 / 2)) := by
  intro H
  let φ : Module.Dual ℂ (Eval h a) := (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
  have hv : xi CartanDatum.slTwo h 0 0 • bottomVector h a =
      ((CartanDatum.slTwo.d 0 : ℂ) * (-1)) • bottomVector h a := by
    refine (xiOp_eval_apply 0 (bottomVector h a)).trans ?_
    change _ = ((CartanDatum.slTwo.d 0 : ℂ) * (-1)) • (![0, 1] : Fin 2 → ℂ)
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl]
    ext j
    fin_cases j <;> simp [bottomVector]
  have h1 := H.apply_x true 0 1 (-1) (bottomVector h a) hv φ
  have h2 := apply_x_eval (a := a) hh true 0 1 (-1) (bottomVector h a) hv φ
  obtain ⟨ε, e1, e2⟩ := (h1.and h2).exists
  rw [hc, ← e2, evalEquiv_smul, evalEquiv_smul, evalRep_x hh, evalRep_x hh] at e1
  change Matrix.mulVec (_ • !![(0 : ℂ), 1; 0, 0]) (![0, 1] : Fin 2 → ℂ) 0 =
    Matrix.mulVec (_ • !![(0 : ℂ), 1; 0, 0]) (![0, 1] : Fin 2 → ℂ) 0 at e1
  simp [Matrix.mulVec, dotProduct] at e1
  rw [show 2 * Real.pi * Complex.I * (a + 2⁻¹) =
    2 * Real.pi * Complex.I * a + Real.pi * Complex.I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I] at e1
  exact Complex.exp_ne_zero (2 * Real.pi * Complex.I * a) (by linear_combination (-(1 : ℂ) / 2) * e1)

/-- On the zero module the only condition is on the parameters: at `q = 2` there is no action for
`ħ = i`, whatever the constants. -/
theorem not_isGTLAction_two (c : Bool → Fin 1 → ℂ) :
    ¬ IsGTLAction (V := PUnit.{1}) (W := PUnit.{1}) (q := Units.mk0 2 two_ne_zero)
      CartanDatum.slTwo Complex.I c (LinearEquiv.refl ℂ PUnit.{1}) := by
  intro H
  have e := congrArg (fun z : ℂ => ‖z‖) H.q_eq
  simp [Complex.norm_exp] at e
  linarith [Real.exp_lt_one_iff.2 (neg_neg_of_pos Real.pi_pos)]

/-- A rational parameter is outside the domain: at `ħ = 1/2` not even the zero module has an
action. -/
theorem not_isGTLAction_rational (c : Bool → Fin 1 → ℂ) :
    ¬ IsGTLAction (V := PUnit.{1}) (W := PUnit.{1}) (q := qOf (1 / 2))
      CartanDatum.slTwo (1 / 2) c (LinearEquiv.refl ℂ PUnit.{1}) := fun H =>
  H.irrational (1 / 2) (by norm_num)

/-- The constants are a datum with `c⁺ c⁻ = d Γ(ħ d)²`: at `ħ = i` the constants `0` give no
action, even on the zero module. -/
theorem not_isGTLAction_zero_const :
    ¬ IsGTLAction (V := PUnit.{1}) (W := PUnit.{1}) (q := qOf Complex.I) CartanDatum.slTwo
      Complex.I (fun _ _ => 0) (LinearEquiv.refl ℂ PUnit.{1}) := fun H => by
  have h0 := H.const 0
  rw [show CartanDatum.slTwo.d 0 = 1 from rfl] at h0
  have h1 : Complex.Gamma Complex.I ^ 2 = 0 := by simpa using h0.symm
  exact Complex.Gamma_ne_zero (s := Complex.I) (fun n e => by simpa using congrArg Complex.im e)
    (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-- A congruent module is outside the domain: the sum of two evaluation modules at points one
apart has no action, whatever the target and the constants. -/
theorem not_isGTLAction_prod (hh : h ≠ 0) {q : ℂˣ} {W : Type} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine CartanDatum.slTwo q) W] (c : Bool → Fin 1 → ℂ)
    (e : (Eval h a × Eval h (a + 1)) ≃ₗ[ℂ] W) :
    ¬ IsGTLAction (q := q) CartanDatum.slTwo h c e := fun H =>
  YangianPolesTests.not_isNonCongruentModule_prod hh H.nonCongruent

/-- The functor is defined on finite-dimensional modules only. -/
theorem finiteDimensional_of_isGTLAction {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] {c : Bool → I → ℂ} {e : V ≃ₗ[ℂ] W}
    (H : IsGTLAction (q := q) C ħ c e) : FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W :=
  have := H.nonCongruent.1
  ⟨this, Module.Finite.equiv e⟩

/-- The target is a module over the `ℂ`-algebra: transported to `V`, a scalar of the algebra is
that scalar. -/
theorem symm_algebraMap_smul_of_isGTLAction {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] {c : Bool → I → ℂ} {e : V ≃ₗ[ℂ] W}
    (H : IsGTLAction (q := q) C ħ c e) (r : ℂ) (v : V) :
    e.symm (algebraMap ℂ (QuantumAffine C q) r • e v) = r • v := by
  rw [H.algebraMap_smul, map_smul, e.symm_apply_apply]

/-- If the Yangian acts trivially on `V`, then every `k_i` acts on `W` as `1`, the monodromy of the
constant field `ξ_i(u) = 1`: the one-dimensional module on which `k_i` is `-1` and the `X^±_{i,k}`
are `0` does not come from the trivial module. -/
theorem k_smul_of_isGTLAction {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] {c : Bool → I → ℂ}
    {e : V ≃ₗ[ℂ] W} (H : IsGTLAction (q := q) C ħ c e)
    (hV : ∀ (v : V) (i : I) (r : ℕ), xi C ħ i r • v = 0 ∧ ∀ s, Yangian.x C ħ s i r • v = 0)
    (i : I) (w : W) : QuantumAffine.k C q 1 i • w = w := by
  have := H.nonCongruent.1
  have h := (YangianTrivial.isAugmented_of_isGTLAction hV H).phi 1 i 0 w
  rw [Nat.cast_zero, mul_zero, QuantumAffine.phi_zero] at h
  simpa [YangianTrivial.delta] using h

/-- The products start one step away from `u`: on the module at `0`, with `u = 5`, the first
factor is `ξ(6)`. -/
theorem shiftedProduct_eval :
    shiftedProduct CartanDatum.slTwo (1 / 2) (Eval (1 / 2) 0) 0 5 1 1 =
      evalDiag (1 / 2) 0 ![13 / 12, 11 / 12] := by
  rw [shiftedProduct, List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, xiField_eval (by norm_num)]
  congr 1
  norm_num

/-! ### Unequal constants -/

/-- Example: after rescaling by `diag(1, 2)` the constants are `2Γ(ħ)` and `Γ(ħ)/2`. -/
theorem isGTLAction_eval_rescale (hh : ∀ n : ℤ, h ≠ n) (hr : ∀ r : ℚ, h ≠ r) :
    IsGTLAction (q := qOf h) CartanDatum.slTwo h
      (fun s _ => if s then 2 * Complex.Gamma h else Complex.Gamma h / 2)
      ((rescale h a).trans (evalEquiv hh a a)) := by
  refine ⟨hr, isNonCongruentModule_eval hh, rfl, cHalf_eval hh, fun i => ?_,
    fun s i k m v hv φ => ?_, fun i v φ => ?_,
    fun r w => algebraMap_smul _ r w⟩
  · simp only [reduceIte, Bool.false_eq_true]
    rw [← const_eval h i]
    ring
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : ((rescale h a).trans (evalEquiv hh a a)).symm
        (QuantumAffine.x CartanDatum.slTwo (qOf h) (if s then 1 else -1) 0 k •
          (rescale h a).trans (evalEquiv hh a a) v) =
        (if s then (2 : ℂ) else 2⁻¹) • (evalEquiv hh a a).symm
          (QuantumAffine.x CartanDatum.slTwo (qOf h) (if s then 1 else -1) 0 k •
            evalEquiv hh a a v) := by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.trans_apply, evalEquiv_smul,
        evalEquiv_smul, evalRep_x hh, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul, smul_comm]
      congr 1
      change Matrix.mulVec (Matrix.diagonal ![1, 2⁻¹]) (Matrix.mulVec _
          (Matrix.mulVec (Matrix.diagonal ![1, 2]) (v : Fin 2 → ℂ))) =
        (if s then (2 : ℂ) else 2⁻¹) • Matrix.mulVec _ (v : Fin 2 → ℂ)
      have hM : Matrix.diagonal ![(1 : ℂ), 2⁻¹] * ((if s then !![0, 1; 0, 0] else !![0, 0; 1, 0]) *
          Matrix.diagonal ![1, 2]) =
          (if s then (2 : ℂ) else 2⁻¹) • (if s then !![0, 1; 0, 0] else !![0, 0; 1, 0]) := by
        cases s <;> ext p r <;> fin_cases p <;> fin_cases r <;>
          simp [Matrix.diagonal_mul, Matrix.vecMul_diagonal]
      refine ((congrArg _ (Matrix.mulVec_mulVec (v : Fin 2 → ℂ) _ _)).trans
        (Matrix.mulVec_mulVec (v : Fin 2 → ℂ) _ _)).trans ?_
      rw [hM]
      exact Matrix.smul_mulVec _ _ _
    filter_upwards [apply_x_eval hh s 0 k m v hv φ] with ε hε
    rw [e, map_smul, hε, smul_eq_mul]
    cases s <;> simp only [reduceIte, Bool.false_eq_true] <;> ring
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have key : ∀ (f : Fin 2 → ℂ) (z : QuantumAffine CartanDatum.slTwo (qOf h)),
        QuantumAffine.evalRep CartanDatum.slTwo (qOf h) (alphaOf a) (qPow_ne hh) z =
          Matrix.diagonal f →
        ((rescale h a).trans (evalEquiv hh a a)).symm
            (z • (rescale h a).trans (evalEquiv hh a a) v) =
          (evalEquiv hh a a).symm (z • evalEquiv hh a a v) := by
      intro f z hz
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.trans_apply, evalEquiv_smul,
        evalEquiv_smul, hz]
      change (evalDiag h a ![1, 2⁻¹] * evalDiag h a f * evalDiag h a ![1, 2]) v =
        evalDiag h a f v
      rw [← map_mul, ← map_mul]
      congr 2
      ext j; fin_cases j <;> simp
      field_simp
    obtain ⟨T, hT⟩ := apply_phi_eval (a := a) hh 0 v φ
    refine ⟨T, fun u => ⟨fun hu => ((hT u).1 hu).congr_fun fun n => ?_,
      fun hu => ((hT u).2 hu).congr_fun fun n => ?_⟩⟩
    · rw [key _ _ (evalRep_phi_pos hh a n)]
    · rw [key _ _ (evalRep_phi_neg hh a n)]

/-! ### The symmetrizer `2` -/

/-- Example: on the zero module for the symmetrizer `2` and `ħ = i/2` the constants `Γ(i)` and
`2Γ(i)` are admissible, as `ħ d_i = i`. -/
theorem isGTLAction_zero_rankOne :
    IsGTLAction (V := PUnit.{1}) (W := PUnit.{1}) (q := qOf (Complex.I / 2))
      (CartanDatum.rankOne 2 two_pos) (Complex.I / 2) (fun s _ => if s then Complex.Gamma Complex.I else 2 * Complex.Gamma Complex.I)
      (LinearEquiv.refl ℂ PUnit.{1}) := by
  have hz : ∀ (φ : Module.Dual ℂ PUnit.{1}) (x : PUnit.{1}), φ x = 0 := fun φ x => by
    rw [Subsingleton.elim x 0, map_zero]
  have hm : ∀ (i : Unit) (φ : Module.Dual ℂ PUnit.{1}) (v : PUnit.{1}) (u : ℂ),
      monodromyCoeff (CartanDatum.rankOne 2 two_pos) (Complex.I / 2) i φ v u = 0 := fun i φ v u =>
    Filter.Tendsto.limUnder_eq (by simp [hz])
  have hg : ∀ (s : Bool) (i : Unit) (m : ℂ) (φ : Module.Dual ℂ PUnit.{1}) (v : PUnit.{1})
      (u : ℂ), gxCoeff (CartanDatum.rankOne 2 two_pos) (Complex.I / 2) s i m φ v u = 0 :=
    fun s i m φ v u =>
      Filter.Tendsto.limUnder_eq (by simp [hz])
  refine ⟨fun r e => by simpa using congrArg Complex.im e,
    ⟨inferInstance, fun s i x hx => ?_⟩, rfl, fun w => Subsingleton.elim _ _, fun i => ?_, fun s i k m v _ φ => ?_,
    fun i v φ => ⟨0, fun u => ?_⟩, fun _ _ => Subsingleton.elim _ _⟩
  · rw [xPoles, show (fun r => (Complex.I / 2) • xOp (CartanDatum.rankOne 2 two_pos)
        (Complex.I / 2) PUnit.{1} s i r) = fun _ => 0 from
      funext fun r => LinearMap.ext fun v => Subsingleton.elim _ _,
      RationalSeries.poles_zero] at hx
    exact hx.elim
  · simp [CartanDatum.rankOne]
    ring
  · filter_upwards with ε
    simp [hg, hz, circleIntegral]
  · simp [hm, hz, hasSum_zero]

/-- The regularisation has the exponent `ħ d_i (m + 2)`: for `d_i = 2`, `ħ = -1/2` and the lowest
vector the coefficient of `g^+(u) x^+(u)` at `u = 1` is `-1`. -/
theorem gxCoeff_rankOne :
    gxCoeff (CartanDatum.rankOne 2 two_pos) (-1 / 2) true () (-1)
      ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).comp
        (RepModule.of doubleHom).symm.toLinearMap)
      (RepModule.of doubleHom ![0, 1]) 1 = -1 := by
  refine Filter.Tendsto.limUnder_eq ?_
  set T : RepModule doubleHom := RepModule.of doubleHom ![1, 0] with hT
  set B : RepModule doubleHom := RepModule.of doubleHom ![0, 1] with hB
  have hprod : ∀ N : ℕ, shiftedProduct (CartanDatum.rankOne 2 two_pos) (-1 / 2)
      (RepModule doubleHom) () 1 1 N T =
      (∏ n ∈ Finset.range N, ((1 : ℂ) + -1 + n + 1) / (1 + n + 1)) • T := by
    intro N
    induction N with
    | zero => simp [shiftedProduct]
    | succ N ih =>
      have hN : (1 : ℂ) + 1 * ((N : ℂ) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (N + 1)
      unfold shiftedProduct at ih ⊢
      rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply, xiField_double hN, map_smul, ih,
        smul_smul, Finset.prod_range_succ, mul_comm]
      congr 2
      rw [one_mul, ← add_assoc] at hN ⊢
      field_simp
      ring
  have hlim := (tendsto_regularisedProduct 1 (-1)
    (fun n => by exact_mod_cast Nat.succ_ne_zero (1 + n))
    (fun n => by rw [add_neg_cancel, zero_add]; exact Nat.cast_add_one_ne_zero n)).neg
  rw [show (1 : ℂ) + 1 + -1 = 1 by ring, Complex.Gamma_one,
    show (1 : ℂ) + 1 = 1 + 1 from rfl, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
    mul_one, div_one] at hlim
  refine hlim.congr fun N => ?_
  simp only [sgn, reduceIte, one_mul, mul_one]
  rw [xField, xOp_double, map_neg, hprod, map_neg, map_smul, smul_eq_mul]
  rw [LinearMap.comp_apply, hT, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.proj_apply, Matrix.cons_val_zero, mul_one]
  rw [show ((-1 : ℂ) / 2) * ((CartanDatum.rankOne 2 two_pos).d () : ℂ) * (-1 + 2) = -1 by
    simp [CartanDatum.rankOne]; norm_num]
  simp

/-- The values of a multiple of a rational function. -/
theorem value_const_smul {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℂ} (hk : k ≠ 0) (c : ℕ → V)
    (u : ℂ) : RationalSeries.value (fun r => k • c r) u = k • RationalSeries.value c u := by
  by_cases hu : u ∈ RationalSeries.poles c
  · rw [RationalSeries.Sanity.value_of_mem_poles hu, smul_zero,
      RationalSeries.Sanity.value_of_mem_poles
        ((RationalSeries.poles_const_smul hk c).symm ▸ hu)]
  · simp only [RationalSeries.poles, Set.mem_ofPred_eq, not_forall] at hu
    obtain ⟨g, hg, h0⟩ := hu
    have hg' : LinearRecurrence.IsGeneratingPoly g fun r => k • c r := fun i => by
      have := congrArg (k • ·) (hg i)
      simpa only [LinearRecurrence.starProd, Polynomial.sum, Finset.smul_sum, smul_comm k,
        smul_zero] using this
    rw [RationalSeries.Sanity.value_eq hg h0, RationalSeries.Sanity.value_eq hg' h0, smul_comm]
    simp only [RationalSeries.numerator, Polynomial.sum, Finset.smul_sum, smul_comm _ k]

section Double

open YangianScaledSlTwo (datum)

/-- The elements `ξ_r` are commutators. -/
theorem xi_eq {C : CartanDatum (Fin 1)} {h : ℂ} (r : ℕ) : xi C h 0 r =
    Yangian.x C h true 0 r * Yangian.x C h false 0 0 -
      Yangian.x C h false 0 0 * Yangian.x C h true 0 r := by
  have h1 := RingQuot.mkAlgHom_rel ℂ (Rel.xPlus_xMinus (C := C) (ħ := h) 0 r 0)
  simp only [Ring.lie_def, map_sub, map_mul, add_zero] at h1
  exact h1.symm

variable {h a : ℂ} [Module (Yangian datum h) (Eval (2 * h) a)]

theorem xi_double (hx : ∀ s r (v : Eval (2 * h) a), Yangian.x datum h s 0 r • v =
      (if s then 2 else 1 : ℂ) • Yangian.x CartanDatum.slTwo (2 * h) s 0 r • v)
    (r : ℕ) (v : Eval (2 * h) a) :
    xi datum h 0 r • v = (2 : ℂ) • xi CartanDatum.slTwo (2 * h) 0 r • v := by
  rw [xi_eq, xi_eq]
  simp only [sub_smul, mul_smul, hx, smul_sub]
  simp [smul_comm _ (2 : ℂ)]

variable [IsScalarTower ℂ (Yangian datum h) (Eval (2 * h) a)]

/-- Example: for the symmetrizer `2`, on the evaluation module at `2ħ` with twice the raising
operators and on the loop module at `q² = exp(2πiħ)`, the constants are `Γ(2ħ)` and `2Γ(2ħ)`. -/
theorem isGTLAction_double (hh : ∀ n : ℤ, 2 * h ≠ n) (hr : ∀ r : ℚ, h ≠ r)
    (hx : ∀ s r (v : Eval (2 * h) a), Yangian.x datum h s 0 r • v =
      (if s then 2 else 1 : ℂ) • Yangian.x CartanDatum.slTwo (2 * h) s 0 r • v)
    [Module (QuantumAffine datum (qOf h)) (LoopEval hh a)]
    [IsScalarTower ℂ (QuantumAffine datum (qOf h)) (LoopEval hh a)]
    (hc : ∀ w : LoopEval hh a, QuantumAffine.cHalf datum (qOf h) 1 • w = w)
    (hX : ∀ s k (w : LoopEval hh a), QuantumAffine.x datum (qOf h) s 0 k • w =
      QuantumAffine.x CartanDatum.slTwo (qOf (2 * h)) s 0 k • w)
    (hφ : ∀ s k (w : LoopEval hh a), QuantumAffine.phi datum (qOf h) s 0 k • w =
      QuantumAffine.phi CartanDatum.slTwo (qOf (2 * h)) s 0 k • w) :
    IsGTLAction (q := qOf h) datum h
      (fun s _ => if s then Complex.Gamma (2 * h) else 2 * Complex.Gamma (2 * h))
      (evalEquiv hh a a) := by
  have h0 : h ≠ 0 := by simpa using hr 0
  have h1 : ∀ s r, xOp datum h (Eval (2 * h) a) s 0 r =
      (if s then 2 else 1 : ℂ) • xOp CartanDatum.slTwo (2 * h) (Eval (2 * h) a) s 0 r := fun s r =>
    LinearMap.ext fun v => hx s r v
  have h2 : ∀ r, xiOp datum h (Eval (2 * h) a) 0 r =
      (2 : ℂ) • xiOp CartanDatum.slTwo (2 * h) (Eval (2 * h) a) 0 r := fun r =>
    LinearMap.ext fun v => xi_double hx r v
  have h3 : ∀ s u, xField datum h (Eval (2 * h) a) s 0 u =
      (if s then 1 else 2⁻¹ : ℂ) • xField CartanDatum.slTwo (2 * h) (Eval (2 * h) a) s 0 u :=
    fun s u => by
      rw [xField, xField, funext (h1 s), value_const_smul (by cases s <;> simp), smul_smul,
        smul_smul]
      congr 1
      cases s <;> simp
      ring
  have h4 : xiField datum h (Eval (2 * h) a) 0 =
      xiField CartanDatum.slTwo (2 * h) (Eval (2 * h) a) 0 := funext fun u => by
    rw [xiField, xiField, funext h2, value_const_smul two_ne_zero, smul_smul, mul_comm h]
  have h5 : ∀ s, RationalSeries.poles (xOp datum h (Eval (2 * h) a) s 0) =
      RationalSeries.poles (xOp CartanDatum.slTwo (2 * h) (Eval (2 * h) a) s 0) := fun s => by
    rw [funext (h1 s), RationalSeries.poles_const_smul (by cases s <;> simp)]
  have h6 : ∀ e N z, shiftedProduct datum h (Eval (2 * h) a) 0 z e N =
      shiftedProduct CartanDatum.slTwo (2 * h) (Eval (2 * h) a) 0 z e N := fun e N z => by
    rw [shiftedProduct, shiftedProduct, h4]
  have hd : (datum.d 0 : ℂ) = 2 := by norm_num [datum]
  refine ⟨hr, ⟨inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ)), fun s i x hx y hy n hn => ?_⟩,
    rfl, hc, fun i => ?_, fun s i k m v hv φ => ?_, fun i v φ => ?_,
    fun r w => algebraMap_smul _ r w⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [xPoles, RationalSeries.poles_const_smul h0, h5, xOp_poles, Set.mem_singleton_iff] at hx hy
    rw [hx, hy, sub_self] at hn
    exact_mod_cast hn.symm
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [hd, reduceIte, Bool.false_eq_true, mul_comm h]
    ring
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have hv' : xi CartanDatum.slTwo (2 * h) 0 0 • v = ((CartanDatum.slTwo.d 0 : ℂ) * m) • v := by
      rw [xi_double hx, hd, mul_smul] at hv
      rw [show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul]
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) hv
    have h7 : ∀ z, gxCoeff datum h s 0 m φ v z = gxCoeff CartanDatum.slTwo (2 * h) s 0 m
        ((if s then 1 else 2⁻¹ : ℂ) • φ) v z := fun z => by
      rw [gxCoeff, gxCoeff]
      refine congrArg (Filter.limUnder Filter.atTop) (funext fun N => ?_)
      rw [h3, h6, hd, show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, mul_one, mul_comm h,
        LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]
    filter_upwards [apply_x_eval (a := a) hh s 0 k m v hv' ((if s then 1 else 2⁻¹ : ℂ) • φ)]
      with ε hε
    simp only [h7, h5, hX]
    rw [LinearMap.smul_apply, smul_eq_mul] at hε
    cases s
    · simp only [reduceIte, Bool.false_eq_true] at hε ⊢
      rw [mul_assoc, ← hε, mul_inv_cancel_left₀ two_ne_zero]
    · simp only [reduceIte] at hε ⊢
      rw [← hε, one_mul]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h7 : ∀ u, monodromyCoeff datum h 0 φ v u =
        monodromyCoeff CartanDatum.slTwo (2 * h) 0 φ v u := fun u => by
      simp only [monodromyCoeff, h4, h6]
    simp only [h7, hφ]
    exact apply_phi_eval hh 0 v φ

end Double

/-! ### One-dimensional modules -/

section Line

open YangianTrivial
open scoped ModuleCat

/-- The identification of the trivial line of the Yangian with a line on which the quantum loop
algebra acts. -/
abbrev lineEquiv (f : QuantumAffine CartanDatum.slTwo (qOf Complex.I) →ₐ[ℂ] Module.End ℂ ℂ) :
    YangianTrivial.module 1 ≃ₗ[ℂ] RepModule f :=
  (moduleEquiv 1).symm.trans ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).trans (RepModule.of f))

/-- Example: the trivial line of the quantum loop algebra is the action on the trivial line of the
Yangian. -/
theorem isGTLAction_trivial :
    IsGTLAction (q := qI) CartanDatum.slTwo Complex.I (fun _ _ => Complex.Gamma Complex.I)
      ((moduleEquiv 1).symm.trans (loopModuleEquiv 1)) :=
  isGTLAction_of_isAugmented (isKilled_module 1) I_ne_ratCast rfl gamma_const
    (isAugmented_loopModule 1) _

/-- The line on which `c^{1/2}` acts as `-1` is not the action on the trivial line, although its
currents vanish as well. -/
theorem not_isGTLAction_signCentral (c : Bool → Fin 1 → ℂ) :
    ¬ IsGTLAction (q := qOf Complex.I) CartanDatum.slTwo Complex.I c
      (lineEquiv (QuantumAffine.signCentralEnd CartanDatum.slTwo (qOf Complex.I))) := fun H => by
  have h : QuantumAffine.signCentralHom CartanDatum.slTwo (qOf Complex.I)
    (QuantumAffine.cHalf CartanDatum.slTwo (qOf Complex.I) 1) * 1 = 1 := H.cHalf_smul (1 : ℂ)
  norm_num [QuantumAffine.signCentralHom, QuantumAffine.cHalf, QuantumAffine.freeC,
    QuantumAffine.signCentralGen] at h

/-- The line on which `k` acts as `-1` is not the action on the trivial line: the monodromy is
`1`. -/
theorem not_isGTLAction_signWeight (c : Bool → Fin 1 → ℂ) :
    ¬ IsGTLAction (q := qOf Complex.I) CartanDatum.slTwo Complex.I c
      (lineEquiv (QuantumAffine.signWeightEnd CartanDatum.slTwo (qOf Complex.I))) := fun H => by
  have h : QuantumAffine.signWeightHom CartanDatum.slTwo (qOf Complex.I)
      (QuantumAffine.phi CartanDatum.slTwo (qOf Complex.I) 1 0 _) * 1 = delta 0 * 1 :=
    (isAugmented_of_isGTLAction (isKilled_module 1) H).phi 1 0 0 (1 : ℂ)
  norm_num [QuantumAffine.signWeightHom, QuantumAffine.phi, QuantumAffine.signWeight_freePhi,
    delta] at h

end Line

end GTLActionTests

/-! ### All modules -/

namespace Supplements.GTLActionTests

open QuantumGroup QuantumGroup.Yangian

/-- If the currents of the Yangian act as `0`, then `k_i` acts as `1`. -/
theorem k_smul_of_isGTLAction {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] {c : Bool → I → ℂ}
    {e : V ≃ₗ[ℂ] W} (H : IsGTLAction (q := q) C ħ c e)
    (hV : ∀ (v : V) (i : I) (r : ℕ), xi C ħ i r • v = 0 ∧ ∀ s, Yangian.x C ħ s i r • v = 0)
    (i : I) (w : W) : QuantumAffine.k C q 1 i • w = w := by
  have := H.nonCongruent.1
  have h := (YangianTrivial.isAugmented_of_isGTLAction hV H).phi 1 i 0 w
  simpa [QuantumAffine.phi_zero, YangianTrivial.delta] using h

section Matrices

open YangianEvalSlTwo LoopEvalSlTwo

/-- Example, with its matrices: for `ħ` not rational let `x^±_r` act on `ℂ²` as `a^r` times a matrix
unit.  Then `X^±_k` acts as `exp(2πika)` times the same matrix unit, for the constants `Γ(ħ)`. -/
theorem exists_isGTLAction_matrices {h : ℂ} (hr : ∀ r : ℚ, h ≠ r) (a : ℂ) {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * h)) :
    ∃ (_ : Module (Yangian CartanDatum.slTwo h) (Fin 2 → ℂ))
      (_ : IsScalarTower ℂ (Yangian CartanDatum.slTwo h) (Fin 2 → ℂ))
      (_ : Module (QuantumAffine CartanDatum.slTwo q) (Fin 2 → ℂ))
      (_ : IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) (Fin 2 → ℂ)),
      (∀ (r : ℕ) (v : Fin 2 → ℂ),
        Yangian.x CartanDatum.slTwo h true 0 r • v = a ^ r • ![v 1, 0] ∧
        Yangian.x CartanDatum.slTwo h false 0 r • v = a ^ r • ![0, v 0]) ∧
      (∀ (k : ℤ) (v : Fin 2 → ℂ),
        QuantumAffine.x CartanDatum.slTwo q 1 0 k • v =
          Complex.exp (2 * Real.pi * Complex.I * k * a) • ![v 1, 0] ∧
        QuantumAffine.x CartanDatum.slTwo q (-1) 0 k • v =
          Complex.exp (2 * Real.pi * Complex.I * k * a) • ![0, v 0]) ∧
      IsGTLAction (q := q) CartanDatum.slTwo h (fun _ _ => Complex.Gamma h)
        (LinearEquiv.refl ℂ (Fin 2 → ℂ)) := by
  have hh (n : ℤ) : h ≠ n := by exact_mod_cast hr n
  obtain rfl : q = qOf h := Units.ext hq
  have up (v : Fin 2 → ℂ) : !![0, 1; 0, 0].mulVec v = ![v 1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have down (v : Fin 2 → ℂ) : !![0, 0; 1, 0].mulVec v = ![0, v 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  refine ⟨inferInstanceAs (Module _ (Eval h a)), inferInstanceAs (IsScalarTower ℂ _ (Eval h a)),
    inferInstanceAs (Module _ (LoopEval hh a)), inferInstanceAs (IsScalarTower ℂ _ (LoopEval hh a)),
    fun r v => ⟨?_, ?_⟩, fun k v => ⟨?_, ?_⟩, _root_.GTLActionTests.isGTLAction_eval hh hr⟩
  · exact (LinearMap.congr_fun (xOp_eval true r) v).trans (congrArg (a ^ r • ·) (up v))
  · exact (LinearMap.congr_fun (xOp_eval false r) v).trans (congrArg (a ^ r • ·) (down v))
  · exact (congrArg (fun m => evalEnd h a m v) (evalRep_x hh a true k)).trans
      ((Matrix.smul_mulVec _ _ v).trans (congrArg _ (up v)))
  · exact (congrArg (fun m => evalEnd h a m v) (evalRep_x hh a false k)).trans
      ((Matrix.smul_mulVec _ _ v).trans (congrArg _ (down v)))

end Matrices

section General

open GTL
open scoped ModuleCat

variable {I : Type} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]
  [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W] {c : Bool → I → ℂ} {e : V ≃ₗ[ℂ] W}

/-- The formulas define an action of the quantum loop algebra on every non-congruent module. -/
theorem exists_isGTLAction (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hV : IsNonCongruentModule C ħ V) :
    ∃ (G : ModuleCat.{0} (QuantumAffine C q)) (g : V ≃ₗ[ℂ] G),
      IsGTLAction (q := q) C ħ c g := by
  have := hV.1
  have h0 : ħ ≠ 0 := by simpa using hħ 0
  exact ⟨_, _, isGTLAction_gtlHom (isNonCongruent_xiPoles h0 hV) hq hħ hc
    (hasBoundIn_xiPoles h0 V)⟩

/-- The formulas determine the action: moved to `V`, any two with the same constants are equal. -/
theorem symm_smul_eq_of_isGTLAction {W' : Type} [AddCommGroup W'] [Module ℂ W']
    [Module (QuantumAffine C q) W'] [IsScalarTower ℂ (QuantumAffine C q) W'] {e' : V ≃ₗ[ℂ] W'}
    (H : IsGTLAction (q := q) C ħ c e) (H' : IsGTLAction (q := q) C ħ c e')
    (a : QuantumAffine C q) (v : V) : e.symm (a • e v) = e'.symm (a • e' v) := by
  have := H.nonCongruent.1
  have hħ : ħ ≠ 0 := by simpa using H.irrational 0
  obtain ⟨P, K, hb, hP⟩ := exists_isPoleBound_xiPoles (C := C) hħ V
  have hP' : ∀ i, Complex.IsNonCongruent (P i : Set ℂ) := fun i =>
    isNonCongruent_mono (isNonCongruent_xiPoles hħ H.nonCongruent i) (hP i)
  have h₁ : a • e v = _ :=
    LinearMap.congr_fun (lsmul_eq_moduleAct H.irrational hb hP' H a) (e v)
  have h₂ : a • e' v = _ :=
    LinearMap.congr_fun (lsmul_eq_moduleAct H.irrational hb hP' H' a) (e' v)
  rw [moduleAct_apply, LinearEquiv.symm_apply_apply] at h₁ h₂
  rw [LinearEquiv.symm_apply_eq, e'.symm_apply_eq.2 h₂]
  exact h₁

/-- On the weight space of `μ` the element `k_i` acts as `q_i` to the power `μ(α_i^∨)`. -/
theorem k_smul_of_mem_weightSpace (H : IsGTLAction (q := q) C ħ c e) {μ : I → ℤ} {v : V}
    (hv : v ∈ Yangian.weightSpace C ħ V fun i => (μ i : ℂ)) (i : I) :
    QuantumAffine.k C q 1 i • e v = ((QuantumAffine.qPow C q i ^ μ i : ℂˣ) : ℂ) • e v := by
  have := H.nonCongruent.1
  have hħ : ħ ≠ 0 := by simpa using H.irrational 0
  have hS := isNonCongruent_xiPoles hħ H.nonCongruent
  have hb := hasBoundIn_xiPoles (C := C) hħ V
  refine e.symm.injective ((symm_smul_eq_of_isGTLAction H
    (isGTLAction_gtlHom hS H.q_eq H.irrational H.const hb) _ v).trans ?_)
  rw [twistEquiv_symm_smul, gtlHom_k_apply hS H.q_eq H.irrational H.const hb hv, map_smul,
    e.symm_apply_apply]

end General

end Supplements.GTLActionTests

end
