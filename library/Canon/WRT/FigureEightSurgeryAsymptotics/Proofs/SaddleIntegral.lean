import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Convexity
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Estimate
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion.Defs
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Factor
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# The integral through the saddle

In the coordinates `u = α / (2 π)` of the lattice the summand over the square is `I / r` times the
difference of two exponentials whose exponents have the rate `potential / (4 π)` and differ at
order `r⁰` by `i (β - α)`.  Over the square the Hessian of the real part of the rate along real
directions is `-2 π diag (Re cot α, Re cot β)`, so a saddle is a maximum of quadratic order on the
real chart through it, and the saddle point method gives the leading term of the integral.

## Main results

* `WRT.FigureEightAsymptotics.exists_isBigO_saddle_integral`: the leading term of the integral.
-/

noncomputable section

open Complex Filter Topology Asymptotics MeasureTheory Metric Set
open VolumeConjecture.Expansion
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The points over the open square `(0, π/2)²` in the coordinates of the lattice. -/
def squareDomain : Set (Fin 2 → ℂ) := {u | ∀ i, (u i).re ∈ Ioo 0 (1 / 4)}

/-- The rate of the summand in the coordinates of the lattice. -/
def latticeRate (p : ℤ) (u : Fin 2 → ℂ) : ℂ :=
  potential p (2 * π * u 0) (2 * π * u 1) / (4 * π)

/-- The gradient of `latticeRate`. -/
def latticeGradient (p : ℤ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(lobDeriv (2 * π * u 0) - π * I - I * p * (2 * π * u 1 - 2 * π * u 0) / 2) / 2,
    (lobDeriv (2 * π * u 1) + π * I + I * p * (2 * π * u 1 - 2 * π * u 0) / 2) / 2]

/-- The Hessian of `latticeRate`. -/
def latticeHessian (p : ℤ) (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![π * (-2 * Complex.cot (2 * π * u 0) + I * p / 2), π * -(I * p / 2);
    π * -(I * p / 2), π * (-2 * Complex.cot (2 * π * u 1) + I * p / 2)]

/-- The exponent of the summand in the coordinates of the lattice, with a multiple `s` of `β - α`
for one of the two exponentials of the sine. -/
def latticeExponent (p : ℤ) (s : ℂ) (r : ℕ) (u : Fin 2 → ℂ) : ℂ :=
  factorExponent r (2 * π * u 0) + factorExponent r (2 * π * u 1) +
    (r * ((π * I * (2 * π * u 1 - 2 * π * u 0) +
        I * p * (2 * π * u 1 - 2 * π * u 0) ^ 2 / 4) / (4 * π)) +
      s * (2 * π * u 1 - 2 * π * u 0))

/-- The coefficients of the expansion of `latticeExponent`. -/
def latticeCoeff (s : ℂ) (i : ℕ) (u : Fin 2 → ℂ) : ℂ :=
  factorCoeff i (2 * π * u 0) + factorCoeff i (2 * π * u 1) +
    Pi.single (M := fun _ => (Fin 2 → ℂ) → ℂ) 0
      (fun w => s * (2 * π * w 1 - 2 * π * w 0)) i u

variable {p : ℤ} {u : Fin 2 → ℂ} {α₀ β₀ : ℂ}

/-- The domain over the square is open. -/
theorem isOpen_squareDomain : IsOpen squareDomain := by
  simp only [squareDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_re.comp (continuous_apply i))

/-- The angles of a point over the square. -/
theorem re_mem_of_mem_squareDomain (hu : u ∈ squareDomain) (i : Fin 2) :
    (2 * π * u i).re ∈ Ioo 0 (π / 2) := by
  have h := hu i
  rw [show 2 * (π : ℂ) * u i = ((2 * π : ℝ) : ℂ) * u i by push_cast; rfl, re_ofReal_mul]
  exact ⟨mul_pos Real.two_pi_pos h.1, by nlinarith [h.2, Real.two_pi_pos]⟩

/-- The angles of a point over the square lie over the strip. -/
theorem re_mem_strip_of_mem_squareDomain (hu : u ∈ squareDomain) (i : Fin 2) :
    2 * π * u i ∈ {α : ℂ | 0 < α.re ∧ α.re < π} :=
  ⟨(re_mem_of_mem_squareDomain hu i).1,
    lt_trans (re_mem_of_mem_squareDomain hu i).2 (half_lt_self Real.pi_pos)⟩

/-- The rate is holomorphic over the square. -/
theorem differentiableOn_latticeRate (p : ℤ) : DifferentiableOn ℂ (latticeRate p) squareDomain := by
  have hl : ∀ i, DifferentiableOn ℂ (fun u : Fin 2 → ℂ => lob (2 * π * u i)) squareDomain :=
    fun i => DifferentiableOn.comp (t := {α : ℂ | 0 < α.re ∧ α.re < π})
      (fun α hα => (hasDerivAt_lob hα.1 hα.2).differentiableAt.differentiableWithinAt)
      (by fun_prop) fun u hu => re_mem_strip_of_mem_squareDomain hu i
  have hq : Differentiable ℂ fun u : Fin 2 → ℂ => π * I * (2 * π * u 1 - 2 * π * u 0) +
      I * p * (2 * π * u 1 - 2 * π * u 0) ^ 2 / 4 := by fun_prop
  exact ((((hl 0).add (hl 1)).add hq.differentiableOn).const_mul (4 * (π : ℂ))⁻¹).congr
    fun u _ => by
      simp only [latticeRate, potential, Pi.add_apply]
      ring

/-- The derivative of the rate along a line. -/
theorem hasDerivAt_latticeRate (hu : u ∈ squareDomain) (v : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℂ => latticeRate p (u + t • v)) (∑ i, latticeGradient p u i * v i) 0 := by
  have hl : ∀ i, HasDerivAt (fun t : ℂ => 2 * π * (u i + t * v i)) (2 * π * v i) 0 := fun i => by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (u i)).const_mul
      (2 * (π : ℂ))
  have hd := (hl 1).sub (hl 0)
  have h : ∀ i, HasDerivAt (fun t : ℂ => lob (2 * π * (u i + t * v i)))
      (lobDeriv (2 * π * u i) * (2 * π * v i)) 0 := fun i =>
    (hasDerivAt_lob (re_mem_strip_of_mem_squareDomain hu i).1
      (re_mem_strip_of_mem_squareDomain hu i).2).comp_of_eq (0 : ℂ) (hl i) (by simp)
  refine ((((((h 0).add (h 1)).add (hd.const_mul (π * I))).add
    (((hd.pow 2).const_mul (I * p)).div_const 4)).div_const (4 * (π : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [latticeRate, potential])).congr_deriv ?_
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [latticeGradient, Fin.sum_univ_two]
  field_simp
  ring

/-- The derivative of the gradient along a line. -/
theorem hasDerivAt_latticeGradient (hu : u ∈ squareDomain) (v : Fin 2 → ℂ) (i : Fin 2) :
    HasDerivAt (fun t : ℂ => latticeGradient p (u + t • v) i)
      (∑ j, latticeHessian p u i j * v j) 0 := by
  have hl : ∀ i, HasDerivAt (fun t : ℂ => 2 * π * (u i + t * v i)) (2 * π * v i) 0 := fun i => by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (u i)).const_mul
      (2 * (π : ℂ))
  have hd := (((hl 1).sub (hl 0)).const_mul (I * p)).div_const 2
  have h : ∀ i, HasDerivAt (fun t : ℂ => lobDeriv (2 * π * (u i + t * v i)))
      (-2 * Complex.cot (2 * π * u i) * (2 * π * v i)) 0 := fun i =>
    (hasDerivAt_lobDeriv (re_mem_strip_of_mem_squareDomain hu i).1
      (re_mem_strip_of_mem_squareDomain hu i).2).comp_of_eq (0 : ℂ) (hl i) (by simp)
  fin_cases i
  · refine (((((h 0).sub_const (π * I)).sub hd).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [latticeGradient])).congr_deriv ?_
    simp [latticeHessian, Fin.sum_univ_two]
    ring
  · refine (((((h 1).add_const (π * I)).add hd).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [latticeGradient])).congr_deriv ?_
    simp [latticeHessian, Fin.sum_univ_two]
    ring

/-- The expansion of the exponent. -/
theorem hasExponentExpansion_latticeExponent (p : ℤ) (s : ℂ) :
    HasExponentExpansion squareDomain (latticeExponent p s) (latticeRate p) (latticeCoeff s) := by
  have hc : ∀ i, HasExponentExpansion squareDomain
      (fun r u => factorExponent r (2 * π * u i)) (fun u => lob (2 * π * u i) / (4 * π))
      (fun n u => factorCoeff n (2 * π * u i)) := fun i =>
    hasExponentExpansion_factorExponent.comp (l := fun u : Fin 2 → ℂ => 2 * π * u i) (by fun_prop)
      fun u hu => re_mem_strip_of_mem_squareDomain hu i
  refine (((hc 0).add (hc 1)).add (hasExponentExpansion_mul_add squareDomain _ _)).congr
    (Eventually.of_forall fun _ _ _ => rfl) (fun u _ => ?_) fun _ _ _ => rfl
  simp only [latticeRate, potential]
  ring

/-- The exponent is holomorphic over the square. -/
theorem differentiableOn_latticeExponent (p : ℤ) (s : ℂ) {r : ℕ} (hr : 2 ≤ r) :
    DifferentiableOn ℂ (latticeExponent p s r) squareDomain := by
  have hc : ∀ i, DifferentiableOn ℂ (fun u : Fin 2 → ℂ => factorExponent r (2 * π * u i))
      squareDomain := fun i => (differentiableOn_factorExponent hr).comp (by fun_prop)
    fun u hu => re_mem_strip_of_mem_squareDomain hu i
  exact ((hc 0).add (hc 1)).add (by fun_prop)

/-- The coefficients are holomorphic over the square. -/
theorem differentiableOn_latticeCoeff (s : ℂ) (i : ℕ) :
    DifferentiableOn ℂ (latticeCoeff s i) squareDomain := by
  have hc : ∀ j, DifferentiableOn ℂ (fun u : Fin 2 → ℂ => factorCoeff i (2 * π * u j))
      squareDomain := fun j => (differentiableOn_factorCoeff i).comp (by fun_prop)
    fun u hu => re_mem_strip_of_mem_squareDomain hu j
  refine ((hc 0).add (hc 1)).add ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [Pi.single_eq_same]
    fun_prop
  · rw [Pi.single_eq_of_ne hi]
    exact differentiableOn_const 0

/-- The summand over the square as the difference of two exponentials. -/
theorem boxPhase_mul_factor_mul_factor (p : ℤ) (r : ℕ) (u : Fin 2 → ℂ) :
    boxPhase p r 0 0 (2 * π * u 0) (2 * π * u 1) * factor r (2 * π * u 0) *
        factor r (2 * π * u 1) =
      I / r * (cexp (latticeExponent p (-I / 2) r u) - cexp (latticeExponent p (I / 2) r u)) := by
  have hs : ((Real.sqrt (2 / r) : ℝ) : ℂ) * ((Real.sqrt (2 / r) : ℝ) : ℂ) = 2 / r := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  set α := 2 * (π : ℂ) * u 0
  set β := 2 * (π : ℂ) * u 1
  set q := (π * I * (β - α) + I * p * (β - α) ^ 2 / 4) / (4 * (π : ℂ))
  have he : ∀ s : ℂ, cexp (latticeExponent p s r u) =
      cexp (factorExponent r α) * cexp (factorExponent r β) * cexp (r * q) *
        cexp (s * (β - α)) := fun s => by
    rw [latticeExponent, exp_add, exp_add, exp_add, mul_assoc _ (cexp (r * q))]
  simp only [boxPhase, he, factor_eq, Prod.fst_zero, Prod.snd_zero, ofReal_zero, zero_mul,
    add_zero, mul_zero, sub_zero, Complex.sin]
  rw [show (r : ℂ) / (4 * π) * (π * I * (β - α) + I * p * (β - α) ^ 2 / 4) = r * q by ring,
    show -((β - α) / 2) * I = -I / 2 * (β - α) by ring,
    show (β - α) / 2 * I = I / 2 * (β - α) by ring]
  linear_combination (cexp (factorExponent r α) * cexp (factorExponent r β) * cexp (r * q) *
    ((cexp (-I / 2 * (β - α)) - cexp (I / 2 * (β - α))) * I / 2)) * hs

/-- The leading term at the saddle is not zero: the sine does not vanish. -/
theorem IsSaddle.exp_sub_exp_ne_zero (h : IsSaddle p α₀ β₀) (hp : 5 ≤ p) :
    cexp (-I / 2 * (β₀ - α₀)) - cexp (I / 2 * (β₀ - α₀)) ≠ 0 := by
  intro he
  have h2 := congrArg norm (sub_eq_zero.1 he)
  rw [norm_exp, norm_exp, Real.exp_eq_exp] at h2
  simp [mul_re] at h2
  rcases h2 with h2 | h2 <;> linarith [(h.im_signs hp).2.1, (h.im_signs hp).2.2]

/-- **The integral through the saddle.** -/
theorem exists_isBigO_saddle_integral (hp : 5 ≤ p) (h : IsSaddle p α₀ β₀) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ∀ᶠ R in 𝓝[>] (0 : ℝ),
      (fun r : ℕ => (r : ℂ) ^ 2 * (∫ x in closedBall (unscale (α₀.re, β₀.re)) R,
          boxPhase p r 0 0 (2 * π * complexPoint x (unscale (α₀.im, β₀.im)) 0)
              (2 * π * complexPoint x (unscale (α₀.im, β₀.im)) 1) *
            factor r (2 * π * complexPoint x (unscale (α₀.im, β₀.im)) 0) *
            factor r (2 * π * complexPoint x (unscale (α₀.im, β₀.im)) 1)) /
          (γ * cexp ((r : ℂ) / (4 * π) * potential p α₀ β₀)) - 1) =O[atTop]
        fun r : ℕ => (r : ℝ)⁻¹ := by
  have hπ := Real.pi_pos
  set x₀ := unscale (α₀.re, β₀.re) with hx₀
  set v := unscale (α₀.im, β₀.im) with hv
  set z₀ := complexPoint x₀ v with hz₀
  have hα : 2 * π * z₀ 0 = α₀ := by
    simp [hz₀, hx₀, hv, unscale]
    field_simp
    exact re_add_im α₀
  have hβ : 2 * π * z₀ 1 = β₀ := by
    simp [hz₀, hx₀, hv, unscale]
    field_simp
    exact re_add_im β₀
  set J := ∫ u : Fin 2 → ℝ, cexp (saddleForm (latticeRate p) z₀ (realVec u)) with hJ
  refine ⟨I * (cexp (-I / 2 * (β₀ - α₀)) - cexp (I / 2 * (β₀ - α₀))) * J, ?_⟩
  have hV : IsOpen {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioo 0 (1 / 4)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hscale : ∀ a ∈ Ioo 0 (π / 2), a / (2 * π) ∈ Ioo (0 : ℝ) (1 / 4) := fun a ha =>
    ⟨div_pos ha.1 Real.two_pi_pos, (div_lt_iff₀ Real.two_pi_pos).2 (by linarith [ha.2])⟩
  have hx₀V : ∀ i, x₀ i ∈ Ioo 0 (1 / 4) := fun i => by
    fin_cases i
    · exact hscale _ h.re_mem_left
    · exact hscale _ h.re_mem_right
  have hz₀U : z₀ ∈ squareDomain := fun i => by simpa [hz₀] using hx₀V i
  have hfd := differentiableOn_latticeRate p
  have hfg : ∀ z ∈ squareDomain, ∀ᶠ w in 𝓝 z, ∀ u, HasDerivAt
      (fun t : ℂ => latticeRate p (w + t • u)) (∑ i, latticeGradient p w i * u i) 0 := fun z hz =>
    (isOpen_squareDomain.eventually_mem hz).mono fun w hw u => hasDerivAt_latticeRate hw u
  have hcrit : fderiv ℂ (latticeRate p) z₀ = 0 := by
    refine fderiv_eq_zero_of_gradient isOpen_squareDomain hz₀U hfd
      (hasDerivAt_latticeRate hz₀U) (funext fun i => ?_)
    fin_cases i <;> simp [latticeGradient, hα, hβ, h.deriv_left, h.deriv_right]
  -- a small ball
  have hball : ∀ᶠ R in 𝓝[>] (0 : ℝ),
      0 < R ∧ closedBall x₀ R ⊆ {x | ∀ i, x i ∈ Ioo 0 (1 / 4)} := by
    obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx₀V)
    filter_upwards [Ioc_mem_nhdsGT hρ] with R hR
    exact ⟨hR.1, (closedBall_subset_closedBall hR.2).trans hsub⟩
  have hmax : ∀ R, closedBall x₀ R ⊆ {x | ∀ i, x i ∈ Ioo 0 (1 / 4)} → 0 ≤ R →
      ∃ c > 0, ∀ x ∈ closedBall (0 : Fin 2 → ℝ) R,
        (latticeRate p (z₀ + realVec x)).re ≤ (latticeRate p z₀).re - c * ‖x‖ ^ 2 := by
    intro R hR hR0
    have hmem : ∀ x ∈ closedBall x₀ R, complexPoint x v ∈ squareDomain := fun x hx i => by
      simpa using hR hx i
    set κ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x i => (Complex.cot (2 * π * complexPoint x v i)).re
    have hκc : ∀ i, ContinuousOn (fun x => κ x i) (closedBall x₀ R) := fun i => by
      simp only [κ, Complex.cot_eq_cos_div_sin]
      refine continuous_re.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun x hx h0 => ?_)
      have := re_sin_pos (re_mem_strip_of_mem_squareDomain (hmem x hx) i).1
        (re_mem_strip_of_mem_squareDomain (hmem x hx) i).2
      rw [h0] at this
      simp at this
    obtain ⟨c, hc, hcle⟩ := (isCompact_closedBall x₀ R).exists_forall_le'
      (f := fun x => 2 * π * min (κ x 0) (κ x 1))
      (continuousOn_const.mul ((hκc 0).inf (hκc 1))) (a := 0) fun x hx => by
        have hpos : ∀ i, 0 < κ x i := fun i =>
          re_cot_pos (re_mem_of_mem_squareDomain (hmem x hx) i).1
            (re_mem_of_mem_squareDomain (hmem x hx) i).2
        exact mul_pos Real.two_pi_pos (lt_min (hpos 0) (hpos 1))
    refine ⟨c / 2, half_pos hc, fun x hx => ?_⟩
    have hx' : x₀ + x ∈ closedBall x₀ R := by
      simpa [mem_closedBall, dist_eq_norm] using hx
    have key := re_le_sub_of_convex (c := c) isOpen_squareDomain hfd (convex_closedBall x₀ R)
      (mem_closedBall_self hR0) hcrit hmem (fun y hy w => ?_) _ hx'
    · rw [add_sub_cancel_left] at key
      convert key using 4
      funext i
      simp [hz₀, realVec]
      ring
    refine re_iteratedDeriv_two_le (hfg _ (hmem y hy))
      (fun u i => hasDerivAt_latticeGradient (hmem y hy) u i) (fun w => ?_) hc.le w
    have hy' := hcle y hy
    have h0 := mul_le_mul_of_nonneg_right
      (hy'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.two_pi_pos.le))
      (sq_nonneg (w 0))
    have h1 := mul_le_mul_of_nonneg_right
      (hy'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.two_pi_pos.le))
      (sq_nonneg (w 1))
    simp [κ, latticeHessian, Fin.sum_univ_two] at h0 h1 ⊢
    linarith
  obtain ⟨R₁, hR₁, hsub₁⟩ := hball.exists
  have hJ0 : J ≠ 0 := by
    obtain ⟨c, hc, hle⟩ := hmax R₁ hsub₁ hR₁.le
    exact integral_exp_saddleForm_ne_zero isOpen_squareDomain hz₀U hfd hcrit
      (closedBall_mem_nhds 0 hR₁) hc hle (hfg z₀ hz₀U)
      fun u i => hasDerivAt_latticeGradient hz₀U u i
  refine ⟨mul_ne_zero (mul_ne_zero I_ne_zero (h.exp_sub_exp_ne_zero hp)) hJ0, ?_⟩
  filter_upwards [hball] with R hR
  obtain ⟨hR0, hsub⟩ := hR
  obtain ⟨c, hc, hle⟩ := hmax R hsub hR0.le
  set S := closedBall (0 : Fin 2 → ℝ) R
  have hchart : ∀ x, complexPoint (x₀ + x) v = z₀ + realVec x := fun x => funext fun i => by
    simp [hz₀, realVec]
    ring
  have hSU : ∀ x ∈ S, z₀ + realVec x ∈ squareDomain := fun x hx i => by
    rw [← hchart]
    simpa using hsub (show x₀ + x ∈ closedBall x₀ R by
      simpa [S, mem_closedBall, dist_eq_norm] using hx) i
  have hcont : ∀ (s : ℂ) (r : ℕ), 2 ≤ r →
      ContinuousOn (fun x => latticeExponent p s r (z₀ + realVec x)) S := fun s r hr =>
    (differentiableOn_latticeExponent p s hr).continuousOn.comp
      (continuous_const.add continuous_realVec).continuousOn hSU
  have hexp : ∀ s, (fun r : ℕ => (r : ℂ) * (∫ x in S,
      cexp (latticeExponent p s r (z₀ + realVec x) - r * latticeRate p z₀)) -
        cexp (s * (β₀ - α₀)) * J) =O[atTop] fun r : ℕ => (r : ℝ)⁻¹ := fun s => by
    obtain ⟨γ, hγ0, hγ⟩ := exists_saddle_expansion (z₀ := z₀) (f := latticeRate p)
      (a := latticeCoeff s) (h := fun r x => latticeExponent p s r (z₀ + realVec x))
      isOpen_squareDomain (isCompact_closedBall 0 R) (closedBall_mem_nhds 0 hR0) hSU hfd hcrit hc
      hle (differentiableOn_latticeCoeff s)
      ((eventually_ge_atTop 2).mono fun r hr => hcont s r hr) fun n => by
        obtain ⟨C, hC⟩ := hasExponentExpansion_latticeExponent p s
          ((fun x => z₀ + realVec x) '' S) (image_subset_iff.2 hSU)
          ((isCompact_closedBall 0 R).image (continuous_const.add continuous_realVec)) n
        exact ⟨C, hC.mono fun N hN x hx => hN _ (mem_image_of_mem _ hx)⟩
    refine (hγ 0).congr (fun r => ?_) fun r => by simp
    have ha : latticeCoeff s 0 z₀ = s * (β₀ - α₀) := by
      simp [latticeCoeff, factorCoeff_zero, hα, hβ]
    simp [S, hγ0, ha, hJ, Real.mul_self_sqrt, sq]
  set γ := I * (cexp (-I / 2 * (β₀ - α₀)) - cexp (I / 2 * (β₀ - α₀))) * J with hγdef
  have hγne : γ ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero (h.exp_sub_exp_ne_zero hp)) hJ0
  refine (((hexp (-I / 2)).sub (hexp (I / 2))).const_mul_left (I / γ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf0 : (r : ℂ) / (4 * π) * potential p α₀ β₀ = r * latticeRate p z₀ := by
    rw [latticeRate, hα, hβ]
    ring
  have hint : ∀ s, IntegrableOn
      (fun x => cexp (latticeExponent p s r (z₀ + realVec x) - r * latticeRate p z₀)) S volume :=
    fun s => ((hcont s r hr).sub continuousOn_const).cexp.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hshift := (measurePreserving_add_left volume x₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x₀)
    (fun x => boxPhase p r 0 0 (2 * π * complexPoint x v 0) (2 * π * complexPoint x v 1) *
      factor r (2 * π * complexPoint x v 0) * factor r (2 * π * complexPoint x v 1))
    (closedBall x₀ R)
  rw [preimage_add_closedBall, sub_self] at hshift
  rw [← hshift, hf0]
  simp only [boxPhase_mul_factor_mul_factor, hchart]
  have hI : (∫ x in S, I / (r : ℂ) * (cexp (latticeExponent p (-I / 2) r (z₀ + realVec x)) -
      cexp (latticeExponent p (I / 2) r (z₀ + realVec x)))) =
      I / r * cexp (r * latticeRate p z₀) *
        ((∫ x in S, cexp (latticeExponent p (-I / 2) r (z₀ + realVec x) - r * latticeRate p z₀)) -
          ∫ x in S, cexp (latticeExponent p (I / 2) r (z₀ + realVec x) -
            r * latticeRate p z₀)) := by
    rw [← integral_sub (hint _) (hint _), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [exp_sub]
    field_simp
  rw [hI]
  have he := exp_ne_zero ((r : ℂ) * latticeRate p z₀)
  set I₁ := ∫ x in S, cexp (latticeExponent p (-I / 2) r (z₀ + realVec x) - r * latticeRate p z₀)
  set I₂ := ∫ x in S, cexp (latticeExponent p (I / 2) r (z₀ + realVec x) - r * latticeRate p z₀)
  set e₁ := cexp (-I / 2 * (β₀ - α₀))
  set e₂ := cexp (I / 2 * (β₀ - α₀))
  field_simp
  rw [hγdef]
  ring

end WRT.FigureEightAsymptotics

end
