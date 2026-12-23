import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Simplex
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The terms of a double twist knot over the simplex

Over the interior of the simplex the terms are holomorphic, and they are the exponentials of the
potential times a function that converges locally uniformly.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.simplexLimit`: the limit of that function.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.tendstoLocallyUniformlyOn_simplexTerm`: the limit.
* `KashaevVolumeConjecture.DoubleTwist.differentiableOn_simplexTerm`: the terms are holomorphic.
* `KashaevVolumeConjecture.DoubleTwist.deriv_deriv_simplexTerm`: their mixed derivative.
-/

noncomputable section

open Complex Filter Set Topology
open WRT.FigureEightAsymptotics (factorExponent lob lobDeriv)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

variable {N : ℕ} {k l : ℤ} {z : Fin 3 → ℂ}

/-- The exponent of the interpolated products of sines at a shifted angle. -/
theorem tendsto_factorExponent_add {α : ℂ} (hα : α ∈ angleStrip) (w : ℂ) :
    Tendsto (fun p : ℕ × ℂ => factorExponent (2 * p.1) (p.2 + w / p.1) - p.1 * lob p.2 / (2 * π))
      (atTop ×ˢ 𝓝 α) (𝓝 (w * lobDeriv α / (2 * π))) := by
  have hs : Tendsto (fun p : ℕ × ℂ => p.2 + w / p.1) (atTop ×ˢ 𝓝 α) (𝓝 α) := by
    have h1 : Tendsto (fun n : ℕ => w / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat w
    simpa using tendsto_snd.add (h1.comp tendsto_fst)
  have hn : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 α, (p.1 : ℂ) ≠ 0 :=
    tendsto_fst.eventually ((eventually_ne_atTop 0).mono fun _ h => Nat.cast_ne_zero.2 h)
  have hd : HasStrictDerivAt lob (lobDeriv α) α := by
    have h : DifferentiableOn ℂ lob angleStrip := fun z hz =>
      (WRT.FigureEightAsymptotics.hasDerivAt_lob hz.1
        hz.2).differentiableAt.differentiableWithinAt
    have h2 := (h.analyticAt (isOpen_angleStrip.mem_nhds hα)).hasStrictDerivAt
    rwa [(WRT.FigureEightAsymptotics.hasDerivAt_lob hα.1 hα.2).deriv] at h2
  have h1 : Tendsto (fun p : ℕ × ℂ => p.1 * (lob (p.2 + w / p.1) - lob p.2)) (atTop ×ˢ 𝓝 α)
      (𝓝 (w * lobDeriv α)) := by
    have h2 := hd.isLittleO.comp_tendsto (hs.prodMk_nhds tendsto_snd)
    have h3 : (fun p : ℕ × ℂ => (p.1 : ℂ) * (p.2 + w / p.1 - p.2)) =O[atTop ×ˢ 𝓝 α]
        fun _ => (1 : ℂ) := by
      refine .of_bound ‖w‖ (hn.mono fun p hp => ?_)
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hp, norm_one, mul_one]
    have h4 := ((Asymptotics.isLittleO_one_iff ℂ).1 (((Asymptotics.isBigO_refl
      (fun p : ℕ × ℂ => (p.1 : ℂ)) _).mul_isLittleO h2).trans_isBigO h3)).add_const
        (w * lobDeriv α)
    rw [zero_add] at h4
    refine h4.congr' (hn.mono fun p hp => ?_)
    simp only [Function.comp_apply, add_sub_cancel_left, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    field_simp
    ring
  have h2 : Tendsto (fun p : ℕ × ℂ => factorExponent (2 * p.1) (p.2 + w / p.1) -
      p.1 * lob (p.2 + w / p.1) / (2 * π)) (atTop ×ˢ 𝓝 α) (𝓝 0) := by
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_angleStrip.mem_nhds hα)
    obtain ⟨C, hC⟩ := exists_norm_factorExponent_sub_le (isCompact_closedBall α r) hr'
    refine squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat C).comp tendsto_fst)
    filter_upwards [tendsto_fst.eventually hC, hs.eventually (Metric.closedBall_mem_nhds α hr)]
      with p hp hp' using hp _ hp'
  refine ((h2.add (h1.div_const (2 * π))).congr fun p => ?_).trans_eq ?_
  · ring
  · rw [zero_add]

/-- The limit of the terms, up to the exponentials of the potential. -/
def simplexLimit (z : Fin 3 → ℂ) : ℂ :=
  sin (2 * π * z 0) * sin (2 * π * z 1) / (4 * (sin (π * corner z 0) * sin (π * corner z 1)))

/-- Over the interior of the simplex the sines of the angles do not vanish. -/
theorem sin_pi_mul_corner_ne_zero (hz : z ∈ simplexDomain) (i : Fin 4) :
    sin (π * corner z i) ≠ 0 := fun h => by
  have h1 := WRT.FigureEightAsymptotics.re_sin_pos (pi_mul_corner_mem hz i).1
    (pi_mul_corner_mem hz i).2
  rw [h, zero_re] at h1
  exact h1.false

/-- The limit is continuous over the interior of the simplex. -/
theorem continuousOn_simplexLimit : ContinuousOn simplexLimit simplexDomain := by
  have h1 : ∀ i, Continuous fun z => sin (π * corner z i) := fun i =>
    continuous_sin.comp ((differentiable_corner i).continuous.const_mul _)
  unfold simplexLimit
  exact ContinuousOn.div (by fun_prop) (continuous_const.mul ((h1 0).mul (h1 1))).continuousOn
    fun z hz => mul_ne_zero (by norm_num) (mul_ne_zero (sin_pi_mul_corner_ne_zero hz 0)
      (sin_pi_mul_corner_ne_zero hz 1))

/-- The terms and the exponentials of the potential. -/
theorem tendsto_simplexTerm (k l : ℤ) (hz : z ∈ simplexDomain) :
    Tendsto (fun p : ℕ × (Fin 3 → ℂ) =>
      simplexTerm p.1 k l p.2 * cexp (-(p.1 * simplexPotential k l p.2))) (atTop ×ˢ 𝓝 z)
        (𝓝 (simplexLimit z)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ∀ i, Tendsto (fun p : ℕ × (Fin 3 → ℂ) =>
      factorExponent (2 * p.1) (π * (corner p.2 i + cornerOffset p.1 i)) -
        p.1 * lob (π * corner p.2 i) / (2 * π)) (atTop ×ˢ 𝓝 z)
        (𝓝 (cornerOffset 1 i * lobDeriv (π * corner z i) / 2)) := by
    intro i
    have h2 : Tendsto (fun p : ℕ × (Fin 3 → ℂ) => (p.1, (π * corner p.2 i : ℂ))) (atTop ×ˢ 𝓝 z)
        (atTop ×ˢ 𝓝 (π * corner z i)) :=
      tendsto_fst.prodMk
        (((differentiable_corner i).continuous.const_mul _).continuousAt.tendsto.comp tendsto_snd)
    refine (((tendsto_factorExponent_add (pi_mul_corner_mem hz i)
      (π * cornerOffset 1 i)).comp h2).congr fun p => ?_).trans_eq ?_
    · have : π * cornerOffset 1 i / p.1 = π * cornerOffset p.1 i := by
        fin_cases i <;> simp [cornerOffset] <;> ring
      simp only [Function.comp_apply, this, mul_add]
    · congr 1
      field_simp
  have h3 : ∀ j, Tendsto (fun p : ℕ × (Fin 3 → ℂ) => sin (2 * π * p.2 j)) (atTop ×ˢ 𝓝 z)
      (𝓝 (sin (2 * π * z j))) := fun j =>
    (by fun_prop : Continuous fun z : Fin 3 → ℂ => sin (2 * π * z j)).continuousAt.tendsto.comp
      tendsto_snd
  refine (((h3 0).mul (h3 1)).mul (tendsto_finsetProd Finset.univ fun i _ =>
    (h1 i).cexp.pow 2) |>.congr fun p => ?_).trans_eq ?_
  · simp only [Fin.prod_univ_four, simplexTerm, simplexPotential, simplexRate, Fin.sum_univ_four,
      ← exp_nat_mul, mul_assoc, ← exp_add]
    congr 3
    push_cast
    field_simp
    ring
  · have h4 : ∀ i, cexp (lobDeriv (π * corner z i) / 2) = 1 / (2 * sin (π * corner z i)) := by
      intro i
      obtain ⟨h5, h6⟩ := pi_mul_corner_mem hz i
      rw [WRT.FigureEightAsymptotics.lobDeriv_eq h5 h6, mul_div_right_comm, neg_div, div_self
        two_ne_zero, neg_one_mul, exp_neg,
        exp_log (mul_ne_zero two_ne_zero (sin_pi_mul_corner_ne_zero hz i)), one_div]
    have h5 := sin_pi_mul_corner_ne_zero hz 0
    have h6 := sin_pi_mul_corner_ne_zero hz 1
    have h7 : ∏ i, cexp (cornerOffset 1 i * lobDeriv (π * corner z i) / 2) ^ 2 =
        cexp (lobDeriv (π * corner z 0) / 2) * cexp (lobDeriv (π * corner z 1) / 2) := by
      simp only [Fin.prod_univ_four, cornerOffset, Matrix.cons_val, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    rw [h7, h4, h4, simplexLimit]
    congr 1
    field_simp
    ring

/-- **The limit of the terms** over the interior of the simplex. -/
theorem tendstoLocallyUniformlyOn_simplexTerm (k l : ℤ) :
    TendstoLocallyUniformlyOn
      (fun N z => simplexTerm N k l z * cexp (-(N * simplexPotential k l z))) simplexLimit atTop
        simplexDomain := by
  refine isOpen_simplexDomain.tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => ?_
  have h1 := continuousOn_simplexLimit.continuousAt (isOpen_simplexDomain.mem_nhds hz)
  have h2 := (h1.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z))).prodMk_nhds
    (tendsto_simplexTerm k l hz)
  exact h2.mono_right (nhds_le_uniformity _)

/-- The angles of the four products of sines. -/
def simplexAngle (N : ℕ) (z : Fin 3 → ℂ) (i : Fin 4) : ℂ := π * (corner z i + cornerOffset N i)

/-- The exponent of the terms. -/
def simplexExponent (N : ℕ) (k l : ℤ) (z : Fin 3 → ℂ) : ℂ :=
  π * I * N * (k * (z 0 - 1 / 2) ^ 2 + l * (z 1 - 1 / 2) ^ 2) +
    2 * ∑ i, factorExponent (2 * N) (simplexAngle N z i)

/-- The terms in terms of their exponents. -/
theorem simplexTerm_eq (N : ℕ) (k l : ℤ) (z : Fin 3 → ℂ) :
    simplexTerm N k l z =
      sin (2 * π * z 0) * sin (2 * π * z 1) * cexp (simplexExponent N k l z) := by
  simp only [simplexTerm, simplexExponent, simplexAngle, Fin.prod_univ_four, Fin.sum_univ_four,
    ← exp_nat_mul, mul_assoc, ← exp_add]
  congr 3
  push_cast
  ring

/-- The terms are holomorphic where the angles of the products of sines are in the strip. -/
theorem differentiableAt_simplexTerm (hN : N ≠ 0) (hz : ∀ i, simplexAngle N z i ∈ angleStrip) :
    DifferentiableAt ℂ (simplexTerm N k l) z := by
  have h1 : ∀ i, DifferentiableAt ℂ (fun z => factorExponent (2 * N) (simplexAngle N z i)) z :=
    fun i => DifferentiableAt.comp z
      ((WRT.FigureEightAsymptotics.differentiableOn_factorExponent (r := 2 * N)
        (by omega)).differentiableAt (isOpen_angleStrip.mem_nhds (hz i)))
        (((differentiable_corner i z).add_const _).const_mul _)
  rw [funext (simplexTerm_eq N k l)]
  exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.cexp
    (.add (by fun_prop) (.const_mul (.fun_sum fun i _ => h1 i) _)))

/-- **The terms are holomorphic** away from the boundary of the simplex. -/
theorem differentiableOn_simplexTerm {η : ℝ} (hN : 1 ≤ 2 * η * N) :
    DifferentiableOn ℂ (simplexTerm N k l) {z | ∀ i, η < (corner z i).re} := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have hη : 1 / (2 * N) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hη0 : 0 < 1 / (2 * (N : ℝ)) := by positivity
  intro z hz
  refine (differentiableAt_simplexTerm hN0 fun i => ?_).differentiableWithinAt
  have h1 := congrArg re (sum_corner z)
  rw [Fin.sum_univ_four, add_re, add_re, add_re, one_re] at h1
  have h2 : ((1 : ℂ) / (2 * N)).re = 1 / (2 * N) := by
    rw [← ofReal_natCast, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_one, ← ofReal_div, ofReal_re]
  have h3 : 0 < (corner z i + cornerOffset N i).re ∧ (corner z i + cornerOffset N i).re < 1 := by
    have h4 := hz 0
    have h5 := hz 1
    have h6 := hz 2
    have h7 := hz 3
    fin_cases i <;> simp only [cornerOffset, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, add_re, h2, zero_re] <;> constructor <;> linarith
  constructor <;> rw [simplexAngle, re_ofReal_mul]
  · exact mul_pos Real.pi_pos h3.1
  · simpa using mul_lt_mul_of_pos_left h3.2 Real.pi_pos

/-- The derivative of the exponent at `z` in the direction `w`. -/
def simplexSlope (N : ℕ) (k l : ℤ) (z w : Fin 3 → ℂ) : ℂ :=
  2 * π * (I * N * (k * (z 0 - 1 / 2) * w 0 + l * (z 1 - 1 / 2) * w 1) +
    ∑ i, deriv (factorExponent (2 * N)) (simplexAngle N z i) * (corner w i - corner 0 i))

section Curve

variable {γ : ℂ → Fin 3 → ℂ} {γ' : Fin 3 → ℂ} {t : ℂ}

/-- The derivative of the angle of a product of sines along a curve. -/
theorem hasDerivAt_simplexAngle (hγ : HasDerivAt γ γ' t) (i : Fin 4) :
    HasDerivAt (fun t => simplexAngle N (γ t) i) (π * (corner γ' i - corner 0 i)) t := by
  have h := hasDerivAt_pi.1 hγ
  refine HasDerivAt.const_mul _ (HasDerivAt.add_const _ ?_)
  fin_cases i
  · simpa [corner] using (h 2).fun_sub (h 0)
  · simpa [corner] using (h 2).fun_sub (h 1)
  · simpa [corner] using ((h 0).fun_add (h 1)).fun_sub (h 2)
  · simpa [corner] using (h 2).const_sub 1

/-- The derivative of the exponent along a curve. -/
theorem hasDerivAt_simplexExponent (hγ : HasDerivAt γ γ' t) (hN : N ≠ 0)
    (hz : ∀ i, simplexAngle N (γ t) i ∈ angleStrip) :
    HasDerivAt (fun t => simplexExponent N k l (γ t)) (simplexSlope N k l (γ t) γ') t := by
  have h1 : ∀ i, HasDerivAt (factorExponent (2 * N))
      (deriv (factorExponent (2 * N)) (simplexAngle N (γ t) i)) (simplexAngle N (γ t) i) := fun i =>
    ((WRT.FigureEightAsymptotics.differentiableOn_factorExponent (by omega)).differentiableAt
      (isOpen_angleStrip.mem_nhds (hz i))).hasDerivAt
  have h2 := hasDerivAt_pi.1 hγ
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (h1 i).comp t (hasDerivAt_simplexAngle hγ i)
  refine ((((((h2 0).sub_const (1 / 2)).pow 2).const_mul (k : ℂ)).fun_add
    ((((h2 1).sub_const (1 / 2)).pow 2).const_mul (l : ℂ))).const_mul (π * I * N)).fun_add
      (h3.const_mul 2) |>.congr_deriv ?_
  simp only [simplexSlope, Fin.sum_univ_four]
  push_cast
  ring

end Curve

/-- The first coordinate line. -/
theorem hasDerivAt_vec_fst (u v s : ℂ) : HasDerivAt (fun u => ![u, v, s]) ![1, 0, 0] u := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivAt_id u
  · exact hasDerivAt_const u v
  · exact hasDerivAt_const u s

/-- The second coordinate line. -/
theorem hasDerivAt_vec_snd (u v s : ℂ) : HasDerivAt (fun v => ![u, v, s]) ![0, 1, 0] v := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivAt_const v u
  · exact hasDerivAt_id v
  · exact hasDerivAt_const v s

/-- **The mixed derivative of the terms** in the two colours. -/
theorem deriv_deriv_simplexTerm {u v s : ℂ} (hN : N ≠ 0)
    (hz : ∀ i, simplexAngle N ![u, v, s] i ∈ angleStrip) :
    deriv (fun u => deriv (fun v => simplexTerm N k l ![u, v, s]) v) u =
      ((2 * π * cos (2 * π * u) + sin (2 * π * u) * simplexSlope N k l ![u, v, s] ![1, 0, 0]) *
        (2 * π * cos (2 * π * v) + sin (2 * π * v) * simplexSlope N k l ![u, v, s] ![0, 1, 0]) +
          2 * π ^ 2 * sin (2 * π * u) * sin (2 * π * v) *
            deriv (deriv (factorExponent (2 * N))) (simplexAngle N ![u, v, s] 2)) *
              cexp (simplexExponent N k l ![u, v, s]) := by
  have hsin : ∀ t : ℂ, HasDerivAt (fun t => sin (2 * π * t)) (2 * π * cos (2 * π * t)) t := fun t =>
    ((Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_mul (2 * π : ℂ))).congr_deriv (by ring)
  have h1 : (fun u => deriv (fun v => simplexTerm N k l ![u, v, s]) v) =ᶠ[𝓝 u] fun u =>
      sin (2 * π * u) * (2 * π * cos (2 * π * v) + sin (2 * π * v) *
        simplexSlope N k l ![u, v, s] ![0, 1, 0]) * cexp (simplexExponent N k l ![u, v, s]) := by
    have h2 : ∀ᶠ u in 𝓝 u, ∀ i, simplexAngle N ![u, v, s] i ∈ angleStrip :=
      eventually_all.2 fun i => (hasDerivAt_simplexAngle (hasDerivAt_vec_fst u v s) i).continuousAt
        |>.eventually_mem (isOpen_angleStrip.mem_nhds (hz i))
    filter_upwards [h2] with u hu
    have h3 := ((hsin v).const_mul (sin (2 * π * u))).fun_mul
      (hasDerivAt_simplexExponent (k := k) (l := l) (hasDerivAt_vec_snd u v s) hN hu).cexp
    simp only [simplexTerm_eq, Matrix.cons_val]
    rw [h3.deriv]
    ring
  have h4 : HasDerivAt (fun u => simplexSlope N k l ![u, v, s] ![0, 1, 0])
      (2 * π ^ 2 * deriv (deriv (factorExponent (2 * N))) (simplexAngle N ![u, v, s] 2)) u := by
    have h5 : ∀ i, HasDerivAt (deriv (factorExponent (2 * N)))
        (deriv (deriv (factorExponent (2 * N))) (simplexAngle N ![u, v, s] i))
          (simplexAngle N ![u, v, s] i) := fun i =>
      (((WRT.FigureEightAsymptotics.differentiableOn_factorExponent (by omega)).deriv
        isOpen_angleStrip).differentiableAt (isOpen_angleStrip.mem_nhds (hz i))).hasDerivAt
    have h6 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((h5 i).comp u (hasDerivAt_simplexAngle (hasDerivAt_vec_fst u v s) i)).mul_const
        (corner ![0, 1, 0] i - corner 0 i)
    refine (((h6.const_add (I * N * (l * (v - 1 / 2)))).const_mul (2 * π : ℂ)).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun u => by simp [simplexSlope])
    simp [Fin.sum_univ_four, corner]
    ring
  have h7 := ((hsin u).mul ((h4.const_mul (sin (2 * π * v))).const_add
    (2 * π * cos (2 * π * v)))).mul
      (hasDerivAt_simplexExponent (k := k) (l := l) (hasDerivAt_vec_fst u v s) hN hz).cexp
  rw [h1.deriv_eq]
  refine h7.deriv.trans ?_
  simp only [Pi.mul_apply]
  ring

end KashaevVolumeConjecture.DoubleTwist

end
