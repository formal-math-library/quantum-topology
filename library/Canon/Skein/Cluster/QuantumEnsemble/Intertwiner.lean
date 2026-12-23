import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.Lemmas.MeasureTheory.L2Operators
import Canon.Skein.Cluster.QuantumEnsemble.Schwartz
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar


noncomputable section

open MeasureTheory

namespace Complex



open Real in
theorem faddeevDilog_integrand_bound {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (hc2 : γ * c ≤ π / 2) : ∃ K > 0, ∀ t : ℝ,
      K * (1 + t ^ 2) ≤ ‖(t + c * I) * sinh (π * (t + c * I)) * sinh (γ * (t + c * I))‖ ∧
      ∀ z : ℝ, ‖exp ((-I * z) * (t + c * I)) /
        ((t + c * I) * sinh (π * (t + c * I)) * sinh (γ * (t + c * I)))‖ ≤
          Real.exp (z * c) * (K⁻¹ * (1 + t ^ 2)⁻¹) := by
  have hsinh : ∀ u v : ℝ,
      |Real.sinh u| ≤ ‖sinh (u + v * I)‖ ∧ |Real.sin v| ≤ ‖sinh (u + v * I)‖ := fun u v => by
    have h : sinh (u + v * I) = ⟨Real.sinh u * Real.cos v, Real.cosh u * Real.sin v⟩ := by
      apply Complex.ext <;>
        simp only [sinh_add, ← ofReal_sinh, cosh_mul_I, ← ofReal_cos, ← ofReal_cosh, sinh_mul_I,
          ← ofReal_sin, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, mul_zero,
          sub_zero, I_re, I_im, mul_one, sub_self, add_zero, zero_mul, zero_add]
    have h2 : ‖sinh (u + v * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.sin v ^ 2 := by
      rw [← normSq_eq_norm_sq, h, normSq_mk]
      nlinarith [Real.cosh_sq u, Real.sin_sq_add_cos_sq v]
    constructor <;> refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2 <;>
      nlinarith [sq_nonneg (Real.sinh u), sq_nonneg (Real.sin v), sq_abs (Real.sinh u),
        sq_abs (Real.sin v)]
  have hπc : 0 < Real.sin (π * c) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    nlinarith [pi_pos])
  have hγc : 0 < Real.sin (γ * c) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    linarith [pi_pos])
  set a := min c (Real.sin (π * c))
  have ha : 0 < a := lt_min hc hπc
  set K := min (a ^ 2) 1 / 2 * Real.sin (γ * c)
  have hK : 0 < K := by positivity
  set D : ℝ → ℂ := fun t => (t + c * I) * sinh (π * (t + c * I)) * sinh (γ * (t + c * I))
  have hD : ∀ t : ℝ, K * (1 + t ^ 2) ≤ ‖D t‖ := fun t => by
    have e1 : (π : ℂ) * (t + c * I) = ((π * t : ℝ) : ℂ) + ((π * c : ℝ) : ℂ) * I := by
      push_cast; ring
    have e2 : (γ : ℂ) * (t + c * I) = ((γ * t : ℝ) : ℂ) + ((γ * c : ℝ) : ℂ) * I := by
      push_cast; ring
    have hA1 : |t| ≤ ‖(t : ℂ) + c * I‖ := by
      simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] using abs_re_le_norm ((t : ℂ) + c * I)
    have hA2 : c ≤ ‖(t : ℂ) + c * I‖ := by
      simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, abs_of_pos hc] using abs_im_le_norm ((t : ℂ) + c * I)
    obtain ⟨hB1, hB2⟩ := hsinh (π * t) (π * c)
    obtain ⟨-, hC⟩ := hsinh (γ * t) (γ * c)
    rw [← e1] at hB1 hB2
    rw [← e2] at hC
    have hsh : |t| ≤ |Real.sinh (π * t)| := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos pi_pos]
      refine le_trans ?_ (Real.self_le_sinh_iff.2 (by positivity))
      nlinarith [abs_nonneg t, Real.two_le_pi]
    rw [abs_of_pos hπc] at hB2
    rw [abs_of_pos hγc] at hC
    set A := ‖(t : ℂ) + c * I‖
    set B := ‖sinh ((π : ℂ) * (t + c * I))‖
    have hAB : (a ^ 2 + t ^ 2) / 2 ≤ A * B := by
      have hAa : a ≤ A := (min_le_left _ _).trans hA2
      have hBa : a ≤ B := (min_le_right _ _).trans hB2
      have hBt : |t| ≤ B := hsh.trans hB1
      rcases le_total a |t| with h | h
      · nlinarith [sq_abs t, abs_nonneg t]
      · nlinarith [sq_abs t, abs_nonneg t]
    have hm : min (a ^ 2) 1 * (1 + t ^ 2) ≤ a ^ 2 + t ^ 2 := by
      nlinarith [min_le_left (a ^ 2) 1, min_le_right (a ^ 2) 1, sq_nonneg t,
        le_min (sq_nonneg a) zero_le_one]
    simp only [D, norm_mul]
    have : 0 ≤ A * B := by positivity
    calc K * (1 + t ^ 2) = min (a ^ 2) 1 * (1 + t ^ 2) / 2 * Real.sin (γ * c) := by ring
      _ ≤ A * B * Real.sin (γ * c) := by gcongr; linarith
      _ ≤ A * B * ‖sinh ((γ : ℂ) * (t + c * I))‖ := by gcongr
  refine ⟨K, hK, fun t => ⟨hD t, fun z => ?_⟩⟩
  have hre : ((-I * z) * (t + c * I)).re = z * c := by
    simp only [neg_mul, neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, add_re, mul_one, add_zero, mul_im, one_mul, zero_add, add_im,
      zero_sub, neg_neg]
  rw [norm_div, norm_exp, hre, div_eq_mul_inv, ← mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hD t)) (Real.exp_pos _).le



open Real ComplexConjugate in
def fockGoncharovDilog (ħ : ℝ) : C(ℝ, Circle) :=
  if hħ : 0 < ħ then
    have hS : ∀ y : ℝ, ‖faddeevDilog (π * ħ) (y * I)‖ = 1 := fun y => by
      set g : ℂ → ℂ := fun x => exp (y * I * x) / (x * sinh (π * x) * sinh ((π * ħ : ℝ) * x))
      have key : ∀ x : ℂ, conj (g x) = -g (-conj x) := fun x => by
        simp only [g, map_div₀, map_mul, ← exp_conj, ← sinh_conj, conj_ofReal, conj_I, mul_neg,
          neg_mul, sinh_neg, neg_neg, div_neg]
      have main : ∀ c : ℝ, ‖exp ((1 / 4) * ∫ t : ℝ, g (t + c * I))‖ = 1 := fun c => by
        have hx : ∀ t : ℝ, -conj ((t : ℂ) + c * I) = ((-t : ℝ) : ℂ) + c * I := fun t => by
          simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_neg]; ring
        have hrefl : ∫ t : ℝ, g ((-t : ℝ) + c * I) = ∫ t : ℝ, g (t + c * I) := by
          simpa only [ofReal_neg, neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one,
            one_smul] using Measure.integral_comp_mul_left (fun t : ℝ => g (t + c * I)) (-1)
        have hconj : conj (∫ t : ℝ, g (t + c * I)) = -∫ t : ℝ, g (t + c * I) := by
          rw [← integral_conj]; simp_rw [key, hx]; rw [integral_neg, hrefl]
        have hre : (∫ t : ℝ, g (t + c * I)).re = 0 := by
          have h := congrArg re hconj; rw [conj_re, neg_re] at h; linarith
        rw [norm_exp, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, hre,
          mul_zero, Real.exp_zero]
      exact main _
    have hcont : Continuous fun z : ℝ => faddeevDilog (π * ħ) (-I * z) := by
      set γ : ℝ := π * ħ
      have hγ : 0 < γ := mul_pos pi_pos hħ
      set c : ℝ := min 1 (π / γ) / 2
      have hc : 0 < c := by positivity
      have hc1 : c ≤ 1 / 2 := by simp only [c]; linarith [min_le_left 1 (π / γ)]
      have hc2 : γ * c ≤ π / 2 := by
        have : γ * (π / γ) = π := mul_div_cancel₀ _ hγ.ne'
        simp only [c]; nlinarith [min_le_right 1 (π / γ)]
      obtain ⟨K, hK, hb⟩ := faddeevDilog_integrand_bound hγ hc hc1 hc2
      set D : ℝ → ℂ := fun t => (t + c * I) * sinh (π * (t + c * I)) * sinh (γ * (t + c * I))
      have hD0 : ∀ t, D t ≠ 0 := fun t h => by
        have : K * (1 + t ^ 2) ≤ ‖D t‖ := (hb t).1
        rw [h, norm_zero] at this; nlinarith [sq_nonneg t]
      change Continuous fun z : ℝ => exp ((1 / 4) * ∫ t : ℝ, exp ((-I * z) * (t + c * I)) / D t)
      refine continuous_exp.comp (continuous_const.mul (continuous_iff_continuousAt.2 fun z₀ => ?_))
      refine continuousAt_of_dominated
        (bound := fun t => Real.exp ((|z₀| + 1) * c) * (K⁻¹ * (1 + t ^ 2)⁻¹)) ?_ ?_ ?_ ?_
      · exact .of_forall fun z =>
          (Continuous.div (by fun_prop) (by fun_prop) hD0).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
        refine .of_forall fun t => ?_
        have hz' : z ≤ |z₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hz
          have := (abs_lt.1 hz).2; linarith [le_abs_self z₀]
        exact ((hb t).2 z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith))
          (by positivity))
      · exact (integrable_inv_one_add_sq.const_mul _).const_mul _
      · exact .of_forall fun t => by fun_prop
    { toFun := fun z => ⟨(faddeevDilog (π * ħ) (-I * z))⁻¹, by
        change _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_inv, show -I * z = ((-z : ℝ) : ℂ) * I by push_cast; ring,
          hS, inv_one]⟩
      continuous_toFun := Continuous.subtype_mk (hcont.inv₀ fun z => exp_ne_zero _) _ }
  else 1

end Complex

namespace ClusterAlgebra

variable {I : Type} [Fintype I]

def logFeedFourierMultiplier (m : C(EuclideanSpace ℝ I, Circle)) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  let T := Lp.compMeasurableEquiv (MeasurableEquiv.toLp 2 (I → ℝ)) (PiLp.volume_preserving_toLp I)
  T.symm.trans ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).trans ((Lp.circleMul m).trans
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).symm.trans T)))

namespace Feed

variable [DecidableEq I]

def dilogOperator (i : Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (k : I) (w : I → ℤ) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  let g : C(I → ℝ, Circle) := Circle.exp.comp
    ⟨fun a => -(a k * ∑ j, (w j : ℝ) * a j) / (2 * Real.pi * (ħ / i.d k)), by fun_prop⟩
  (Lp.circleMul g).symm.trans ((logFeedFourierMultiplier ((Φ (ħ / i.d k)).comp
    ⟨fun ξ => -4 * Real.pi ^ 2 * (ħ / i.d k) * WithLp.ofLp ξ k, by fun_prop⟩)).trans
    (Lp.circleMul g))

def logMutatePrime (i : Feed I) (k : I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun a := Function.update a k (i.alphaMinus k a - a k)
  map_add' a b := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp only [alphaMinus, Int.cast_max, Int.cast_neg, Int.cast_zero, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, Function.update_self]
      ring
    · simp only [Pi.add_apply, ne_eq, hj, not_false_eq_true, Function.update_of_ne]
  map_smul' c a := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp only [alphaMinus, Function.update_self, Pi.smul_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum]
      exact congrArg (· - c * a j)
        (Finset.sum_congr rfl fun _ _ => by simp only [RingHom.id_apply]; ring)
    · simp only [Pi.smul_apply, smul_eq_mul, ne_eq, hj, not_false_eq_true, Function.update_of_ne,
        RingHom.id_apply]

def mutationIntertwinerPrime (i : Feed I) (ħ : ℝ) (k : I) : logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hα : ∀ (a : I → ℝ) (x : ℝ), i.alphaMinus k (Function.update a k x) = i.alphaMinus k a :=
    fun a x => Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = k
      · simp only [hj, hε, neg_zero, max_self, Int.cast_zero, Function.update_self, zero_mul]
      · simp only [Int.cast_max, Int.cast_neg, Int.cast_zero, ne_eq, hj, not_false_eq_true,
          Function.update_of_ne]
  have hinv : Function.Involutive (i.logMutatePrime k) := fun a => by
    change Function.update (Function.update a k (i.alphaMinus k a - a k)) k
      (i.alphaMinus k (Function.update a k (i.alphaMinus k a - a k)) -
        Function.update a k (i.alphaMinus k a - a k) k) = a
    rw [hα]
    simp only [Function.update_self, sub_sub_cancel, Function.update_idem, Function.update_eq_self]
  have hdet : LinearMap.det (i.logMutatePrime k) * LinearMap.det (i.logMutatePrime k) = 1 := by
    rw [← LinearMap.det_comp, show i.logMutatePrime k ∘ₗ i.logMutatePrime k = LinearMap.id from
      LinearMap.ext hinv, LinearMap.det_id]
  have hc := (i.logMutatePrime k).continuous_of_finiteDimensional
  have hm := hc.measurable
  let e : (I → ℝ) ≃ᵐ (I → ℝ) := ⟨Function.Involutive.toPerm _ hinv, hm, hm⟩
  let q : Feed I → (I → ℝ) → ℝ := fun j a => ∑ p, ∑ r, (j.d p : ℝ) * |(j.ε p r : ℝ)| * a p * a r
  let G : C(I → ℝ, Circle) := Circle.exp.comp
    ⟨fun a => (q (i.mutate k) (i.logMutatePrime k a) - q i a) / 4 / (2 * Real.pi * ħ), by
      simp only [q]; fun_prop⟩
  (Lp.compMeasurableEquiv e ⟨e.measurable, by
    change Measure.map (i.logMutatePrime k) volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi
        (by intro h; simp only [h, mul_zero, zero_ne_one] at hdet),
      show |(LinearMap.det (i.logMutatePrime k))⁻¹| = 1 by
        rcases mul_self_eq_one_iff.1 hdet with h | h
        · simp only [h, inv_one, abs_one]
        · simp only [h, inv_neg, inv_one, abs_neg, abs_one], ENNReal.ofReal_one, one_smul]⟩).trans
    (Lp.circleMul G)

def mutationIntertwiner (i : Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (k : I) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  (i.mutationIntertwinerPrime ħ k).trans
    ((i.dilogOperator ħ Φ k fun j => max (-i.ε k j) 0).symm.trans
      (i.dilogOperator ħ Φ k fun j => max (i.ε k j) 0))

def xMutationIntertwiner (i : Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (k : I) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  (i.mutationIntertwinerPrime ħ k).trans (i.dilogOperator ħ Φ k fun j => max (i.ε k j) 0)

def faddeevMutationIntertwiner (i : Feed I) (ħ : ℝ) (k : I) : logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  i.mutationIntertwiner ħ Complex.fockGoncharovDilog k

def faddeevXMutationIntertwiner (i : Feed I) (ħ : ℝ) (k : I) : logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  i.xMutationIntertwiner ħ Complex.fockGoncharovDilog k

def ClusterStep.intertwiner (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) :
    {i j : Feed I} → i.ClusterStep j → (logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I)
  | _, _, .mutate i k => i.mutationIntertwiner ħ Φ k
  | _, _, .relabel _ σ => Lp.compMeasurableEquiv (MeasurableEquiv.arrowCongr' σ (.refl ℝ))
      (volume_preserving_arrowCongr' _ _ (.id volume))

def ClusterTransformation.intertwiner (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → (logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I)
  | _, .nil => LinearIsometryEquiv.refl ℂ _
  | _, .cons c e => (ClusterStep.intertwiner (I := I) ħ Φ e).trans (intertwiner ħ Φ c)

def ClusterTransformation.faddeevIntertwiner (ħ : ℝ) {i j : Feed I}
    (c : i.ClusterTransformation j) : logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  ClusterTransformation.intertwiner ħ Complex.fockGoncharovDilog c

end Feed
end ClusterAlgebra
