import Canon.Skein.Cluster.Ensemble.Surface
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

open MeasureTheory

namespace QT.Witnesses.Skein.Cluster.Ensemble.Surface

/-- `L²(ℝ^I)` for the coordinate volume. -/
abbrev logFeedL2 (I : Type) [Fintype I] : Type := Lp ℂ 2 (volume : Measure (I → ℝ))

section L2

open MeasureTheory.Lp

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The unitary `g ↦ g ∘ e : L²(ν) → L²(μ)` of a measure-preserving measurable equivalence `e`.
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1. -/
def compMeasurableEquiv (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  { compMeasurePreservingₗᵢ ℂ e he with
    invFun := compMeasurePreserving e.symm he.symm
    left_inv := fun g => by
      change compMeasurePreserving e.symm he.symm (compMeasurePreserving e he g) = g
      rw [← compMeasurePreserving_comp_apply]
      simp only [MeasurableEquiv.self_comp_symm, compMeasurePreserving_id, AddMonoidHom.id_apply]
    right_inv := fun g => by
      change compMeasurePreserving e he (compMeasurePreserving e.symm he.symm g) = g
      rw [← compMeasurePreserving_comp_apply]
      simp only [MeasurableEquiv.symm_comp_self, compMeasurePreserving_id, AddMonoidHom.id_apply] }

variable [TopologicalSpace α] [OpensMeasurableSpace α]

/-- The unitary `f ↦ h f` of `L²(μ)` for a continuous unimodular `h` (inverse: multiply by `h⁻¹`).
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1. -/
def circleMul (h : C(α, Circle)) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  have hL : ∀ h : C(α, Circle), MemLp (fun x => (h x : ℂ)) ⊤ μ := fun h =>
    memLp_top_of_bound (continuous_subtype_val.comp h.continuous).aestronglyMeasurable 1
      (.of_forall fun x => (Circle.norm_coe (h x)).le)
  let M : C(α, Circle) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun h =>
    (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 ((hL h).toLp _)
  have hM : ∀ h f, (M h f : α → ℂ) =ᵐ[μ] fun x => (h x : ℂ) * f x := fun h f => by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
      ((hL h).toLp _) f, (hL h).coeFn_toLp] with x h1 h2
    simp only [M, ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']
  { (M h).toLinearMap with
    invFun := M h⁻¹
    left_inv := fun f => by
      refine Lp.ext (?_ : (M h⁻¹ (M h f) : α → ℂ) =ᵐ[μ] f)
      filter_upwards [hM h⁻¹ (M h f), hM h f] with x h1 h2
      rw [h1, h2, ← mul_assoc, ContinuousMap.inv_apply, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    right_inv := fun f => by
      refine Lp.ext (?_ : (M h (M h⁻¹ f) : α → ℂ) =ᵐ[μ] f)
      filter_upwards [hM h (M h⁻¹ f), hM h⁻¹ f] with x h1 h2
      rw [h1, h2, ← mul_assoc, ContinuousMap.inv_apply, Circle.coe_inv,
        mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
    norm_map' := fun f => by
      change ‖M h f‖ = ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hM h f),
        eLpNorm_congr_norm_ae (g := fun x => f x)
          (.of_forall fun x => by simp only [Complex.norm_mul, Circle.norm_coe, one_mul])] }

end L2

section Dilog

open Complex

open Real in
/-- Faddeev's non-compact quantum dilogarithm in Kashaev's normalisation:
for `γ > 0` and `|Re p| < π + γ`, `S_γ(p)` is the exponential of one quarter of the integral
over a contour `C` of `e^{px} / (x sinh(πx) sinh(γx))`. The contour `C` runs along the real
axis with the singularity at `x = 0` below it. Here `C` is the horizontal line `Im x = c`, with
`c = min 1 (π / γ) / 2`. The integrand has no pole in `0 < Im x < min 1 (π / γ)`, and for
`|Re p| < π + γ` it decays exponentially in that strip. So every such line gives the same value.
Junk values: for `γ > 0` and `p` off the strip the integrand is not integrable, so the
integral is `0` and `S_γ(p) = 1`; at `γ = 0` the integrand is `e^{px} / 0 = 0`, so
`S_0(p) = 1`. For `γ < 0` the line is `Im x = π / (2γ)`, below `0`. It misses the poles unless
`π / (2γ) ∈ ℤ`, and the integral is generally not `0` (`γ = -2`, `p = 0` gives
`S ≈ 0.9585 + 0.2849 i`). This value means nothing in the sources. The extension of `S_γ` to
all of `ℂ` by its functional equation is not defined here. Fock–Goncharov's `Φ^ħ` is the same
function in other variables.

See more: kashaev-hyperbolic-volume-conjecture, Eqs. (3.1)-(3.3).
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
See more: fock-goncharov-quantum-dilogarithm, §4.2, recalled formula preceding Proposition 4.2.
See more: kashaev-quantization-teichmuller, §2.1.1, unnumbered (Faddeev 1995 formula). -/
def faddeevDilog (γ : ℝ) (p : ℂ) : ℂ :=
  let c : ℝ := min 1 (π / γ) / 2
  exp ((1 / 4) * ∫ t : ℝ, exp (p * (t + c * I)) /
    ((t + c * I) * sinh (π * (t + c * I)) * sinh (γ * (t + c * I))))

open Real in
/-- The integrand of `faddeevDilog γ (-iz)` on a line `x = t + ci` with `0 < c ≤ 1/2`,
`γc ≤ π/2` (`γ > 0`) is dominated by `e^{zc} K⁻¹ (1 + t²)⁻¹` for some `K > 0` independent of `z`:
the denominator satisfies `K (1 + t²) ≤ |x sinh(πx) sinh(γx)|`, from
`|sinh(u + iv)|² = sinh² u + sin² v`. This gives the continuity of `fockGoncharovDilog ħ` and
its limit `1` at `-∞`.
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered. -/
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
        simp only [Complex.sinh_add, ← ofReal_sinh, cosh_mul_I, ← ofReal_cos, ← ofReal_cosh,
          sinh_mul_I, ← ofReal_sin, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, mul_zero,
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
/-- Fock–Goncharov's quantum dilogarithm `Φ^ħ` on the real line, a continuous unimodular function:
`Φ^ħ(z) = S_{πħ}(-iz)⁻¹` for `ħ > 0`, with `S_γ = faddeevDilog γ` (Kashaev's normalisation). The
change of variable from `S_γ`: `γ = πħ`, `p = -iz`, and inversion, since FG's
`Φ^ħ(z) = exp(-¼ ∫_Ω e^{-ipz} / (sh(πp) sh(πħp)) dp/p)` is Kashaev's `S_γ(p)` integral with the
sign of the exponent reversed (both contours pass above the pole at `0`). For real `z`, `-iz` lies
on the imaginary axis, where `|S_γ| = 1`; continuity is dominated convergence, the integrand being
bounded by `e^{zc} K⁻¹ (1 + t²)⁻¹` (`faddeevDilog_integrand_bound`). Junk value `1` for `ħ ≤ 0`
(FG take `ħ > 0`).
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered.
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1. -/
def fockGoncharovDilog (ħ : ℝ) : C(ℝ, Circle) :=
  if hħ : 0 < ħ then
    have hS : ∀ y : ℝ, ‖faddeevDilog (π * ħ) (y * I)‖ = 1 := fun y => by
      set g : ℂ → ℂ := fun x => exp (y * I * x) / (x * sinh (π * x) * sinh ((π * ħ : ℝ) * x))
      have key : ∀ x : ℂ, conj (g x) = -g (-conj x) := fun x => by
        simp only [g, map_div₀, map_mul, ← exp_conj, ← sinh_conj, conj_ofReal, conj_I, mul_neg,
          neg_mul, Complex.sinh_neg, neg_neg, div_neg]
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

end Dilog

section Intertwiner

open ClusterAlgebra

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Fourier multiplier `𝓕⁻¹ m 𝓕` on `L²(ℝ^I)` of a continuous unimodular symbol `m`.
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1. -/
def logFeedFourierMultiplier (m : C(EuclideanSpace ℝ I, Circle)) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  let T := compMeasurableEquiv (MeasurableEquiv.toLp 2 (I → ℝ)) (PiLp.volume_preserving_toLp I)
  T.symm.trans ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).trans ((circleMul m).trans
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).symm.trans T)))

/-- `Φ^{ħ_k}(2πiħ_k ∂_k - Σ_j w_j a_j)` on `L²(A_i^+)`, `w_k = 0`, `ħ_k = ħ/d_k`: `g Φ^{ħ_k}(P) g⁻¹`
for the gauge `g(a) = exp(-i a_k (Σ_j w_j a_j) / 2πħ_k)` and the Fourier multiplier
`Φ^{ħ_k}(P) = Φ^{ħ_k}(-4π²ħ_k ξ_k)`; `w = [ε_k·]₊` gives `Φ(x̂_k)`, `w = [-ε_k·]₊` gives `Φ(x̃_k)`.
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1. -/
def dilogOperator (i : ClusterAlgebra.Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (k : I) (w : I → ℤ) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  let g : C(I → ℝ, Circle) := Circle.exp.comp
    ⟨fun a => -(a k * ∑ j, (w j : ℝ) * a j) / (2 * Real.pi * (ħ / i.d k)), by fun_prop⟩
  (circleMul g).symm.trans ((logFeedFourierMultiplier ((Φ (ħ / i.d k)).comp
    ⟨fun ξ => -4 * Real.pi ^ 2 * (ħ / i.d k) * WithLp.ofLp ξ k, by fun_prop⟩)).trans
    (circleMul g))

/-- `α-_p = Σ_j [-ε_pj]+ a_j`.
See more: fock-goncharov-quantum-dilogarithm, §5.1, unnumbered, 'The set-up', eqs. (67)-(68). -/
def alphaMinus (i : ClusterAlgebra.Feed I) (p : I) (a : I → ℝ) : ℝ :=
  ∑ j, ((max (-i.ε p j) 0 : ℤ) : ℝ) * a j

/-- The logarithmic monomial part `µ'_{log,k} : A_i^+ → A_{i'}^+` of the A-mutation:
`a_k ↦ α-_k(a) - a_k`, `a_b ↦ a_b` (`b ≠ k`), i.e. `A'_k = A_k⁻¹ ∏_b A_b^{[-ε_kb]₊}`.
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1. -/
def logMutatePrime (i : ClusterAlgebra.Feed I) (k : I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun a := Function.update a k (alphaMinus i k a - a k)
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

/-- `K' : L²(A_{i'}^+) → L²(A_i^+)`, `f ↦ f ∘ µ'_{log,k}`: the monomial part of `K_{i',i}`
(`µ'_{log,k}` is a linear involution, as `ε_kk = 0`, hence preserves `da`).
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1.
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered (equations 13-14). -/
def mutationIntertwinerPrime (i : ClusterAlgebra.Feed I) (k : I) : logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hα : ∀ (a : I → ℝ) (x : ℝ), alphaMinus i k (Function.update a k x) = alphaMinus i k a :=
    fun a x => Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = k
      · simp only [hj, hε, neg_zero, max_self, Int.cast_zero, Function.update_self, zero_mul]
      · simp only [Int.cast_max, Int.cast_neg, Int.cast_zero, ne_eq, hj, not_false_eq_true,
          Function.update_of_ne]
  have hinv : Function.Involutive (logMutatePrime i k) := fun a => by
    change Function.update (Function.update a k (alphaMinus i k a - a k)) k
      (alphaMinus i k (Function.update a k (alphaMinus i k a - a k)) -
        Function.update a k (alphaMinus i k a - a k) k) = a
    rw [hα]
    simp only [Function.update_self, sub_sub_cancel, Function.update_idem, Function.update_eq_self]
  have hdet : LinearMap.det (logMutatePrime i k) * LinearMap.det (logMutatePrime i k) = 1 := by
    rw [← LinearMap.det_comp, show logMutatePrime i k ∘ₗ logMutatePrime i k = LinearMap.id from
      LinearMap.ext hinv, LinearMap.det_id]
  have hm := (logMutatePrime i k).continuous_of_finiteDimensional.measurable
  let e : (I → ℝ) ≃ᵐ (I → ℝ) := ⟨Function.Involutive.toPerm _ hinv, hm, hm⟩
  compMeasurableEquiv e ⟨e.measurable, by
    change Measure.map (logMutatePrime i k) volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi
        (by intro h; simp only [h, mul_zero, zero_ne_one] at hdet),
      show |(LinearMap.det (logMutatePrime i k))⁻¹| = 1 by
        rcases mul_self_eq_one_iff.1 hdet with h | h
        · simp only [h, inv_one, abs_one]
        · simp only [h, inv_neg, inv_one, abs_neg, abs_one], ENNReal.ofReal_one, one_smul]⟩

/-- The intertwiner `K_{i',i} = K♯ ∘ K' : L²(A_{i'}^+) → L²(A_i^+)` of `µ_k : i → i' = µ_k(i)`,
`K♯ = Φ^{ħ_k}(x̂_k) Φ^{ħ_k}(x̃_k)⁻¹` (`x̂_k, x̃_k = 2πiħ_k ∂_k - α±_k`), at `Φ ħ' = Φ^{ħ'}` also the
`K_{i'→i}` of the canonical representation of the quantum double (FG (13)-(14)).
See more: fock-goncharov-quantum-dilogarithm, Definition 5.1.
See more: fock-goncharov-quantum-dilogarithm, §1.3, unnumbered (equations 13-14). -/
def mutationIntertwiner (i : ClusterAlgebra.Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (k : I) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  (mutationIntertwinerPrime i k).trans
    ((dilogOperator i ħ Φ k fun j => max (-i.ε k j) 0).symm.trans
      (dilogOperator i ħ Φ k fun j => max (i.ε k j) 0))

end Intertwiner

section Connection

open CombinatorialTriangulation

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- The points of FG's PGL₂ feed `i_T` (`m = 2`): one per interior edge of `T`. -/
abbrev fgPoints (s : Labelled E F) : Type := s.toTriangulation.FockGoncharovIndex 2

/-- FG's Hilbert space `V_T = L²(ℝ^{I_T})` of the labelled triangulation `T`. -/
abbrev fgSpace (s : Labelled E F) : Type := logFeedL2 (fgPoints s)

/-- The unitary `L²(ℝ^I) → L²(ℝ^J)` of a bijection of the coordinates `I ≃ J`. -/
def transportL2 {I J : Type} [Fintype I] [Fintype J] (σ : I ≃ J) :
    logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 J :=
  compMeasurableEquiv (MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ))
    (volume_preserving_arrowCongr' _ _ (.id volume))

omit [DecidableEq F] in
/-- The edge of a flip is interior: it is carried by the sides of two distinct faces. -/
theorem flip_edge_isInteriorEdge (s : Labelled E F) (x : FlipDatum F) (hfg : x.1 ≠ x.2.1)
    (he : s.1 x.1 x.2.2.1 = s.1 x.2.1 x.2.2.2) :
    s.toTriangulation.IsInteriorEdge (s.1 x.1 x.2.2.1) := by
  have h := s.2 (s.1 x.1 x.2.2.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have h2 : 1 < Nat.card {p : F × Fin 3 // s.1 p.1 p.2 = s.1 x.1 x.2.2.1} :=
    Finite.one_lt_card_iff_nontrivial.2 ⟨⟨⟨(x.1, x.2.2.1), rfl⟩, ⟨(x.2.1, x.2.2.2), he.symm⟩,
      fun h => hfg (congrArg (fun p => p.1.1) h)⟩⟩
  change Nat.card {p : F × Fin 3 // s.1 p.1 p.2 = s.1 x.1 x.2.2.1} = 2
  omega

/-- The sides of the faces under a relabelling: `(f, k) ↦ (σ_F f, k + r f)`. -/
def relabelSideEquiv (a : Relabelling E F) : F × Fin 3 ≃ F × Fin 3 :=
  Equiv.prodShear a.2.1 fun f => Equiv.addRight (a.2.2 f)

omit [DecidableEq F] in
/-- A relabelling carries the interior edges of `s` to those of `s'`. -/
theorem relabel_isInteriorEdge_iff (s s' : Labelled E F) (a : Relabelling E F)
    (h : ∀ f k, s'.1 (a.2.1 f) (k + a.2.2 f) = a.1 (s.1 f k)) (e : E) :
    s.toTriangulation.IsInteriorEdge e ↔ s'.toTriangulation.IsInteriorEdge (a.1 e) := by
  change Nat.card {p : F × Fin 3 // s.1 p.1 p.2 = e} = 2 ↔
    Nat.card {p : F × Fin 3 // s'.1 p.1 p.2 = a.1 e} = 2
  rw [Nat.card_congr ((relabelSideEquiv a).subtypeEquiv (p := fun p => s.1 p.1 p.2 = e)
    (q := fun p => s'.1 p.1 p.2 = a.1 e) fun p => by
      change _ ↔ s'.1 (a.2.1 p.1) (p.2 + a.2.2 p.1) = a.1 e
      rw [h, a.1.apply_eq_iff_eq])]

/-- The points of `i_T` and `i_{T'}` under a relabelling: interior edges by `σ_E`, faces by
`σ_F` (for `m = 2` the faces carry no points). -/
def relabelIndexEquiv (s s' : Labelled E F) (a : Relabelling E F)
    (h : ∀ f k, s'.1 (a.2.1 f) (k + a.2.2 f) = a.1 (s.1 f k)) : fgPoints s ≃ fgPoints s' :=
  Equiv.sumCongr
    (Equiv.prodCongr (a.1.subtypeEquiv (relabel_isInteriorEdge_iff s s' a h)) (Equiv.refl _))
    (Equiv.prodCongr a.2.1 (Equiv.refl _))

/-- Fock–Goncharov's flip connection at Planck constant `ħ` (PGL₂): on the flip at the edge `e`,
`K_{i',i}⁻¹` for the mutation of `i_T` at the point of `e`, at Faddeev's `Φ^ħ`, then the
identification `flipIndexEquiv` of the points of `T` and `T'`; on a relabelling, the permutation
of the coordinates.
See more: fock-goncharov-quantum-dilogarithm, §6.2, prose (p. 49); Definition 5.1. -/
def fockGoncharovConnection (ħ : ℝ) : FlipConnection (E := E) (F := F) fgSpace where
  step := fun {s _} st => match st with
    | .flip _ x hfg he =>
      (mutationIntertwiner (s.toTriangulation.fockGoncharovFeed 2) ħ fockGoncharovDilog
        (.inl (⟨_, flip_edge_isInteriorEdge s x hfg he⟩, ⟨0, by norm_num⟩))).symm.trans
        (transportL2 (s.toTriangulation.flipIndexEquiv 2 x.1 x.2.1 x.2.2.1 x.2.2.2))
    | .relabel _ _ a h => transportL2 (relabelIndexEquiv _ _ a h)

/-- Fock–Goncharov's flip connection on the labelled triangulations with three edges and two
faces (the ideal triangulations of the once-punctured torus), at `ħ = 1`: `V_T = L²(ℝ³)` at a
triangulation of the torus (`card_fgPoints_torusLabelled`), flips acting by Faddeev's quantum
dilogarithm intertwiners.
See more: fock-goncharov-quantum-dilogarithm, §6.2, prose (p. 49). -/
def fgConnTorus : FlipConnection (E := Fin 3) (F := Fin 2) fgSpace :=
  fockGoncharovConnection 1

/-- The once-punctured torus as a labelled triangulation: two faces, side `k` carrying edge `k`. -/
def torusLabelled : Labelled (Fin 3) (Fin 2) :=
  ⟨fun _ k => k, fun e => by rw [Nat.card_eq_fintype_card]; revert e; decide⟩

/-- At the once-punctured torus all three edges are interior, so `V_T = L²(ℝ³)`. -/
theorem card_fgPoints_torusLabelled : Fintype.card (fgPoints torusLabelled) = 3 := by
  decide

end Connection

end QT.Witnesses.Skein.Cluster.Ensemble.Surface
