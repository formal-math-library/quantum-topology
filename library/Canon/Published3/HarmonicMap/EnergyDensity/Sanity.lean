import Canon.FloerAnalysis.Energy
import Canon.Published3.HarmonicMap.EnergyDensity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for the energy density and the Hopf differential

* Change of the variable by a holomorphic function `w`: the energy density is multiplied by `|w'|²`
  and the Hopf differential by `w'²`.
* The harmonic maps `f + ḡ` of the plane to the plane, with `f` and `g` holomorphic, have the energy
  density `|f'|² + |g'|²` and the holomorphic Hopf differential `4 f' g'`.
* The Hopf differential is at most twice the energy density, and both are multiplied by the
  conformal factor at `u z` if the metric of the target is changed conformally.
* The energy of `FloerAnalysis.energy` is the integral of the energy density.
-/

namespace Published3.HarmonicMap.EnergyDensitySanity

open MeasureTheory
open scoped ComplexConjugate ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
  {u : ℂ → E} {w : ℂ → ℂ} {z w' : ℂ}

/-! ### Holomorphic changes of the variable -/

/-- The partial derivatives after a holomorphic change of the variable. -/
theorem fderiv_comp_apply (hw : HasDerivAt w w' z) (hu : DifferentiableAt ℝ u (w z)) (v : ℂ) :
    fderiv ℝ (u ∘ w) z v =
      (w' * v).re • fderiv ℝ u (w z) 1 + (w' * v).im • fderiv ℝ u (w z) Complex.I := by
  have h := hw.hasFDerivAt.restrictScalars ℝ
  rw [fderiv_comp z hu h.differentiableAt, h.fderiv, ContinuousLinearMap.comp_apply, ← map_smul,
    ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp [mul_comm]

/-- The energy density of `u ∘ w` is that of `u` times `|w'|²`, if `w` is holomorphic. -/
theorem energyDensity_comp (hs : ∀ x v v', G x v v' = G x v' v) (hw : HasDerivAt w w' z)
    (hu : DifferentiableAt ℝ u (w z)) :
    energyDensity G (u ∘ w) z = ‖w'‖ ^ 2 * energyDensity G u (w z) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [energyDensity, fderiv_comp_apply hw hu, Function.comp_apply, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    hs (u (w z)) (fderiv ℝ u (w z) Complex.I) (fderiv ℝ u (w z) 1)]
  ring

/-- The Hopf differential of `u ∘ w` is that of `u` times `w'²`, if `w` is holomorphic. -/
theorem hopfDifferential_comp (hs : ∀ x v v', G x v v' = G x v' v) (hw : HasDerivAt w w' z)
    (hu : DifferentiableAt ℝ u (w z)) :
    hopfDifferential G (u ∘ w) z = w' ^ 2 * hopfDifferential G u (w z) := by
  apply Complex.ext <;>
  · simp only [hopfDifferential, fderiv_comp_apply hw hu, Function.comp_apply, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, sq,
      hs (u (w z)) (fderiv ℝ u (w z) Complex.I) (fderiv ℝ u (w z) 1)]
    ring

/-! ### Harmonic maps of the plane to the plane -/

/-- The partial derivatives of `f + ḡ`. -/
theorem fderiv_add_conj {f g : ℂ → ℂ} {f' g' : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z)
    (v : ℂ) : fderiv ℝ (fun z => f z + conj (g z)) z v = f' * v + conj (g' * v) := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).fun_add
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ))
  rw [show (fun z => f z + conj (g z)) = fun z => f z + (Complex.conjCLE.toContinuousLinearMap ∘ g) z
    from rfl, h.fderiv]
  simp [mul_comm]

/-- The flat metric of the plane. -/
theorem flat_apply {G : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hG : (fun _ => innerSL ℝ) = G) (x v v' : ℂ) :
    G x v v' = v.re * v'.re + v.im * v'.im := by
  rw [← hG]
  exact (Complex.inner v v').trans (by simp [mul_comm])

/-- The map `f + ḡ` with holomorphic `f` and `g` has the energy density `|f'|² + |g'|²`. -/
theorem energyDensity_add_conj {f g : ℂ → ℂ} {f' g' : ℂ} (hf : HasDerivAt f f' z)
    (hg : HasDerivAt g g' z) :
    energyDensity (fun _ => innerSL ℝ) (fun z => f z + conj (g z)) z = ‖f'‖ ^ 2 + ‖g'‖ ^ 2 := by
  generalize hG : (fun _ => innerSL ℝ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) = G
  simp only [energyDensity, fderiv_add_conj hf hg, flat_apply hG, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp
  ring

/-- The map `f + ḡ` with holomorphic `f` and `g` has the Hopf differential `4 f' g'`. -/
theorem hopfDifferential_add_conj {f g : ℂ → ℂ} {f' g' : ℂ} (hf : HasDerivAt f f' z)
    (hg : HasDerivAt g g' z) :
    hopfDifferential (fun _ => innerSL ℝ) (fun z => f z + conj (g z)) z = 4 * f' * g' := by
  generalize hG : (fun _ => innerSL ℝ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) = G
  apply Complex.ext <;>
  · simp only [hopfDifferential, fderiv_add_conj hf hg, flat_apply hG]
    simp
    ring

/-! ### General properties -/

/-- A conformal change of the metric of the target multiplies the energy density at `z` by the value
of the conformal factor at `u z`. -/
theorem energyDensity_smul (ρ : E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : ℂ → E) (z : ℂ) :
    energyDensity (fun x => ρ x • G x) u z = ρ (u z) * energyDensity G u z := by
  simp only [energyDensity, smul_apply, smul_eq_mul]
  ring

/-- A conformal change of the metric of the target multiplies the Hopf differential at `z` by the
value of the conformal factor at `u z`. -/
theorem hopfDifferential_smul (ρ : E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : ℂ → E) (z : ℂ) :
    hopfDifferential (fun x => ρ x • G x) u z = ρ (u z) • hopfDifferential G u z := by
  apply Complex.ext <;> simp [hopfDifferential] <;> ring

/-- The Hopf differential is at most twice the energy density. -/
theorem norm_hopfDifferential_le (hs : ∀ x v v', G x v v' = G x v' v) (hp : ∀ x v, 0 ≤ G x v v)
    (u : ℂ → E) (z : ℂ) : ‖hopfDifferential G u z‖ ≤ 2 * energyDensity G u z := by
  set a := fderiv ℝ u z 1
  set b := fderiv ℝ u z Complex.I
  have h : G (u z) a b ^ 2 ≤ G (u z) a a * G (u z) b b := by
    have h := discrim_le_zero (a := G (u z) b b) (b := 2 * G (u z) a b) (c := G (u z) a a) fun t => by
      have h := hp (u z) (a + t • b)
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, hs (u z) b a] at h
      nlinarith
    rw [discrim] at h
    nlinarith
  have h0 : 0 ≤ 2 * energyDensity G u z :=
    mul_nonneg zero_le_two (div_nonneg (add_nonneg (hp _ _) (hp _ _)) zero_le_two)
  refine (sq_le_sq₀ (norm_nonneg _) h0).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [hopfDifferential, energyDensity]
  change (G (u z) a a - G (u z) b b) * (G (u z) a a - G (u z) b b) +
    -2 * G (u z) a b * (-2 * G (u z) a b) ≤ (2 * ((G (u z) a a + G (u z) b b) / 2)) ^ 2
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- The energy of a map is the integral of its energy density. -/
theorem energy_eq_lintegral
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : E => TangentSpace 𝓘(ℝ, E) x)
    (Ω : Set ℂ) (u : ℂ → E) :
    FloerAnalysis.energy g Ω u = ∫⁻ z in Ω, ENNReal.ofReal (energyDensity g.inner u z) := by
  rw [FloerAnalysis.energy, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun z => ?_
  rw [mfderiv_eq_fderiv, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (div_eq_inv_mul _ _).symm

end Published3.HarmonicMap.EnergyDensitySanity
