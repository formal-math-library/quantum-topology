import Canon.Algebra.Vertex.FreeBoson.HigherGenus
import Canon.Algebra.Vertex.FreeBoson.HigherGenus.Sanity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.NumberTheory.Modular

open Complex MeasureTheory ConformalFieldTheory
open scoped Real UpperHalfPlane

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.FreeBoson.HigherGenus

/-- The quadratic action `S(φ) = 2φ₁² + 2φ₁φ₂ + 2φ₂² = φᵀ [[2,1],[1,2]] φ` on the two-mode
configurations `φ = (φ₁, φ₂) ∈ ℝ²`; positive definite, determinant `3`.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
def gaussianAction (φ : ℝ × ℝ) : ℝ := 2 * φ.1 ^ 2 + 2 * φ.1 * φ.2 + 2 * φ.2 ^ 2

/-- The two-mode field `φ(z) = φ₁ Re z + φ₂ Im z` on the plane.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
def twoModeField (φ : ℝ × ℝ) (z : ℂ) : ℝ := φ.1 * z.re + φ.2 * z.im

/-- The Boltzmann weight `e^{-S(φ)}` is continuous.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem continuous_exp_neg_gaussianAction :
    Continuous fun φ : ℝ × ℝ => Real.exp (-gaussianAction φ) := by
  unfold gaussianAction
  fun_prop

/-- `e^{-S}` is integrable: `S(φ) ≥ φ₁² + φ₂²` since `S(φ) - φ₁² - φ₂² = (φ₁ + φ₂)²`, and
`e^{-φ₁²} e^{-φ₂²}` is integrable on `ℝ × ℝ`.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem integrable_exp_neg_gaussianAction :
    Integrable fun φ : ℝ × ℝ => Real.exp (-gaussianAction φ) := by
  have h : Integrable
      (fun z : ℝ × ℝ => Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_exp_neg_mul_sq one_pos).mul_prod (integrable_exp_neg_mul_sq one_pos)
  rw [← Measure.volume_eq_prod] at h
  refine h.mono' continuous_exp_neg_gaussianAction.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun φ => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold gaussianAction
  nlinarith [sq_nonneg (φ.1 + φ.2)]

/-- The two-mode gaussian path integral: configurations `ℝ²`, measure `e^{-S[φ]} dφ`
(unnormalised; total mass the partition function `π/√3`), vertex operators
`V_{(q, q̄)}(z)[φ] = exp(i(q + q̄) φ(z))` with `φ(z) = φ₁ Re z + φ₂ Im z` on the plane `ℂ`.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
def gaussianTheory : PathIntegral (ℝ × ℝ) ℂ where
  Config := ℝ × ℝ
  measure := volume.withDensity fun φ => ENNReal.ofReal (Real.exp (-gaussianAction φ))
  vertex := fun q z φ => cexp (I * (((q.1 + q.2 : ℝ) : ℂ) * (twoModeField φ z : ℂ)))

/-- The partition function `Z = ∫ e^{-S} dφ` of the two-mode theory is finite.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem gaussianTheory_isFiniteMeasure : IsFiniteMeasure gaussianTheory.measure := by
  show IsFiniteMeasure
    (volume.withDensity fun φ : ℝ × ℝ => ENNReal.ofReal (Real.exp (-gaussianAction φ)))
  exact isFiniteMeasure_withDensity_ofReal integrable_exp_neg_gaussianAction.hasFiniteIntegral

/-- The path-integral measure of the two-mode theory is not the zero measure: `e^{-S} > 0`
everywhere and the Lebesgue measure of `ℝ²` is positive.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem gaussianTheory_measure_univ_ne_zero : gaussianTheory.measure Set.univ ≠ 0 := by
  show (volume.withDensity fun φ : ℝ × ℝ => ENNReal.ofReal (Real.exp (-gaussianAction φ)))
    Set.univ ≠ 0
  rw [Ne, withDensity_apply_eq_zero continuous_exp_neg_gaussianAction.measurable.ennreal_ofReal,
    Set.inter_univ]
  have hset : {φ : ℝ × ℝ | ENNReal.ofReal (Real.exp (-gaussianAction φ)) ≠ 0} = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun φ => ?_
    show ENNReal.ofReal (Real.exp (-gaussianAction φ)) ≠ 0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  rw [hset]
  exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'

/-- The vertex operator of the two-mode theory depends on the insertion point: at `q = (1, 0)`
and `φ = (π, 0)`, `V_q(0)[φ] = 1` while `V_q(1)[φ] = e^{iπ} = -1`.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem gaussianTheory_vertex_depends_on_point :
    gaussianTheory.vertex (1, 0) 1 ((π, 0) : ℝ × ℝ) ≠
      gaussianTheory.vertex (1, 0) 0 ((π, 0) : ℝ × ℝ) := by
  show cexp (I * (((1 + 0 : ℝ) : ℂ) * ((π * (1 : ℂ).re + 0 * (1 : ℂ).im : ℝ) : ℂ))) ≠
    cexp (I * (((1 + 0 : ℝ) : ℂ) * ((π * (0 : ℂ).re + 0 * (0 : ℂ).im : ℝ) : ℂ)))
  simp only [Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, mul_one,
    mul_zero, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, Complex.exp_zero]
  rw [mul_comm, Complex.exp_pi_mul_I]
  norm_num

/-- The ghost measure on the genus-`g` slice `Fin g → ℍ`: the product over the `g` handles of the
hyperbolic area measure `dx dy / y²` restricted to the modular fundamental domain `𝒟`; at
genus one the one-loop string measure `d²τ/τ₂²` on `M₁ = ℍ/SL(2, ℤ)`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
def diagonalGhostMeasure (g : ℕ) : Measure (Fin g → ℍ) :=
  Measure.pi fun _ => (volume : Measure ℍ).restrict ModularGroup.fd

/-- Two-particle string-amplitude data (`n = 2`, `ι = ℝ × ℝ`): `M_{g,2}` modelled by the
diagonal period matrices `τ = diag(τ₁, …, τ_g) ∈ Fin g → ℍ` with the ghost measure
`diagonalGhostMeasure g`, the surface the plane `ℂ` with punctures `0` and `1/2`, the matter
theory the two-mode gaussian path integral `gaussianTheory`, and the two particles of opposite
momenta `(1, 0)` and `(-1, 0)`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
def twoParticleData : PolyakovData.{0, 0} (ℝ × ℝ) 2 where
  moduli := fun g => Fin g → ℍ
  measurableSpace := fun _ => inferInstance
  ghostMeasure := diagonalGhostMeasure
  surface := fun _ _ => ℂ
  puncture := fun _ _ i => ((i : ℕ) : ℂ) / 2
  theory := fun _ _ => gaussianTheory
  particle := fun i => ((1 : ℝ) - 2 * ((i : ℕ) : ℝ), 0)

/-- The two punctures are distinct points of the surface.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem twoParticleData_puncture_ne (g : ℕ) (m : Fin g → ℍ) :
    twoParticleData.puncture g m 0 ≠ twoParticleData.puncture g m 1 := by
  show (((0 : Fin 2) : ℕ) : ℂ) / 2 ≠ (((1 : Fin 2) : ℕ) : ℂ) / 2
  norm_num

/-- Charge conservation: the two particles carry opposite momenta.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem twoParticleData_particle_add :
    twoParticleData.particle 0 + twoParticleData.particle 1 = 0 := by
  show ((1 : ℝ) - 2 * (((0 : Fin 2) : ℕ) : ℝ), (0 : ℝ)) +
    ((1 : ℝ) - 2 * (((1 : Fin 2) : ℕ) : ℝ), (0 : ℝ)) = 0
  norm_num [Prod.ext_iff]

/-- The matter theory at every point of moduli space is the two-mode gaussian path integral,
whose measure is finite.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem twoParticleData_theory_isFiniteMeasure (g : ℕ) (m : Fin g → ℍ) :
    IsFiniteMeasure (twoParticleData.theory g m).measure :=
  gaussianTheory_isFiniteMeasure

end QT.Witnesses.Algebra.Vertex.FreeBoson.HigherGenus
