/-
Kashaev's flip operator of quantum Teichmüller theory.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.StateIntegral.UnitaryLine
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Kashaev's flip operator

On `L²(ℝ^I)` the operator `T i j = exp (2 π i p_i q_j) Φ_b (q_i + p_j - q_j)⁻¹` is attached to the
flip of the edge shared by the triangles `i` and `j` of a decorated ideal triangulation.

## Main definitions

* `Kashaev.flipArgument i j`: the operator `q_i + p_j - q_j` on Schwartz functions.
* `Kashaev.flipGroup i j`: the unitary group of its closure.
* `Kashaev.shear i j`: the operator `exp (2 π i p_i q_j)`.
* `Kashaev.flip b i j`: the operator `T i j`.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Kashaev

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The linear map `x ↦ x + x_j e_i`. -/
def shearMap (i j : I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  Matrix.toLin' (Matrix.transvection i j (1 : ℝ))

/-- Shears preserve Lebesgue measure. -/
theorem measurePreserving_shearMap {i j : I} (hij : i ≠ j) :
    MeasurePreserving (shearMap i j) (volume : Measure (I → ℝ)) volume := by
  refine ⟨(shearMap i j).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [shearMap, Real.map_matrix_volume_pi_eq_smul_volume_pi
    (by rw [Matrix.det_transvection_of_ne i j hij]; exact one_ne_zero),
    Matrix.det_transvection_of_ne i j hij]
  simp

/-- The operator `exp (2 π i p_i q_j)` of the joint calculus of the commuting operators `p_i` and
`q_j`, `i ≠ j`: at each value `x_j` of `q_j` it is `exp (2 π i x_j p_i)`, so it takes `f` to
`x ↦ f (x + x_j e_i)`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: kashaev-quantization-teichmuller p.9
Convention: p_i = (2πi)⁻¹ ∂/∂x_i, so exp(2πi a p_i) translates x_i by a. -/
def shear {i j : I} (hij : i ≠ j) : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  (Lp.compMeasurePreservingₗᵢ ℂ (shearMap i j)
    (measurePreserving_shearMap hij)).toContinuousLinearMap

/-- The group `exp (i t A)` of the closure `A` of `q_i + p_j - q_j`, `i ≠ j`, on `L²(ℝ^I)`: the
operator `f ↦ exp (i t (x_i - x_j) - i t²/4π) f (x + t e_j/2π)`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: kashaev-quantization-teichmuller p.9
Convention: for `i = j`, outside the source's pairs, there is no quadratic phase and the group is that of `p_j`; p_j = (2πi)⁻¹ ∂/∂x_j. -/
def flipGroup (i j : I) (t : ℝ) : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  Schrodinger.phase ⟨fun x => t * (x i - x j) + t ^ 2 * (if i = j then 0 else -(1 / (4 * Real.pi))),
    by fun_prop⟩ *
    Schrodinger.translation (Pi.single j (t / (2 * Real.pi)))

/-- For `i ≠ j` the flip group is a unitary group. -/
theorem unitaryGroup_flipGroup {i j : I} (hij : i ≠ j) : UnitaryGroup (flipGroup i j) := by
  have h := Schrodinger.unitaryGroup_phase_translation
    (ContinuousLinearMap.proj i - ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ)
    (Pi.single j (1 / (2 * Real.pi))) (-(1 / (4 * Real.pi)))
    (by
      rw [sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_of_ne hij, Pi.single_eq_same]
      ring)
  refine (funext fun t => ?_ : _ = flipGroup i j) ▸ h
  simp only [flipGroup, if_neg hij, ← Pi.single_smul, smul_eq_mul, mul_one_div]
  rfl

/-- The symbol of `q_i + p_j - q_j` on Schwartz functions. -/
def flipArgumentSchwartz (i j : I) : 𝓢(I → ℝ, ℂ) →ₗ[ℂ] 𝓢(I → ℝ, ℂ) where
  toFun f := SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => ((x i - x j : ℝ) : ℂ)) f +
    (2 * Real.pi * Complex.I)⁻¹ • LineDeriv.lineDerivOp (Pi.single j (1 : ℝ) : I → ℝ) f
  map_add' f g := by
    simp only [map_add, LineDerivAdd.lineDerivOp_add, smul_add]
    abel
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, LineDerivSMul.lineDerivOp_smul, smul_add, smul_comm c]

/-- The operator `q_i + p_j - q_j` with domain the Schwartz space, in `L²(ℝ^I)`: it takes `f` to
`(x_i - x_j) f + (2πi)⁻¹ ∂f/∂x_j`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: kashaev-quantization-teichmuller p.9
Convention: the domain is the image of the Schwartz functions in L², on which the operator is single valued. -/
def flipArgument (i j : I) : Schrodinger.L2 I →ₗ.[ℂ] Schrodinger.L2 I :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ
      flipArgumentSchwartz i j)).range.toLinearPMap

/-- Kashaev's flip operator `T i j = exp (2 π i p_i q_j) Φ_b (q_i + p_j - q_j)⁻¹` on `L²(ℝ^I)`,
`i ≠ j`, the second factor being given by the functional calculus of the closure of
`q_i + p_j - q_j`. As `Φ_b` has modulus one on the line its inverse there is its conjugate.

See more: andersen-kashaev-tqft-quantum-teichmuller p.15
See more: kashaev-quantization-teichmuller p.9
Convention: the additive normalisation [p, q] = 1/(2πi) of Andersen and Kashaev, with b real and nonzero, Φ_b being even in b; for b = 0 the second factor is 1. -/
def flip (b : ℝ) {i j : I} (hij : i ≠ j) : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  shear hij * (unitaryGroup_flipGroup hij).functionalCalculus (star (Complex.faddeevPhiLine b))

end Kashaev
