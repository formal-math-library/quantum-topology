/-
Tests for the Knizhnik–Zamolodchikov form along a path.
-/
import Canon.Published2.KZ.FormalTransport.Sanity
import Canon.Published2.KZ.PathForm

/-!
# Tests for the Knizhnik–Zamolodchikov form along a path

The form is the coefficient of the differential equation of the parallel transport. On a tensor
power it is the connection form of the Knizhnik–Zamolodchikov equations on the velocity of the path.
When the second of two points turns once round the first at constant speed, it is the operator
itself.
-/

namespace Published2.KZ.PathFormSanity

open scoped TensorProduct
open KnizhnikZamolodchikov (configurationSpace)

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (T : {p : Fin n × Fin n // p.1 < p.2} → A)

/-- The coefficients are those of the holonomy series of the library. -/
theorem pathForm_eq_sum_pullbackCoeff (γ : ℝ → Fin n → ℂ) (s : ℝ) :
    pathForm T γ s = ∑ p, _root_.KZ.pullbackCoeff n γ p s • T p := by
  rw [pathForm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => smul_smul _ _ _

/-- The value on a path of distinct points, by the forms `d log (z_a - z_b)`. -/
theorem pathForm_eq_sum_oneForm (γ : ℝ → Fin n → ℂ) (s : ℝ) (hs : γ s ∈ configurationSpace n) :
    pathForm T γ s = (2 * Real.pi * Complex.I)⁻¹ • ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      KnizhnikZamolodchikov.oneForm p.1.1 p.1.2 p.2.ne ⟨γ s, hs⟩ (deriv γ s) • T p := by
  rw [pathForm_eq_sum_pullbackCoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [_root_.KZ.HolonomySanity.pullbackCoeff_eq_oneForm n γ p s hs, mul_smul]

/-- Along a continuously differentiable path of distinct points the parallel transport `I` solves
the equation `dI/dt = ħ ω(γ') I`. -/
theorem hasDerivAt_formalTransport {γ : ℝ → Fin n → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hd : ∀ s, γ s ∈ configurationSpace n) (a t : ℝ) (k : ℕ) (φ : Module.Dual ℂ A) :
    HasDerivAt (fun s => φ (PowerSeries.coeff (k + 1) (formalTransport T γ a s)))
      (φ (pathForm T γ t * PowerSeries.coeff k (formalTransport T γ a t))) t := by
  have h := FormalTransportSanity.hasDerivAt_coeff_succ T hγ hd a t k φ
  rw [pathForm_eq_sum_oneForm T γ t (hd t), Finset.smul_sum]
  simpa only [mul_smul] using h

/-- On a tensor power the form is the connection form of the Knizhnik–Zamolodchikov equations on the
velocity of the path. -/
theorem pathForm_pairOperator {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (V : Type*) [AddCommGroup V]
    [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V] (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (s : ℝ)
    (hs : γ s ∈ configurationSpace n) :
    pathForm (fun p => pairOperator V t p.1.1 p.1.2 p.2.ne) γ s =
      connectionForm V 1 t ⟨γ s, hs⟩ (deriv γ s) := by
  rw [pathForm_eq_sum_oneForm _ γ s hs, ConnectionSanity.connectionForm_apply, one_div]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp [KnizhnikZamolodchikov.oneForm, div_eq_inv_mul]

/-- When the second of two points turns once round the first, the form is the operator. -/
theorem pathForm_circle (T : A) (s : ℝ) :
    pathForm (fun _ => T) _root_.KZ.HolonomySanity.circle s = T := by
  have h : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) = {⟨(0, 1), by decide⟩} := by
    decide
  rw [pathForm_eq_sum_pullbackCoeff, h, Finset.sum_singleton,
    _root_.KZ.HolonomySanity.pullbackCoeff_circle, one_smul]

/-- The form vanishes along a constant path. -/
theorem pathForm_const (z : Fin n → ℂ) (s : ℝ) : pathForm T (fun _ => z) s = 0 := by
  simp [pathForm]

end Published2.KZ.PathFormSanity
