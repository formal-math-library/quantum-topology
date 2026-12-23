import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Models.SymplecticPlane
import Canon.Published2.SymplecticAction
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Tests of the symplectic action of a path

The action of a segment is the area of the triangle over it with apex at the origin, a circle has
the area of its disc, and a path turning from one line of the plane to another has the area of the
sector.  Along a family of paths between two isotropic subspaces the action changes by the
symplectic area that is swept out, so the constant paths are critical.
-/

namespace Published2.SymplecticActionTest

open SymplecticAction MeasureTheory Canon.Models.SymplecticPlane
open scoped Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ω : LinearMap.BilinForm ℝ V)

/-- A constant path has action zero. -/
theorem linearAction_const (p : V) : linearAction ω (fun _ => p) = 0 := by
  simp [linearAction]

/-- The action of the segment from `p` to `q` is the area of the triangle `0 p q`. -/
theorem linearAction_segment (hω : ω.IsAlt) (p q : V) :
    linearAction ω (fun s => p + s • (q - p)) = 2⁻¹ * ω p q := by
  have h : ∀ s : ℝ, deriv (fun s : ℝ => p + s • (q - p)) s = q - p := fun s => by
    simpa using (((hasDerivAt_id s).smul_const (q - p)).const_add p).deriv
  have h' : ∀ s : ℝ, ω (p + s • (q - p)) (q - p) = ω p q := fun s => by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hω (q - p), smul_zero,
      add_zero, map_sub, hω p, sub_zero]
  simp only [linearAction, h, h', intervalIntegral.integral_const]
  simp

/-- Running backwards changes the sign of the action. -/
theorem linearAction_reverse (γ : ℝ → V) :
    linearAction ω (fun s => γ (1 - s)) = -linearAction ω γ := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun s => ω (γ s) (deriv γ s)) 1
  simp only [sub_self, sub_zero] at h
  simp [linearAction, deriv_comp_const_sub, h]

attribute [local instance] Complex.finrank_real_complex_fact

/-- The area form of the plane on a vector and a multiple of its rotation by a quarter turn. -/
theorem areaForm_mul_I (z : ℂ) (c : ℝ) :
    Complex.orientation.areaForm z (c * Complex.I * z) = c * Complex.normSq z := by
  rw [Complex.areaForm]
  simp [Complex.normSq_apply]
  ring

/-- An arc of angle `θ` on the circle of radius `r` has the area `θ r² / 2` of its sector. -/
theorem linearAction_arc (r θ : ℝ) :
    linearAction Complex.orientation.areaForm (fun s => r * Complex.exp (θ * Complex.I * s)) =
      θ * r ^ 2 / 2 := by
  have h : ∀ s : ℝ, deriv (fun s : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I * s)) s =
      θ * Complex.I * (r * Complex.exp (θ * Complex.I * s)) := fun s => by
    have := (((hasDerivAt_id (s : ℂ)).const_mul (θ * Complex.I)).cexp.const_mul (r : ℂ)).comp_ofReal
    simpa [mul_comm, mul_left_comm, mul_assoc] using this.deriv
  have h' : ∀ s : ℝ, Complex.normSq (r * Complex.exp (θ * Complex.I * s)) = r ^ 2 := fun s => by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
      show (θ : ℂ) * Complex.I * s = (θ * s : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    simp
  simp only [linearAction, h, areaForm_mul_I, h', intervalIntegral.integral_const]
  simp
  ring

/-- The action of a circle is the symplectic area of the disc that it bounds. -/
theorem linearAction_circle {r : ℝ} (hr : 0 ≤ r) :
    linearAction Complex.orientation.areaForm
        (fun s => r * Complex.exp ((2 * Real.pi : ℝ) * Complex.I * s)) =
      (form 1 one_ne_zero).area (fun z : ℂ => z) (Metric.closedBall 0 r) := by
  have h : ∀ z : ℂ, (form 1 one_ne_zero).toFun z
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) z Complex.I] = 1 := fun z => by
    simp only [mfderiv_eq_fderiv, fderiv_fun_id]
    change (form 1 one_ne_zero).toFun z ![(1 : ℂ), Complex.I] = 1
    simp [form_apply]
  rw [linearAction_arc]
  simp only [SymplecticForm.area, h, setIntegral_const, smul_eq_mul, measureReal_def,
    Complex.volume_closedBall]
  simp [hr]
  ring

/-- The first variation of the action, along a path `γ` between two isotropic subspaces and a field
`ξ` along it that keeps the ends in these subspaces, is the area that is swept out. -/
theorem hasDerivAt_linearAction [FiniteDimensional ℝ V] (hω : ω.IsAlt) {γ ξ : ℝ → V}
    (hγ : ContDiff ℝ 1 γ) (hξ : ContDiff ℝ 1 ξ) (h₀ : ω (γ 0) (ξ 0) = 0) (h₁ : ω (γ 1) (ξ 1) = 0) :
    HasDerivAt (fun τ : ℝ => linearAction ω (fun s => γ s + τ • ξ s))
      (∫ s in (0 : ℝ)..1, ω (ξ s) (deriv γ s)) 0 := by
  have dγ : ∀ s, HasDerivAt γ (deriv γ s) s := fun s =>
    (hγ.differentiable one_ne_zero s).hasDerivAt
  have dξ : ∀ s, HasDerivAt ξ (deriv ξ s) s := fun s =>
    (hξ.differentiable one_ne_zero s).hasDerivAt
  have cont : ∀ {f g : ℝ → V}, Continuous f → Continuous g →
      IntervalIntegrable (fun s => ω (f s) (g s)) volume 0 1 := fun {f g} hf hg =>
    ((ω.toContinuousBilinearMap.continuous.comp hf).clm_apply hg).intervalIntegrable 0 1
  have cγ := hγ.continuous_deriv le_rfl
  have cξ := hξ.continuous_deriv le_rfl
  have parts : (∫ s in (0 : ℝ)..1, ω (γ s) (deriv ξ s)) =
      ∫ s in (0 : ℝ)..1, ω (ξ s) (deriv γ s) := by
    have h : ∀ s, HasDerivAt (fun s => ω (γ s) (ξ s))
        (ω (γ s) (deriv ξ s) - ω (ξ s) (deriv γ s)) s :=
      fun s => by
        have := (ω.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt s (dγ s)).clm_apply (dξ s)
        have e : ω (deriv γ s) (ξ s) = -ω (ξ s) (deriv γ s) := (hω.neg _ _).symm
        simpa [e, sub_eq_neg_add] using this
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h s)
      ((cont hγ.continuous cξ).sub (cont hξ.continuous cγ))
    rw [intervalIntegral.integral_sub (cont hγ.continuous cξ) (cont hξ.continuous cγ), h₀, h₁]
      at this
    linarith
  have expand : ∀ τ : ℝ, linearAction ω (fun s => γ s + τ • ξ s) = linearAction ω γ +
      (τ * ∫ s in (0 : ℝ)..1, ω (ξ s) (deriv γ s)) + τ ^ 2 * linearAction ω ξ := fun τ => by
    have h : ∀ s, ω (γ s + τ • ξ s) (deriv (fun s => γ s + τ • ξ s) s) = ω (γ s) (deriv γ s) +
        τ * (ω (γ s) (deriv ξ s) + ω (ξ s) (deriv γ s)) + τ ^ 2 * ω (ξ s) (deriv ξ s) := fun s => by
      rw [((dγ s).fun_add ((dξ s).fun_const_smul τ)).deriv]
      simp
      ring
    simp only [linearAction, h]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (cont hγ.continuous cξ) (cont hξ.continuous cγ), parts]
    · ring
    · exact cont hγ.continuous cγ
    · exact ((cont hγ.continuous cξ).add (cont hξ.continuous cγ)).const_mul τ
    · exact (cont hγ.continuous cγ).add
        (((cont hγ.continuous cξ).add (cont hξ.continuous cγ)).const_mul τ)
    · exact (cont hξ.continuous cξ).const_mul _
  rw [funext expand]
  have := (((hasDerivAt_id (0 : ℝ)).mul_const (∫ s in (0 : ℝ)..1, ω (ξ s) (deriv γ s))).const_add
    (linearAction ω γ)).fun_add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (linearAction ω ξ))
  simpa using this

end Published2.SymplecticActionTest
