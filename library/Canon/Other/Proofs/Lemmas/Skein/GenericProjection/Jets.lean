import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Trigonometric polynomials of degree one with prescribed values and jets

A closed path in a vector space given by a constant and one Fourier mode takes any value at a
point while it vanishes at two others, and any velocity at a point where it vanishes.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed path `a + cos (2πt) b + sin (2πt) c` with coefficients `θ = (a, b, c)`. -/
def trigPath (θ : Fin 3 → V) (t : ℝ) : V :=
  θ 0 + cos (2 * π * t) • θ 1 + sin (2 * π * t) • θ 2

/-- The velocity of the path with coefficients `θ`. -/
def trigVelocity (θ : Fin 3 → V) (t : ℝ) : V :=
  (-sin (2 * π * t) * (2 * π)) • θ 1 + (cos (2 * π * t) * (2 * π)) • θ 2

/-- The velocity of the path is its derivative. -/
lemma hasDerivAt_trigPath (θ : Fin 3 → V) (t : ℝ) :
    HasDerivAt (trigPath θ) (trigVelocity θ t) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((h.cos.smul_const (θ 1)).const_add (θ 0)).add (h.sin.smul_const (θ 2))

/-- The path depends smoothly on its coefficients and the parameter. -/
lemma contDiff_trigPath : ContDiff ℝ ∞ fun w : (Fin 3 → V) × ℝ => trigPath w.1 w.2 := by
  unfold trigPath
  fun_prop

/-- The path is periodic. -/
lemma periodic_trigPath (θ : Fin 3 → V) : Function.Periodic (trigPath θ) 1 := fun t => by
  simp only [trigPath, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- Coefficients act linearly. -/
lemma trigPath_add (θ δ : Fin 3 → V) (t : ℝ) :
    trigPath (θ + δ) t = trigPath θ t + trigPath δ t := by
  simp only [trigPath, Pi.add_apply, smul_add]; abel

/-- Coefficients act linearly. -/
lemma trigPath_smul (r : ℝ) (δ : Fin 3 → V) (t : ℝ) :
    trigPath (r • δ) t = r • trigPath δ t := by
  simp only [trigPath, Pi.smul_apply, smul_add, smul_smul, mul_comm r]

/-- The velocity is linear in the coefficients. -/
lemma trigVelocity_add (θ δ : Fin 3 → V) (t : ℝ) :
    trigVelocity (θ + δ) t = trigVelocity θ t + trigVelocity δ t := by
  simp only [trigVelocity, Pi.add_apply, smul_add]; abel

/-- The velocity is linear in the coefficients. -/
lemma trigVelocity_smul (r : ℝ) (δ : Fin 3 → V) (t : ℝ) :
    trigVelocity (r • δ) t = r • trigVelocity δ t := by
  simp only [trigVelocity, Pi.smul_apply, smul_add, smul_smul, mul_comm r]

/-- At a point a path may vanish with any velocity. -/
lemma exists_trigPath_eq_zero_velocity_eq (t : ℝ) (v : V) :
    ∃ δ : Fin 3 → V, trigPath δ t = 0 ∧ trigVelocity δ t = v := by
  set c := 2 * π * t
  refine ⟨![0, (-sin c / (2 * π)) • v, (cos c / (2 * π)) • v], ?_, ?_⟩
  · simp only [trigPath, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_smul, zero_add, ← add_smul]
    rw [show cos (2 * π * t) * (-sin c / (2 * π)) + sin (2 * π * t) * (cos c / (2 * π)) = 0 by
      simp only [c]; ring, zero_smul]
  · simp only [trigVelocity, Matrix.cons_val_one, Matrix.cons_val, smul_smul, ← add_smul]
    have := sin_sq_add_cos_sq c
    rw [show -sin (2 * π * t) * (2 * π) * (-sin c / (2 * π)) +
      cos (2 * π * t) * (2 * π) * (cos c / (2 * π)) = 1 by
        simp only [c] at this ⊢; field_simp; linarith, one_smul]

/-- The sine of half the phase from `t` vanishes only at `t` up to the period. -/
lemma sin_pi_mul_ne_zero {s t : ℝ} (h : ∀ k : ℤ, t ≠ s + k) : sin (π * (s - t)) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
  refine h (-k) ?_
  have : (k : ℝ) = s - t := mul_left_cancel₀ pi_ne_zero (by linarith)
  push_cast
  linarith

/-- A path takes any value at a point and vanishes at two others. -/
lemma exists_trigPath_eq {s t u : ℝ} (hst : ∀ k : ℤ, t ≠ s + k) (hsu : ∀ k : ℤ, u ≠ s + k)
    (v : V) :
    ∃ δ : Fin 3 → V, trigPath δ s = v ∧ trigPath δ t = 0 ∧ trigPath δ u = 0 := by
  have key : ∀ x, sin (π * (x - t)) * sin (π * (x - u)) =
      cos (π * (t - u)) / 2 + cos (2 * π * x) * (-cos (π * (t + u)) / 2) +
        sin (2 * π * x) * (-sin (π * (t + u)) / 2) := fun x => by
    have h1 := cos_sub (π * (x - t)) (π * (x - u))
    have h2 := cos_add (π * (x - t)) (π * (x - u))
    have e1 : cos (π * (x - t) - π * (x - u)) = cos (π * (t - u)) := by
      rw [← cos_neg]; ring_nf
    have e2 : cos (π * (x - t) + π * (x - u)) =
        cos (2 * π * x) * cos (π * (t + u)) + sin (2 * π * x) * sin (π * (t + u)) := by
      rw [show π * (x - t) + π * (x - u) = 2 * π * x - π * (t + u) by ring, cos_sub]
    rw [e1] at h1
    rw [e2] at h2
    linarith
  set d := sin (π * (s - t)) * sin (π * (s - u))
  have hd : d ≠ 0 := mul_ne_zero (sin_pi_mul_ne_zero hst) (sin_pi_mul_ne_zero hsu)
  set δ : Fin 3 → V := ![(cos (π * (t - u)) / 2 / d) • v, (-cos (π * (t + u)) / 2 / d) • v,
    (-sin (π * (t + u)) / 2 / d) • v]
  have hδ : ∀ x, trigPath δ x = (sin (π * (x - t)) * sin (π * (x - u)) / d) • v := fun x => by
    simp only [trigPath, δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_smul, ← add_smul, key]
    congr 1
    ring
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [hδ, div_self hd, one_smul]
  · rw [hδ]; simp
  · rw [hδ]; simp

end Canon.Skein

end
