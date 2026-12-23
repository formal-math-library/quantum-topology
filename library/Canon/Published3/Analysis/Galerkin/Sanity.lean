/-
Tests for Galerkin approximations.
-/
import Canon.Published3.Analysis.Galerkin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for Galerkin approximations

* The functions of the method are orthonormal, `orthonormal_toLp_iff`; for a function of another
  norm there are no approximations.
* The time derivative of an approximation is the projection of the right-hand side, and it begins at
  the projection of the initial value.
* For an orthonormal family the difference of the two sides of the equation is orthogonal to it.
* For the equation `du/dt = -u²` on the unit interval and the constant function alone, the
  approximation with the initial value `x` is `1 / (2 + t)`.  The solution `x / (1 + t x)` is no
  approximation, and neither is the constant function `1 / 2`.
-/

namespace Published3

open MeasureTheory

section

variable {X F κ : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Fintype κ] {μ : Measure X} {e : κ → X → ℝ} {G : ℝ → (X → F) → X → F}
  {J : Set ℝ} {u₀ : X → F} {u : ℝ → X → F}

omit [Fintype κ] in
/-- The functions `eᵢ` are orthonormal: the integrals of their products are 1 and 0. -/
theorem orthonormal_toLp_iff [DecidableEq κ] (h : ∀ i, MemLp (e i) 2 μ) :
    (Orthonormal ℝ fun i => (h i).toLp (e i)) ↔
      ∀ i j, ∫ x, e i x * e j x ∂μ = if i = j then 1 else 0 := by
  rw [orthonormal_iff_ite]
  refine forall₂_congr fun i j => ?_
  have hij : inner ℝ ((h i).toLp (e i)) ((h j).toLp (e j)) = ∫ x, e i x * e j x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h i).coeFn_toLp, (h j).coeFn_toLp] with x hi hj
    rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hij]

/-- An approximation begins at the projection of the initial value. -/
theorem IsGalerkinApproximation.apply_zero (h : IsGalerkinApproximation μ e G J u₀ u) (x : X) :
    u 0 x = ∑ i, e i x • ∫ y, e i y • u₀ y ∂μ := by
  obtain ⟨⟨-, hJ⟩, -, -, -, c, hc, h⟩ := h
  simp only [(h 0 hJ.1).2, hc]

/-- The time derivative of an approximation is the projection of the right-hand side. -/
theorem IsGalerkinApproximation.hasDerivWithinAt (h : IsGalerkinApproximation μ e G J u₀ u) {t : ℝ}
    (ht : t ∈ J) (x : X) :
    HasDerivWithinAt (fun s => u s x) (∑ i, e i x • ∫ y, e i y • G t (u t) y ∂μ) J t := by
  obtain ⟨-, -, -, -, c, -, h⟩ := h
  have h1 : HasDerivWithinAt (fun s => ∑ i, e i x • c s i)
      (∑ i, e i x • galerkinField μ e G t (c t) i) J t :=
    HasDerivWithinAt.fun_sum fun i _ => ((hasDerivWithinAt_pi.1 (h t ht).1) i).const_smul (e i x)
  have h2 : ∀ i, galerkinField μ e G t (c t) i = ∫ y, e i y • G t (u t) y ∂μ := fun i => by
    rw [galerkinField, (h t ht).2]
  simp only [h2] at h1
  exact h1.congr (fun s hs => by rw [(h s hs).2]) (by rw [(h t ht).2])

/-- For an orthonormal family the difference of the two sides of the equation is orthogonal to the
functions of the family. -/
theorem integral_smul_galerkinField [DecidableEq κ]
    (hi : ∀ i j, Integrable (fun x => e i x * e j x) μ)
    (he : ∀ i j, ∫ x, e i x * e j x ∂μ = if i = j then 1 else 0) (t : ℝ) (c : κ → F) (j : κ) :
    ∫ x, e j x • ∑ i, e i x • galerkinField μ e G t c i ∂μ =
      ∫ x, e j x • G t (fun y => ∑ i, e i y • c i) x ∂μ := by
  simp only [Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ fun i _ => (hi j i).smul_const _]
  simp [integral_smul_const, he]
  rfl

end

/-- The field of the equation `du/dt = u + t` for the function `√3 x` of norm one on the unit
interval is `c + √3 t / 2`. -/
theorem galerkinField_interval : galerkinField (volume.restrict (Set.Ioc (0 : ℝ) 1))
    (fun (_ : Unit) x => √3 * x) (fun t u x => u x + t) 2 (fun _ => 3) () = 3 + √3 := by
  have h : ∀ x : ℝ, √3 * x * (√3 * x * 3 + 2) = 9 * x ^ 2 + 2 * √3 * x := fun x => by
    linear_combination 3 * x ^ 2 * Real.sq_sqrt (zero_le_three (α := ℝ))
  simp only [galerkinField, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, h,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_add (f := fun x : ℝ => 9 * x ^ 2) (g := fun x : ℝ => 2 * √3 * x)
    ((by fun_prop : Continuous fun x : ℝ => 9 * x ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => 2 * √3 * x).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id]
  norm_num
  ring

/-- For the equation `du/dt = -u²` and the constant function on the unit interval the approximation
with the initial value `x` is `1 / (2 + t)`. -/
theorem isGalerkinApproximation_square :
    IsGalerkinApproximation (volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun (_ : Unit) _ => 1)
      (fun _ u x => -u x ^ 2) (Set.Ici 0) (fun x => x) fun t _ => 1 / (2 + t) := by
  refine ⟨⟨Set.ordConnected_Ici, isLeast_Ici⟩, ⟨fun _ => memLp_const 1,
    (orthonormal_toLp_iff _).2 fun _ _ => by simp⟩, fun _ => ?_, fun t _ _ => integrable_const _,
    fun t _ => 1 / (2 + t), fun _ => ?_, fun t ht => ⟨hasDerivWithinAt_pi.2 fun _ => ?_, ?_⟩⟩
  · have : Integrable (fun x : ℝ => x) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      continuous_id.integrableOn_Ioc
    simpa using this
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    norm_num
  · have h0 : 2 + t ≠ 0 := by
      have : (0 : ℝ) ≤ t := ht
      positivity
    have h1 : galerkinField (volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun (_ : Unit) _ => 1)
        (fun _ u x => -u x ^ 2) t (fun _ => 1 / (2 + t)) () = -1 / (2 + t) ^ 2 := by
      simp [galerkinField]
      ring
    rw [h1]
    simpa using (((hasDerivAt_id' t).const_add 2).fun_inv h0).hasDerivWithinAt
  · simp

/-- The constant function 2 on the unit interval has norm 2, so that nothing is a Galerkin
approximation for it.  Without the condition the equation `du/dt = u` would have the approximation
`4 exp (4 t)` with the initial value 1. -/
theorem not_isGalerkinApproximation_two (G : ℝ → (ℝ → ℝ) → ℝ → ℝ) (J : Set ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : ¬ IsGalerkinApproximation (volume.restrict (Set.Ioc (0 : ℝ) 1))
      (fun (_ : Unit) _ => 2) G J u₀ u := fun ⟨_, ⟨h, he⟩, _⟩ => by
  have := (orthonormal_toLp_iff h).1 he () ()
  norm_num at this

/-- The initial value `1 / x` on the unit interval has no projection to the constant functions, and
so no approximation. -/
theorem not_isGalerkinApproximation_inv (G : ℝ → (ℝ → ℝ) → ℝ → ℝ) (J : Set ℝ) (u : ℝ → ℝ → ℝ) :
    ¬ IsGalerkinApproximation (volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun (_ : Unit) _ => 1) G J
      (fun x => x⁻¹) u := fun ⟨_, _, h, _⟩ => by
  have h1 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (by simpa [IntegrableOn] using h ())
  simp at h1

/-- The solution `x / (1 + t x)` itself is not the approximation: it does not begin at a constant
function. -/
theorem not_isGalerkinApproximation_solution :
    ¬ IsGalerkinApproximation (volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun (_ : Unit) _ => 1)
      (fun _ u x => -u x ^ 2) (Set.Ici 0) (fun x => x) fun t x => x / (1 + t * x) := fun h => by
  have h0 := (h.apply_zero 0).trans (h.apply_zero 1).symm
  norm_num at h0

/-- The projection `1 / 2` of the initial value, kept for all times, is not the approximation: its
derivative is not the projection of the right-hand side. -/
theorem not_isGalerkinApproximation_const :
    ¬ IsGalerkinApproximation (volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun (_ : Unit) _ => 1)
      (fun _ u x => -u x ^ 2) (Set.Ici 0) (fun x => x) fun _ _ => 1 / 2 := fun h => by
  have h0 := (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _
    (h.hasDerivWithinAt Set.self_mem_Ici 0) (hasDerivWithinAt_const ..)
  norm_num at h0

end Published3
