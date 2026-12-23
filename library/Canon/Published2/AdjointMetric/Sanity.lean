/-
Tests for the metric of the adjoint bundle over hyperbolic 3-space.
-/
import Canon.Published2.AdjointMetric
import Canon.Published2.FlatForm.HalfSpace.Sanity
import Canon.Published2.HermitianModel.Sanity

/-!
# Tests for the metric of the adjoint bundle

At the point `(0, 1)` the metric is the Frobenius inner product, and it is invariant under `SL(2,
ℂ)`, which determines it.  It is an inner product at every point, and it gives the norm of the forms
with values in the adjoint representation.
-/

noncomputable section

namespace Published2.AdjointMetricSanity

open AdjointMetric FlatForm HermitianModel Hyperbolic Matrix
open scoped ComplexOrder Manifold MatrixGroups

/-- Value. At the point `(0, 1)` the metric is the Frobenius inner product. -/
theorem adjointMetric_base (v w : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMetric (UpperHalfSpace.mk 0 1 one_pos) v w = (v * wᴴ).trace.re := by
  have h : toHermitian (UpperHalfSpace.mk 0 1 one_pos) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toHermitian]
  simp [adjointMetric, h]

/-- Property. The metric is invariant under the action of `SL(2, ℂ)`. -/
theorem adjointMetric_smul (g : SL(2, ℂ)) (p : UpperHalfSpace) (v w : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMetric (g • p) (g.1 * v * (g⁻¹).1) (g.1 * w * (g⁻¹).1) = adjointMetric p v w := by
  have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have h2 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h3 : g.1ᴴ * (g⁻¹).1ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h4 : (toHermitian (g • p))⁻¹ = (g⁻¹).1ᴴ * (toHermitian p)⁻¹ * (g⁻¹).1 := by
    refine inv_eq_right_inv ?_
    have h5 : toHermitian p * (toHermitian p)⁻¹ = 1 :=
      mul_nonsing_inv _ (by rw [Sanity.det_toHermitian]; exact isUnit_one)
    calc toHermitian (g • p) * ((g⁻¹).1ᴴ * (toHermitian p)⁻¹ * (g⁻¹).1)
        = g.1 * (toHermitian p * (g.1ᴴ * (g⁻¹).1ᴴ) * (toHermitian p)⁻¹) * (g⁻¹).1 := by
          rw [Sanity.toHermitian_smul]
          noncomm_ring
      _ = 1 := by rw [h3, mul_one, h5, mul_one, h2]
  have h5 : (toHermitian (g • p))⁻¹ * (g.1 * v * (g⁻¹).1) * toHermitian (g • p) *
      (g.1 * w * (g⁻¹).1)ᴴ =
      (g⁻¹).1ᴴ * ((toHermitian p)⁻¹ * v * toHermitian p * wᴴ) * g.1ᴴ := by
    calc _ = (g⁻¹).1ᴴ * ((toHermitian p)⁻¹ * ((g⁻¹).1 * g.1) * v * ((g⁻¹).1 * g.1) * toHermitian p *
          (g.1ᴴ * (g⁻¹).1ᴴ) * wᴴ) * g.1ᴴ := by
          rw [h4, Sanity.toHermitian_smul, conjTranspose_mul, conjTranspose_mul]
          noncomm_ring
      _ = _ := by rw [h1, h3, mul_one, mul_one, mul_one]
  refine congrArg Complex.re ((congrArg Matrix.trace h5).trans ?_)
  rw [trace_mul_cycle, h3, one_mul]

/-- The metric at a point is the Frobenius inner product of the matrices moved back to the point
`(0, 1)`. -/
theorem adjointMetric_smul_base (g : SL(2, ℂ)) (v w : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMetric (g • UpperHalfSpace.mk 0 1 one_pos) v w =
      ((g⁻¹).1 * v * g.1 * ((g⁻¹).1 * w * g.1)ᴴ).trace.re := by
  have h2 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h (v : Matrix (Fin 2) (Fin 2) ℂ) : g.1 * ((g⁻¹).1 * v * g.1) * (g⁻¹).1 = v := by
    calc _ = g.1 * (g⁻¹).1 * v * (g.1 * (g⁻¹).1) := by noncomm_ring
      _ = v := by rw [h2, one_mul, mul_one]
  have h5 := adjointMetric_smul g (UpperHalfSpace.mk 0 1 one_pos) ((g⁻¹).1 * v * g.1)
    ((g⁻¹).1 * w * g.1)
  rw [h, h] at h5
  exact h5.trans (adjointMetric_base _ _)

/-- Property. The metric is symmetric. -/
theorem adjointMetric_comm (p : UpperHalfSpace) (v w : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMetric p v w = adjointMetric p w v := by
  obtain ⟨g, rfl⟩ := Sanity.exists_smul_base p
  refine (adjointMetric_smul_base g v w).trans (Eq.trans ?_ (adjointMetric_smul_base g w v).symm)
  rw [← Complex.conj_re, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- Property. The metric is positive. -/
theorem adjointMetric_pos (p : UpperHalfSpace) {v : Matrix (Fin 2) (Fin 2) ℂ} (hv : v ≠ 0) :
    0 < adjointMetric p v v := by
  obtain ⟨g, rfl⟩ := Sanity.exists_smul_base p
  have h2 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h0 : (g⁻¹).1 * v * g.1 ≠ 0 := by
    intro h
    refine hv ?_
    calc v = g.1 * (g⁻¹).1 * v * (g.1 * (g⁻¹).1) := by rw [h2, one_mul, mul_one]
      _ = g.1 * ((g⁻¹).1 * v * g.1) * (g⁻¹).1 := by noncomm_ring
      _ = 0 := by rw [h, mul_zero, zero_mul]
  have h3 : 0 < ((g⁻¹).1 * v * g.1 * ((g⁻¹).1 * v * g.1)ᴴ).trace :=
    (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne'
      (trace_mul_conjTranspose_self_eq_zero_iff.not.2 h0)
  exact (Complex.pos_iff.1 h3).1.trans_eq (adjointMetric_smul_base g v v).symm

/-- Value. The upper matrix unit, an infinitesimal translation of the plane, has the length `1 / t`
at the height `t`. -/
theorem adjointMetric_single (p : UpperHalfSpace) :
    adjointMetric p !![0, 1; 0, 0] !![0, 1; 0, 0] = (p.t ^ 2)⁻¹ := by
  have h : (toHermitian p)⁻¹ = (toHermitian p).adjugate := by
    rw [inv_def, Sanity.det_toHermitian]
    simp
  have h1 : ((toHermitian p).adjugate * !![0, 1; 0, 0] * toHermitian p * !![0, 1; 0, 0]ᴴ).trace =
      (((p.t ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp only [adjugate_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply]
    simp [toHermitian]
    ring
  exact (congrArg (fun A => (A * !![0, 1; 0, 0] * toHermitian p * !![0, 1; 0, 0]ᴴ).trace.re)
    h).trans
    (congrArg Complex.re h1)

attribute [local instance] halfSpaceChart

/-- Property. For the adjoint representation the norm of the functions with values in a flat bundle
is that of the metric.  The representation space `V` is identified with matrices by `L`, and its
norm is the Frobenius norm. -/
theorem normSq_ofFunction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : SL(2, ℂ) →* V →L[ℝ] V)
    (L : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (hL : ∀ v, ‖v‖ ^ 2 = (L v * (L v)ᴴ).trace.re)
    (hρ : ∀ g v, L (ρ g v) = g.1 * L v * (g⁻¹).1) (f : UpperHalfSpace → V) (x : UpperHalfSpace) :
    normSq ρ (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) f) x =
      adjointMetric x (L (f x)) (L (f x)) := by
  obtain ⟨g, rfl, h⟩ := HalfSpaceTests.exists_normSq_eq ρ (k := 0) x
  rw [h, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, hL, hρ, inv_inv]
  exact (adjointMetric_smul_base g _ _).symm

end Published2.AdjointMetricSanity

end
