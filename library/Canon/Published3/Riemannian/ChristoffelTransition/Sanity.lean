/-
Tests for the transformation law of the Christoffel symbols.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Published3.Riemannian.ChristoffelTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for the transformation law of the Christoffel symbols

* The law holds for the Levi-Civita connection: if a map `τ` pulls the metric `m'` back to the
  metric `m`, the second derivative of `τ` is the right-hand side for the symbols of `m` and of
  `m'`.
* The right-hand side satisfies the chain rule of second derivatives, and for the identity it is the
  difference of the two connections.
* A linear change of coordinates has the second derivative zero, and it turns the symbols `Γ` into
  `A Γ(A⁻¹ u, A⁻¹ v)`.
* Example: on the half line with the coordinate `x` and the flat connection, the coordinate
  `y = log x` has the Christoffel symbol `1`.  This gives the second derivatives of the exponential
  and of the logarithm.
-/

namespace Published3.Riemannian.ChristoffelTransitionSanity

open _root_.Riemannian

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The law for the Levi-Civita connection**: the second derivative of a map that pulls the metric
`m'` back to the metric `m` is the right-hand side for the Christoffel symbols of `m` and `m'`. -/
theorem fderiv_fderiv_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m m' : V → V →L[ℝ] V →L[ℝ] ℝ} {U U' : Set V} {τ : V → V} {y : V}
    (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y) :
    fderiv ℝ (fderiv ℝ τ) y =
      christoffelTransition (fderiv ℝ τ y) (christoffelCLM m y) (christoffelCLM m' (τ y)) := by
  ext u v
  exact eq_sub_of_add_eq (fderiv_christoffel hm hm' hy hy' hτ hp u v).symm

/-- The chain rule for two changes of coordinates. -/
theorem christoffelTransition_comp (A : E →L[ℝ] F) (B : F →L[ℝ] G) (Γ : E →L[ℝ] E →L[ℝ] E)
    (Γ' : F →L[ℝ] F →L[ℝ] F) (Γ'' : G →L[ℝ] G →L[ℝ] G) (u v : E) :
    christoffelTransition (B.comp A) Γ Γ'' u v =
      B (christoffelTransition A Γ Γ' u v) + christoffelTransition B Γ' Γ'' (A u) (A v) := by
  simp [christoffelTransition]

/-- For the identity the right-hand side is the difference of the two connections. -/
theorem christoffelTransition_id (Γ Γ' : E →L[ℝ] E →L[ℝ] E) :
    christoffelTransition (ContinuousLinearMap.id ℝ E) Γ Γ' = Γ - Γ' := by
  ext u v
  rfl

/-- The second derivative zero, of a linear change of coordinates `A`, means that the new symbols
are `A Γ(A⁻¹ u, A⁻¹ v)`. -/
theorem christoffelTransition_eq_zero_iff (A : E ≃L[ℝ] F) (Γ : E →L[ℝ] E →L[ℝ] E)
    (Γ' : F →L[ℝ] F →L[ℝ] F) : christoffelTransition (A : E →L[ℝ] F) Γ Γ' = 0 ↔
      ∀ u v, Γ' u v = A (Γ (A.symm u) (A.symm v)) := by
  refine ⟨fun h u v => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun T => T (A.symm u) (A.symm v)) h
    exact (sub_eq_zero.1 (by simpa [christoffelTransition] using h1)).symm
  · ext u v
    simp [christoffelTransition, h]

/-- The second derivative of the exponential, from the coordinate `y = log x` with the symbol `1` to
the flat coordinate `x`. -/
theorem fderiv_fderiv_exp (y : ℝ) : fderiv ℝ (fderiv ℝ Real.exp) y =
    christoffelTransition (fderiv ℝ Real.exp y) (ContinuousLinearMap.mul ℝ ℝ) 0 := by
  have h : fderiv ℝ Real.exp = fun y => Real.exp y • (1 : ℝ →L[ℝ] ℝ) := by
    ext y
    simp
  rw [h, ((Real.hasDerivAt_exp y).hasFDerivAt.smul_const (1 : ℝ →L[ℝ] ℝ)).fderiv]
  ext
  simp [christoffelTransition]

/-- The second derivative of the logarithm, from the flat coordinate `x` to the coordinate
`y = log x` with the symbol `1`. -/
theorem fderiv_fderiv_log {x : ℝ} (hx : x ≠ 0) : fderiv ℝ (fderiv ℝ Real.log) x =
    christoffelTransition (fderiv ℝ Real.log x) 0 (ContinuousLinearMap.mul ℝ ℝ) := by
  have h : fderiv ℝ Real.log = fun x => x⁻¹ • (1 : ℝ →L[ℝ] ℝ) := by
    ext x
    simp [Real.deriv_log]
  rw [h, ((hasDerivAt_inv hx).hasFDerivAt.smul_const (1 : ℝ →L[ℝ] ℝ)).fderiv]
  ext
  simp [christoffelTransition]
  field_simp

end Published3.Riemannian.ChristoffelTransitionSanity
