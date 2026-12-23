import Canon.Lemmas.Riemannian.ConstantCurvature
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.JacobiOperator
import Canon.Riemannian.Curvature.Sanity
import Canon.Riemannian.Ricci

/-!
# Tests for the Jacobi operators

The Jacobi operator is linear and symmetric, kills its own vector, and has the Ricci curvature as
trace and the sectional curvatures as values of its quadratic form. For a metric of constant
curvature, as for the round sphere, it is a multiple of a projection; for a constant metric it
vanishes.
-/

namespace Published3.Riemannian.JacobiOperatorSanity

open _root_.Riemannian

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The Jacobi operator is additive. -/
theorem add (h : IsMetricOn g U) (hy : y ∈ U) (v w w' : E) :
    jacobiOperator g y v (w + w') = jacobiOperator g y v w + jacobiOperator g y v w' := by
  simp only [jacobiOperator, h.curvature_eq hy, map_add, add_apply]
  abel

/-- The Jacobi operator is homogeneous. -/
theorem smul (h : IsMetricOn g U) (hy : y ∈ U) (v w : E) (c : ℝ) :
    jacobiOperator g y v (c • w) = c • jacobiOperator g y v w := by
  simp only [jacobiOperator, h.curvature_eq hy, map_smul, smul_apply, smul_add,
    smul_sub]

omit [FiniteDimensional ℝ E] in
/-- The Jacobi operator kills its own vector. -/
theorem self (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y v : E) : jacobiOperator g y v v = 0 := by
  simp [jacobiOperator, curvature]

/-- The Jacobi operator is symmetric for the metric. -/
theorem symmetric (h : IsMetricOn g U) (hy : y ∈ U) (v w w' : E) :
    g y (jacobiOperator g y v w) w' = g y w (jacobiOperator g y v w') := by
  have hB := congrArg (fun z => g y z v) (curvature_bianchi h.symm y w v w')
  have h1 := h.apply_curvature_swap hy w v w' v
  have h2 : g y (curvature g y v w' w) v = g y (curvature g y w' v v) w := by
    rw [h.apply_curvature_swap hy, curvature_antisymm, map_neg, neg_apply, neg_neg]
  have h3 := h.apply_curvature_swap hy w' w v v
  simp only [map_add, add_apply, map_zero, zero_apply] at hB
  rw [h.symm y w, jacobiOperator, jacobiOperator]
  linarith

/-- The sectional curvature of the plane spanned by two vectors. -/
theorem sectional (h : IsMetricOn g U) (hy : y ∈ U) (v w : E) :
    sectionalCurvature g y w v =
      g y (jacobiOperator g y v w) w / (g y w w * g y v v - g y w v ^ 2) := by
  rw [sectionalCurvature, jacobiOperator, h.apply_curvature_swap hy, neg_neg]

/-- For a metric of constant curvature `κ` the Jacobi operator of a unit vector is `κ` times the
projection to the orthogonal complement. -/
theorem constant_curvature (h : IsMetricOn g U) (hy : y ∈ U) {κ : ℝ}
    (hκ : ∀ u v : E, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) (v w : E) :
    jacobiOperator g y v w = κ • (g y v v • w - g y w v • v) := by
  rw [jacobiOperator, h.curvature_eq_of_sectionalCurvature_eq hy hκ]

/-- The Jacobi operators of the unit sphere, in the coordinates of the central projection. -/
theorem sphere (y v w : E) : jacobiOperator (centralMetric 1) y v w =
    centralMetric 1 y v v • w - centralMetric 1 y w v • v := by
  rw [jacobiOperator, curvature_centralMetric (by positivity), one_smul]

omit [FiniteDimensional ℝ E] in
/-- The Jacobi operators of a constant metric vanish. -/
theorem flat (B : E →L[ℝ] E →L[ℝ] ℝ) (y v w : E) : jacobiOperator (fun _ => B) y v w = 0 :=
  curvature_const B y w v v

end

/-- On the unit sphere of dimension two the Jacobi operator of the first basis vector fixes the
second one, here at the origin of the central projection. -/
theorem sphere_plane : jacobiOperator (centralMetric 1) 0 (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) = (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  rw [sphere]
  simp [centralMetric_apply, EuclideanSpace.inner_single_left]

/-- The trace of the Jacobi operator of `v` is the Ricci curvature of `v`. -/
theorem sum_diagonal {n : ℕ} (g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, jacobiOperator g y v (EuclideanSpace.single i 1) i = ricci g y v v := rfl

end Published3.Riemannian.JacobiOperatorSanity
