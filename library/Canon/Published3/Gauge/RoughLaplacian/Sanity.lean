/-
Tests for the rough Laplacian.
-/
import Canon.Published3.Gauge.RoughLaplacian
import Canon.Published3.Gauge.CovariantDerivative.Sanity
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.RoughLaplacian.Sanity
import Canon.Lemmas.Links3.LinearAlgebra.MetricTrace
import Canon.Riemannian.Christoffel.Sanity

/-!
# Tests for the rough Laplacian

* The rough Laplacian is the sum of the second covariant derivatives along the vectors of any
  orthonormal basis, and it can be computed in any basis.
* For real functions it is the Laplace–Beltrami operator, and so the rough Laplacian of tensor
  fields of the degree zero.
* Values in hyperbolic space, and for a connection on the plane that is not flat.
-/

noncomputable section

namespace Published3.Gauge.RoughLaplacianSanity

open _root_.Gauge Module Set CovariantDerivativeSanity
open scoped ContDiff

set_option maxSynthPendingDepth 3

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- Property: the second covariant derivative is a bilinear function of the two vectors. -/
theorem exists_linear_secondCovariantDerivative (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (A : DomainConnection G s) {X : E → 𝔸} {x : E} (hx : x ∈ s) (hX : ContDiffOn ℝ 2 X s) :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] 𝔸, ∀ u v, secondCovariantDerivative g A X x u v = B u v := by
  have h : ∀ u v, secondCovariantDerivative g A X x u v =
      fderivWithin ℝ (fderivWithin ℝ X s) s x u v + ⁅A.partialDeriv x u v, X x⁆ +
        ⁅A.form x v, fderivWithin ℝ X s x u⁆ + ⁅A.form x u, fderivWithin ℝ X s x v⁆ +
          ⁅A.form x u, ⁅A.form x v, X x⁆⁆ -
        (fderivWithin ℝ X s x (Riemannian.christoffel g x u v) +
          ⁅A.form x (Riemannian.christoffel g x u v), X x⁆) := fun u v => by
    rw [secondCovariantDerivative, covariantDerivative_covariantDerivative A hx hX]
    rfl
  have hΓ : ∀ u u' v v' (c : ℝ),
      Riemannian.christoffel g x (u + u') v =
        Riemannian.christoffel g x u v + Riemannian.christoffel g x u' v ∧
      Riemannian.christoffel g x (c • u) v = c • Riemannian.christoffel g x u v ∧
      Riemannian.christoffel g x u (v + v') =
        Riemannian.christoffel g x u v + Riemannian.christoffel g x u v' ∧
      Riemannian.christoffel g x u (c • v) = c • Riemannian.christoffel g x u v := by
    intro u u' v v' c
    simp only [Riemannian.christoffel, ← map_add, ← map_smul]
    refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩ <;> ext w <;>
      simp [Riemannian.christoffelLower] <;> ring
  refine ⟨LinearMap.mk₂ ℝ (secondCovariantDerivative g A X x) ?_ ?_ ?_ ?_, fun u v => rfl⟩
  · intro u u' v
    simp only [h, (hΓ u u' v v 0).1, map_add, add_apply, DomainConnection.partialDeriv,
      Ring.lie_def, add_mul, mul_add, mul_sub, sub_mul]
    abel
  · intro c u v
    simp only [h, (hΓ u u v v c).2.1, map_smul, smul_apply, DomainConnection.partialDeriv,
      Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · intro u v v'
    simp only [h, (hΓ u u v v' 0).2.2.1, map_add, DomainConnection.partialDeriv, Ring.lie_def,
      add_mul, mul_add, mul_sub, sub_mul]
    abel
  · intro c u v
    simp only [h, (hΓ u u v v c).2.2.2, map_smul, DomainConnection.partialDeriv, Ring.lie_def,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, mul_sub, sub_mul]

/-- Property: the rough Laplacian can be computed in any basis of the space. -/
theorem roughLaplacian_eq_sum [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (A : DomainConnection G s) {X : E → 𝔸} {x : E}
    (hx : x ∈ s) (hX : ContDiffOn ℝ 2 X s) :
    roughLaplacian g A X x = ∑ i, ∑ j, (Matrix.of fun i j => g x (b i) (b j))⁻¹ i j •
      secondCovariantDerivative g A X x (b i) (b j) := by
  obtain ⟨B, hB⟩ := exists_linear_secondCovariantDerivative g A hx hX
  simp only [roughLaplacian, hB]
  exact sum_inv_gram_smul_eq (finBasis ℝ E) b
    ((ContinuousLinearMap.coeLM ℝ).comp (g x).toLinearMap) B

/-- Property: the rough Laplacian is the sum of the second covariant derivatives along the vectors
of an orthonormal basis. -/
theorem roughLaplacian_eq_sum_orthonormal [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℝ E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (A : DomainConnection G s)
    {X : E → 𝔸} {x : E} (hx : x ∈ s) (hX : ContDiffOn ℝ 2 X s)
    (he : ∀ i j, g x (e i) (e j) = if i = j then 1 else 0) :
    roughLaplacian g A X x = ∑ i, secondCovariantDerivative g A X x (e i) (e i) := by
  obtain ⟨B, hB⟩ := exists_linear_secondCovariantDerivative g A hx hX
  simp only [roughLaplacian, hB]
  exact sum_inv_gram_smul_orthonormal (finBasis ℝ E) e
    ((ContinuousLinearMap.coeLM ℝ).comp (g x).toLinearMap) B he

end General

/-- Property: for functions with real values the rough Laplacian of any connection is the
Laplace–Beltrami operator. -/
theorem roughLaplacian_real {n : ℕ} {G : Submonoid ℝ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (A : DomainConnection G (univ : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    roughLaplacian g A f x = Riemannian.laplacian g f x := by
  have hD : ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : _ → ℝ),
      covariantDerivative A v h = fun y => fderiv ℝ h y (v y) := fun v h => funext fun y => by
    rw [covariantDerivative, fderivWithin_univ, Ring.lie_def, mul_comm, sub_self, add_zero]
  have hs : ∀ u v, secondCovariantDerivative g A f x u v = Riemannian.hessian g f x u v := by
    intro u v
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    simp only [secondCovariantDerivative, hD, Riemannian.hessian]
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  rw [roughLaplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ).toBasis g A (mem_univ x)
    hf.contDiffOn]
  simp [hs, Riemannian.laplacian]

/-- Property: for functions with real values it is also the rough Laplacian of tensor fields, which
for the degree zero are functions. -/
theorem roughLaplacian_real_eq_tensor {n : ℕ} {G : Submonoid ℝ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (A : DomainConnection G (univ : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n))
    (I : Fin 0 → Fin n) :
    roughLaplacian g A f x = Riemannian.roughLaplacian (_root_.Riemannian.christoffel g)
      (Riemannian.inverseMetric g) (fun _ => f) I x :=
  (roughLaplacian_real g A hf x).trans
    (Riemannian.RoughLaplacianSanity.roughLaplacian_function hf.contDiffAt I).symm

/-- Value: in hyperbolic space with the metric `dr² + e^{2r} (dμ² + dλ²)` the second covariant
derivative of the function `r` along `∂_μ` is `1` at the origin. -/
theorem secondCovariantDerivative_hyperbolic {G : Submonoid ℝ}
    (A : DomainConnection G (univ : Set (EuclideanSpace ℝ (Fin 3)))) :
    secondCovariantDerivative (Riemannian.warpedMetric Real.exp Real.exp) A (fun y => y 0)
      !₂[0, 0, 0] !₂[0, 1, 0] !₂[0, 1, 0] = 1 := by
  have hd : ∀ y, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0) y = EuclideanSpace.proj 0 :=
    fun y => (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  have hD : ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      covariantDerivative A v (fun y => y 0) = fun y => v y 0 := fun v => funext fun y => by
    rw [covariantDerivative, fderivWithin_univ, Ring.lie_def, mul_comm, sub_self, add_zero, hd]
    rfl
  have h0 : covariantDerivative A (fun _ => !₂[0, 1, 0]) (fun _ => (0 : ℝ)) !₂[0, 0, 0] = 0 := by
    simp [covariantDerivative, Ring.lie_def]
  have hΓ := Riemannian.christoffel_warpedMetric_exp.2.2.2.1
  simp only [secondCovariantDerivative, hD, hΓ]
  simpa using h0

/-- Value: on the line with the metric `c dx²` the rough Laplacian of `x²` is `2 / c`. -/
theorem roughLaplacian_line {G : Submonoid ℝ} (A : DomainConnection G (univ : Set ℝ)) {c : ℝ}
    (hc : 0 < c) :
    roughLaplacian (fun _ => c • ContinuousLinearMap.mul ℝ ℝ) A (fun y => y ^ 2) 0 = 2 / c := by
  have hG : (Matrix.of fun i j : Unit => (c • ContinuousLinearMap.mul ℝ ℝ)
      (Basis.singleton Unit ℝ i) (Basis.singleton Unit ℝ j))⁻¹ = Matrix.of fun _ _ => c⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp [Matrix.mul_apply, hc.ne']
  have hD : ∀ (v : ℝ → ℝ) (f : ℝ → ℝ), covariantDerivative A v f = fun y => fderiv ℝ f y (v y) :=
    fun v f => funext fun y => by
      rw [covariantDerivative, fderivWithin_univ, Ring.lie_def, mul_comm, sub_self, add_zero]
  rw [roughLaplacian_eq_sum (X := fun y => y ^ 2) (Basis.singleton Unit ℝ) _ A (mem_univ 0)
    (contDiff_id.pow 2).contDiffOn, hG]
  simp [secondCovariantDerivative, Riemannian.christoffel_const, hD, div_eq_inv_mul]

section Values

open scoped Matrix.Norms.L2Operator

/-- Value: for the metric `dx² + dy²` on the plane the second covariant derivative is the iterated
one, the second vector being that of the inner derivative. -/
theorem secondCovariantDerivative_plane :
    secondCovariantDerivative (fun _ => ∑ i : Fin 2, (ContinuousLinearMap.proj i).smulRight
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)) planeConnection
        (fun _ => !![0, 1; 0, 0]) 0 (Pi.single 0 1) (Pi.single 1 1) = !![0, 2; 0, 0] := by
  have h2 : covariantDerivative planeConnection (fun _ => 0) (fun _ => !![0, 1; 0, 0]) 0 = 0 := by
    simp [covariantDerivative, Ring.lie_def]
  simp only [secondCovariantDerivative, Riemannian.christoffel_const, h2, sub_zero]
  exact iteratedCovariantDerivative_plane.1

/-- Value: for the metric `4 (dx² + dy²)` on the plane and the connection with the components
`(0 1; 0 0)` and `(0 0; 1 0)`, which is not flat. -/
theorem roughLaplacian_plane :
    roughLaplacian (fun _ => (4 : ℝ) • ∑ i : Fin 2, (ContinuousLinearMap.proj i).smulRight
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)) planeConnection
        (fun _ => !![0, 1; 0, 0]) 0 = !![0, 0; -1 / 2, 0] := by
  set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ := fun _ =>
    (4 : ℝ) • ∑ i : Fin 2, (ContinuousLinearMap.proj i).smulRight
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ) with hg
  have hΓ : ∀ y u v, Riemannian.christoffel g y u v = 0 := Riemannian.christoffel_const _
  have h1 : ∀ i, secondCovariantDerivative g planeConnection (fun _ => !![0, 1; 0, 0]) 0
      (Pi.single i 1) (Pi.single i 1) = iteratedCovariantDerivative planeConnection coordinateFrame
        [i, i] (fun _ => !![0, 1; 0, 0]) 0 := fun i => by
    have h2 : covariantDerivative planeConnection (fun _ => 0) (fun _ => !![0, 1; 0, 0]) 0 = 0 := by
      simp [covariantDerivative, Ring.lie_def]
    simp only [secondCovariantDerivative, hΓ, h2, sub_zero]
    rfl
  have hG : (Matrix.of fun i j => g 0 (Pi.basisFun ℝ (Fin 2) i) (Pi.basisFun ℝ (Fin 2) j))⁻¹ =
      (1 / 4 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hg]
  rw [roughLaplacian_eq_sum (Pi.basisFun ℝ (Fin 2)) g planeConnection (mem_univ 0)
    contDiffOn_const, hG]
  simp only [Fin.sum_univ_two, Pi.basisFun_apply, Matrix.smul_apply, Matrix.one_apply, h1]
  rw [planeConnection, iteratedCovariantDerivative_constant, iteratedCovariantDerivative_constant]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

end Values

end Published3.Gauge.RoughLaplacianSanity

end
