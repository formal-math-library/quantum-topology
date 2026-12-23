/-
Tests for the rough Laplacian of covariant tensor fields.
-/
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.CovariantTensor.Sanity
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.RoughLaplacian
import Canon.Riemannian.Witnesses

/-!
# Tests for the rough Laplacian

* On functions it is the Laplacian `Published3.Riemannian.laplacian`.
* For the Euclidean metric it is the sum of the second partial derivatives of each component.
* For constant coefficients `H^ab` the function `x y` has the rough Laplacian `H¹² + H²¹`.
* On the line with the symbol `Γ = 1` the rough Laplacian of `dx` is `2 dx`.
* The metric is parallel, so its rough Laplacian vanishes.
* In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the rough Laplacian of the one-form `dr`, whose
  components are constant, is `-2 dr`.
-/

namespace Published3.Riemannian.RoughLaplacianSanity

open _root_.Riemannian
open scoped Topology

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- On functions the rough Laplacian is the Laplacian. -/
theorem roughLaplacian_function {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffAt ℝ 2 f y)
    (I : Fin 0 → Fin n) :
    roughLaplacian (christoffel g) (inverseMetric g) (fun _ => f) I y = laplacian g f y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : connectionDerivative (christoffel g) (fun _ : Fin 0 → Fin n => f) =
      fun J z => fderiv ℝ f z (EuclideanSpace.single (J 0) 1) := by
    funext J z
    simp [connectionDerivative]
  have h2 : ∀ a b, connectionDerivative (christoffel g)
      (fun J z => fderiv ℝ f z (EuclideanSpace.single (J 0) 1)) (Fin.cons a (Fin.cons b I)) y =
        hessian g f y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have h3 : fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single b 1)) y
        (EuclideanSpace.single a 1) =
        fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have h4 : ∀ v, fderiv ℝ f y v = ∑ k, v k * fderiv ℝ f y (EuclideanSpace.single k 1) :=
      fun v => by
        conv_lhs => rw [← LeviCivita.sum_smul_single v]
        simp [map_sum]
    rw [hessian, h4 (christoffel g y _ _), ← h3]
    simp [connectionDerivative]
  simp only [roughLaplacian, h1, h2]
  rfl

/-- For the Euclidean metric the rough Laplacian is the sum of the second partial derivatives of
each component. -/
theorem roughLaplacian_euclidean (S : CovariantTensor n m) (I : Fin m → Fin n) :
    roughLaplacian (christoffel fun _ => innerSL ℝ) (inverseMetric fun _ => innerSL ℝ) S I y =
      ∑ a, fderiv ℝ (fun z => fderiv ℝ (S I) z (EuclideanSpace.single a 1)) y
        (EuclideanSpace.single a 1) := by
  have h : ∀ {m : ℕ} (S : CovariantTensor n m), connectionDerivative
      (christoffel fun _ => innerSL ℝ) S =
      fun J z => fderiv ℝ (S (Fin.tail J)) z (EuclideanSpace.single (J 0) 1) := fun S => by
    funext J z
    simp [connectionDerivative, Constant.christoffel_eq_zero]
  simp [roughLaplacian, h, inverseMetric_innerSL, Matrix.one_apply]

/-- For constant coefficients `H^ab` in the plane the function `x y` has the rough Laplacian
`H¹² + H²¹`. -/
theorem roughLaplacian_plane_mul (H : Matrix (Fin 2) (Fin 2) ℝ) (I : Fin 0 → Fin 2)
    (y : EuclideanSpace ℝ (Fin 2)) :
    roughLaplacian (fun _ _ _ => 0) (fun _ => H) (fun _ z => z 0 * z 1) I y = H 0 1 + H 1 0 := by
  have h0 : ∀ (i : Fin 2) z, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := fun i z =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : connectionDerivative (fun _ _ _ => 0)
      (fun (_ : Fin 0 → Fin 2) (z : EuclideanSpace ℝ (Fin 2)) => z 0 * z 1) =
      fun J z => if J 0 = 0 then z 1 else z 0 := by
    funext J z
    have h2 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => w 0 * w 1) z = _ :=
      ((h0 0 z).mul (h0 1 z)).fderiv
    generalize hj : J 0 = j
    fin_cases j <;> simp [connectionDerivative, h2, hj]
  have h3 : ∀ (b : Fin 2) v, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) =>
      if b = 0 then z 1 else z 0) y v = if b = 0 then v 1 else v 0 := fun b v => by
    fin_cases b <;> simp [(h0 _ y).fderiv]
  simp [roughLaplacian, h1, connectionDerivative, h3, Fin.sum_univ_two]

/-- On the line with the connection `∇_u w = D_u w + u w` the rough Laplacian of `dx` is `2 dx`. -/
theorem roughLaplacian_line (y : EuclideanSpace ℝ (Fin 1)) :
    roughLaplacian (fun _ u v => u 0 • v) (fun _ => 1) (fun (_ : Fin 1 → Fin 1) _ => 1) ![0] y =
      2 := by
  have h1 : connectionDerivative (fun _ u v => u 0 • v)
      (fun (_ : Fin 1 → Fin 1) (_ : EuclideanSpace ℝ (Fin 1)) => 1) = fun _ _ => -1 := by
    funext J z
    simp [connectionDerivative, Subsingleton.elim _ (0 : Fin 1)]
  simp [roughLaplacian, h1, connectionDerivative, Fin.fin_one_eq_zero]

/-- The rough Laplacian of the metric vanishes. -/
theorem roughLaplacian_metric {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U)
    (hy : y ∈ U) (I : Fin 2 → Fin n) :
    roughLaplacian (christoffel g) (inverseMetric g)
      (fun J z => g z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 1) 1)) I y = 0 := by
  set T := connectionDerivative (christoffel g) fun J : Fin 2 → Fin n => fun z =>
    g z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 1) 1) with hT
  have h : ∀ J, T J =ᶠ[𝓝 y] fun _ => 0 := fun J =>
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz =>
      covariantDerivative_metric hg.symm (hg.isInvertible hz)
        ((hg.contDiffAt hz).differentiableAt (by simp)) J
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [← hT, connectionDerivative, (h _).fderiv_eq]
  simp [(h _).self_of_nhds]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the rough Laplacian of `dr` is `-2 dr`. -/
theorem roughLaplacian_hyperbolic_dr (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    roughLaplacian (christoffel (warpedMetric Real.exp Real.exp))
      (inverseMetric (warpedMetric Real.exp Real.exp))
      (fun (I : Fin 1 → Fin 3) _ => if I 0 = 0 then 1 else 0) ![i] y = if i = 0 then -2 else 0 := by
  let c : Fin 3 → Fin 3 → ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 1]
  have hΓ : ∀ z u v, christoffel (warpedMetric Real.exp Real.exp) z u v =
      warpedChristoffel Real.exp Real.exp z u v := fun z u v =>
    Riemannian.Warped.christoffel_eq Real.differentiableAt_exp Real.differentiableAt_exp
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) u v
  have hT : connectionDerivative (christoffel (warpedMetric Real.exp Real.exp))
      (fun (I : Fin 1 → Fin 3) _ => if I 0 = 0 then 1 else 0) =
      fun I z => c (I 0) (I 1) * Real.exp (z 0) ^ 2 := by
    funext I z
    simp only [connectionDerivative, hΓ]
    generalize hi : I 0 = i0
    generalize hj : I 1 = i1
    have hj' : Fin.tail I 0 = i1 := hj
    fin_cases i0 <;> fin_cases i1 <;>
      simp [hj', warpedChristoffel, c, Fin.sum_univ_three, sq]
  have hd : ∀ (k : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => k * Real.exp (z 0) ^ 2) y v =
        k * (2 * Real.exp (y 0) ^ 2 * v 0) := fun k v => by
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    rw [((h0.exp.pow 2).const_mul k).fderiv]
    simp
    exact Or.inl (by ring)
  have h2 : ∀ (T : CovariantTensor 3 2) (a b : Fin 3),
      connectionDerivative (christoffel (warpedMetric Real.exp Real.exp)) T
        (Fin.cons a (Fin.cons b ![i])) y = _ := fun T a b => covariantDerivative_twoTensor T a b i
  simp only [roughLaplacian, hT, h2, hΓ, hd, Matrix.cons_val_zero, Matrix.cons_val_one,
    inverseMetric_warpedMetric (Real.exp_ne_zero (y 0)) (Real.exp_ne_zero (y 0))]
  have he := Real.exp_ne_zero (y 0)
  fin_cases i <;> simp [Fin.sum_univ_three, warpedChristoffel, c, Matrix.diagonal_apply]
  field_simp
  norm_num

end Published3.Riemannian.RoughLaplacianSanity
