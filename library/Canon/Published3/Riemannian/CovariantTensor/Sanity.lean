/-
Tests for the covariant derivative of tensor fields in coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.CovariantDerivative
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Riemannian.Curvature
import Canon.Riemannian.Witnesses

/-!
# Tests for covariant derivatives

* The product rule on vector fields, by which the covariant derivative of a tensor field is usually
  defined; the formulas for functions, one-forms and two-tensors.
* The metric is parallel. In Euclidean space the derivative of `x dy` is `dx ⊗ dy`.
* The second derivative of the function `r`, and the derivative of the form `dr`, in hyperbolic
  space `dr² + e^{2r} (dμ² + dλ²)`.
* The Ricci identity: the commutator of two covariant derivatives of a one-form is its product with
  the curvature tensor.
-/

namespace Published3.Riemannian

open _root_.Riemannian (christoffel curvature IsMetricOn warpedMetric)

section General

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The derivative of the function `S(X₁, …, Xₘ)` in the direction `u`, for a differentiable tensor
field `S` and differentiable vector fields, is `(∇S)(u, X₁, …, Xₘ) + ∑ₛ S(X₁, …, ∇ᵤ Xₛ, …, Xₘ)`,
with `∇ᵤ X = Dᵤ X + Γ(u, X)` the Levi-Civita connection. -/
theorem covariantDerivative_product_rule {S : CovariantTensor n m}
    (hS : ∀ I, DifferentiableAt ℝ (S I) y)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ s, DifferentiableAt ℝ (X s) y) (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => S.toForm z fun s => X s z) y u =
      CovariantTensor.toForm (covariantDerivative g S) y (Fin.cons u fun s => X s y) +
        ∑ s, S.toForm y (Function.update (fun t => X t y) s
          (fderiv ℝ (X s) y u + christoffel g y u (X s y))) :=
  CovariantTensor.fderiv_toForm g hS hX u

/-- The covariant derivative of a function is its differential. -/
theorem covariantDerivative_function (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : Fin n) :
    covariantDerivative g (fun _ : Fin 0 → Fin n => f) ![a] y =
      fderiv ℝ f y (EuclideanSpace.single a 1) := by
  simp [covariantDerivative]

/-- The covariant derivative of a one-form: `∇_a α_j = ∂_a α_j − ∑ₖ Γᵏ_{aj} αₖ`. -/
theorem covariantDerivative_oneForm (α : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (a j : Fin n) :
    covariantDerivative g (fun I : Fin 1 → Fin n => α (I 0)) ![a, j] y =
      fderiv ℝ (α j) y (EuclideanSpace.single a 1) -
        ∑ k, christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single j 1) k * α k y := by
  simp [covariantDerivative, Fin.tail]

/-- The covariant derivative of a two-tensor:
`∇_a S_ij = ∂_a S_ij − ∑ₖ Γᵏ_{ai} S_kj − ∑ₖ Γᵏ_{aj} S_ik`. -/
theorem covariantDerivative_twoTensor (S : CovariantTensor n 2) (a i j : Fin n) :
    covariantDerivative g S ![a, i, j] y =
      fderiv ℝ (S ![i, j]) y (EuclideanSpace.single a 1) -
        (∑ k, christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) k *
            S ![k, j] y +
          ∑ k, christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single j 1) k *
            S ![i, k] y) := by
  have h : Fin.tail ![a, i, j] = ![i, j] := rfl
  have h0 : ∀ k, Function.update ![i, j] 0 k = ![k, j] := fun k => by
    ext s; fin_cases s <;> rfl
  have h1 : ∀ k, Function.update ![i, j] 1 k = ![i, k] := fun k => by
    ext s; fin_cases s <;> rfl
  simp only [covariantDerivative, h, Fin.sum_univ_two, h0, h1]
  rfl

/-- The metric is parallel, where it is differentiable and invertible. -/
theorem covariantDerivative_metric (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    (hd : DifferentiableAt ℝ g y) (I : Fin 3 → Fin n) :
    covariantDerivative g (fun J : Fin 2 → Fin n => fun z =>
      g z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 1) 1)) I y = 0 := by
  have h1 := Riemannian.LeviCivita.fderiv_apply_apply hd (EuclideanSpace.single (I 0) 1)
    (EuclideanSpace.single (I 1) 1) (EuclideanSpace.single (I 2) 1)
  have h2 := Riemannian.LeviCivita.christoffel_compatible hg hy (EuclideanSpace.single (I 0) 1)
    (EuclideanSpace.single (I 1) 1) (EuclideanSpace.single (I 2) 1)
  have h3 := Riemannian.LeviCivita.apply_eq_sum (g y)
    (christoffel g y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1))
    (EuclideanSpace.single (I 2) 1)
  have h4 := Riemannian.LeviCivita.apply_eq_sum (g y)
    (christoffel g y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 2) 1))
    (EuclideanSpace.single (I 1) 1)
  simp only [hg y _ (EuclideanSpace.single (I 1) 1)] at h4
  simp only [covariantDerivative, Fin.tail, Fin.sum_univ_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
    zero_ne_one, Function.update_of_ne]
  rw [h1, h2, h3, h4]
  ring

/-- The Ricci identity for a one-form `α`: `∇_a ∇_b α_c − ∇_b ∇_a α_c = −α(R(∂_a, ∂_b) ∂_c)`. -/
theorem iteratedCovariantDerivative_comm {U : Set (EuclideanSpace ℝ (Fin n))}
    (hg : IsMetricOn g U) (hy : y ∈ U) {α : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ∀ k, ContDiffAt ℝ 2 (α k) y) (a b c : Fin n) :
    iteratedCovariantDerivative g (fun I : Fin 1 → Fin n => α (I 0)) 2 ![a, b, c] y -
        iteratedCovariantDerivative g (fun I : Fin 1 → Fin n => α (I 0)) 2 ![b, a, c] y =
      -∑ l, curvature g y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
        (EuclideanSpace.single c 1) l * α l y := by
  have hD : ∀ b c, covariantDerivative g (fun I : Fin 1 → Fin n => α (I 0)) ![b, c] = fun z =>
      fderiv ℝ (α c) z (EuclideanSpace.single b 1) -
        ∑ k, christoffel g z (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) k * α k z :=
    fun b c => funext fun z => covariantDerivative_oneForm α b c
  have hα1 : ∀ k, DifferentiableAt ℝ (α k) y := fun k => (hα k).differentiableAt (by simp)
  have hα2 : ∀ k, DifferentiableAt ℝ (fderiv ℝ (α k)) y := fun k =>
    ((hα k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd : ∀ a b c, fderiv ℝ (covariantDerivative g (fun I : Fin 1 → Fin n => α (I 0)) ![b, c]) y
      (EuclideanSpace.single a 1) =
      fderiv ℝ (fderiv ℝ (α c)) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        ∑ k, (christoffel g y (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) k *
          fderiv ℝ (α k) y (EuclideanSpace.single a 1) + α k y *
          fderiv ℝ (fun z => christoffel g z (EuclideanSpace.single b 1)
            (EuclideanSpace.single c 1)) y (EuclideanSpace.single a 1) k) := by
    intro a b c
    have hk : ∀ k, HasFDerivAt (fun z => christoffel g z (EuclideanSpace.single b 1)
        (EuclideanSpace.single c 1) k) _ y := fun k =>
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y
        (CovariantTensor.differentiableAt_christoffel hg hy _ _).hasFDerivAt
    rw [hD]
    have h := ((hα2 c).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single b 1) y)).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hk k).mul (hα1 k).hasFDerivAt)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single a 1))
      h.fderiv).trans ?_
    simp
  have hR : ∀ a b c l, curvature g y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
      (EuclideanSpace.single c 1) l =
      fderiv ℝ (fun z => christoffel g z (EuclideanSpace.single b 1)
          (EuclideanSpace.single c 1)) y (EuclideanSpace.single a 1) l -
        fderiv ℝ (fun z => christoffel g z (EuclideanSpace.single a 1)
          (EuclideanSpace.single c 1)) y (EuclideanSpace.single b 1) l +
        ∑ k, christoffel g y (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) k *
          christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single k 1) l -
        ∑ k, christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single c 1) k *
          christoffel g y (EuclideanSpace.single b 1) (EuclideanSpace.single k 1) l := by
    intro a b c l
    rw [← CovariantTensor.christoffel_right_sum, ← CovariantTensor.christoffel_right_sum]
    rfl
  have hs : ∀ a b, fderiv ℝ (fderiv ℝ (α c)) y (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) =
      fderiv ℝ (fderiv ℝ (α c)) y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) :=
    fun a b => (hα c).isSymmSndFDerivAt (by simp) _ _
  change covariantDerivative g (covariantDerivative g fun I : Fin 1 → Fin n => α (I 0)) ![a, b, c] y -
    covariantDerivative g (covariantDerivative g fun I : Fin 1 → Fin n => α (I 0)) ![b, a, c] y = _
  rw [covariantDerivative_twoTensor, covariantDerivative_twoTensor, hd, hd, hs b a]
  simp only [hR, hD, Riemannian.christoffel_comm hg.symm y (EuclideanSpace.single b 1)
    (EuclideanSpace.single a 1), mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul,
    add_mul, Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ a b, ∑ x, ∑ k, christoffel g y (EuclideanSpace.single a 1)
      (EuclideanSpace.single c 1) k * christoffel g y (EuclideanSpace.single b 1)
      (EuclideanSpace.single k 1) x * α x y = ∑ k, ∑ x, christoffel g y (EuclideanSpace.single a 1)
      (EuclideanSpace.single c 1) k * (christoffel g y (EuclideanSpace.single b 1)
      (EuclideanSpace.single k 1) x * α x y) := fun a b => by
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [e1, e1]
  simp only [mul_comm (α _ y)]
  ring

end General

section Examples

/-- In the Euclidean plane the covariant derivative of `x dy` in the direction `∂_x` is `dy`. -/
theorem covariantDerivative_flat (y : EuclideanSpace ℝ (Fin 2)) :
    covariantDerivative (fun _ => innerSL ℝ)
      (fun (I : Fin 1 → Fin 2) z => if I 0 = 1 then z 0 else 0) ![0, 1] y = 1 := by
  have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  simp [covariantDerivative, Fin.tail, Riemannian.Constant.christoffel_eq_zero, h.fderiv]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the covariant derivative of `dr` has the
component `e^{2r}` for the indices `μ`, `μ`. -/
theorem covariantDerivative_hyperbolic_dr (y : EuclideanSpace ℝ (Fin 3)) :
    covariantDerivative (warpedMetric Real.exp Real.exp)
      (fun (I : Fin 1 → Fin 3) _ => if I 0 = 0 then 1 else 0) ![1, 1] y = Real.exp (y 0) ^ 2 := by
  simp [covariantDerivative, Fin.tail, Riemannian.Warped.christoffel_eq
    Real.differentiableAt_exp Real.differentiableAt_exp (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    Riemannian.warpedChristoffel, sq]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the second covariant derivative of the function
`r` in the direction `∂_μ` is `e^{2r}`. -/
theorem iteratedCovariantDerivative_hyperbolic_r (y : EuclideanSpace ℝ (Fin 3)) :
    iteratedCovariantDerivative (warpedMetric Real.exp Real.exp)
      (fun (_ : Fin 0 → Fin 3) z => z 0) 2 ![1, 1] y = Real.exp (y 0) ^ 2 := by
  have h : ∀ z, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z := fun z =>
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : iteratedCovariantDerivative (warpedMetric Real.exp Real.exp)
      (fun (_ : Fin 0 → Fin 3) z => z 0) 1 = fun I _ => if I 0 = 0 then 1 else 0 := by
    funext I z
    simp [iteratedCovariantDerivative, covariantDerivative, (h z).fderiv, eq_comm]
  exact (congrArg (fun S => covariantDerivative (warpedMetric Real.exp Real.exp) S ![1, 1] y)
    h1).trans (covariantDerivative_hyperbolic_dr y)

end Examples

end Published3.Riemannian
