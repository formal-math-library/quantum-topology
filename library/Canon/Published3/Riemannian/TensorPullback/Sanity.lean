/-
Tests for the pull-back of covariant tensors in local coordinates.
-/
import Canon.Published3.Riemannian.TensorPullback
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Tests for the pull-back of covariant tensors

* On vectors: `(τ^*S)(v₁, …, vₘ) = S(dτ v₁, …, dτ vₘ)`.
* The pull-back by the identity is the tensor itself, and the pull-back by a composite is the
  composite of the pull-backs.
* The pull-back of a function is its composite with the map, and that of the differential of a
  function is the differential of the composite.
* In polar coordinates the Euclidean metric of the plane is `dr² + r² dθ²`, and the tensor
  `dx ⊗ dy`, which is not symmetric, has the `(r, θ)`-component `r cos² θ` and the
  `(θ, r)`-component `-r sin² θ`.
-/

namespace Published3.Riemannian.TensorPullbackSanity

variable {n p q m : ℕ} {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
  {y : EuclideanSpace ℝ (Fin n)}

/-- A vector of `ℝⁿ` is the sum of its coordinates times the standard basis vectors. -/
theorem sum_coord_smul_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

/-- On vectors, the pull-back is `(τ^*S)(v₁, …, vₘ) = S(dτ v₁, …, dτ vₘ)`. -/
theorem sum_tensorPullback (S : CovariantTensor p m) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∑ I : Fin m → Fin n, tensorPullback τ S I y * ∏ s, v s (I s) =
      ∑ J : Fin m → Fin p, S J (τ y) * ∏ s, fderiv ℝ τ y (v s) (J s) := by
  have h : ∀ (J : Fin m → Fin p) (s : Fin m), fderiv ℝ τ y (v s) (J s) =
      ∑ i : Fin n, fderiv ℝ τ y (EuclideanSpace.single i 1) (J s) * v s i := fun J s => by
    conv_lhs => rw [← sum_coord_smul_single (v s)]
    simp [map_sum, mul_comm]
  simp_rw [tensorPullback, Finset.sum_mul, h, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The pull-back by the identity changes nothing. -/
theorem tensorPullback_id (S : CovariantTensor n m) : tensorPullback id S = S := by
  funext I y
  rw [tensorPullback, Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ s), mul_zero]
    simp [hs]
  · simp

/-- The pull-back by a composite `σ ∘ τ` is the pull-back by `τ` of the pull-back by `σ`. -/
theorem tensorPullback_comp {σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hσ : DifferentiableAt ℝ σ (τ y)) (hτ : DifferentiableAt ℝ τ y) (S : CovariantTensor q m)
    (I : Fin m → Fin n) :
    tensorPullback (σ ∘ τ) S I y = tensorPullback τ (tensorPullback σ S) I y := by
  have h := sum_tensorPullback (τ := σ) (y := τ y) S
    fun s => fderiv ℝ τ y (EuclideanSpace.single (I s) 1)
  have hc : ∀ v, fderiv ℝ (σ ∘ τ) y v = fderiv ℝ σ (τ y) (fderiv ℝ τ y v) := fun v => by
    rw [fderiv_comp y hσ hτ, ContinuousLinearMap.comp_apply]
  unfold tensorPullback at h ⊢
  simp only [hc, Function.comp_apply]
  exact h.symm

/-- The pull-back of a function is its composite with the map. -/
theorem tensorPullback_function (f : EuclideanSpace ℝ (Fin p) → ℝ) (I : Fin 0 → Fin n) :
    tensorPullback τ (fun _ => f) I = f ∘ τ := by
  funext y
  simp [tensorPullback]

/-- The pull-back of the differential of a function is the differential of its composite with
the map. -/
theorem tensorPullback_differential {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : DifferentiableAt ℝ f (τ y)) (hτ : DifferentiableAt ℝ τ y) (i : Fin n) :
    tensorPullback τ (fun J z => fderiv ℝ f z (EuclideanSpace.single (J 0) 1)) ![i] y =
      fderiv ℝ (f ∘ τ) y (EuclideanSpace.single i 1) := by
  rw [fderiv_comp y hf hτ, ContinuousLinearMap.comp_apply,
    ← sum_coord_smul_single (fderiv ℝ τ y (EuclideanSpace.single i 1)), tensorPullback,
    ← (Equiv.funUnique (Fin 1) (Fin p)).symm.sum_comp]
  simp [map_sum, mul_comm]

/-- The polar coordinates `(r, θ) ↦ (r cos θ, r sin θ)` of the plane. -/
noncomputable def polar (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 0 * Real.cos (z 1), z 0 * Real.sin (z 1)]

/-- The derivative of the polar coordinates. -/
theorem fderiv_polar (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ polar z v = !₂[v 0 * Real.cos (z 1) - z 0 * Real.sin (z 1) * v 1,
      v 0 * Real.sin (z 1) + z 0 * Real.cos (z 1) * v 1] := by
  have h0 : ∀ i : Fin 2, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) z := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd : DifferentiableAt ℝ polar z := differentiableAt_euclidean.2 fun i => by
    fin_cases i
    · exact (h0 0).differentiableAt.mul ((h0 1).differentiableAt.cos)
    · exact (h0 0).differentiableAt.mul ((h0 1).differentiableAt.sin)
  have h1 := fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hd.hasFDerivAt)
  ext i
  fin_cases i
  · have := congrArg (· v) ((h1 0).unique ((h0 0).mul (h0 1).cos))
    simp at this
    simp [this]
    ring
  · have := congrArg (· v) ((h1 1).unique ((h0 0).mul (h0 1).sin))
    simp at this
    simp [this]
    ring

/-- A sum over the pairs of indices of the plane has four terms. -/
theorem sum_pairs (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ J, F J = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, add_assoc]

/-- In polar coordinates the Euclidean metric of the plane is `dr² + r² dθ²`. -/
theorem tensorPullback_polar_metric (z : EuclideanSpace ℝ (Fin 2)) :
    tensorPullback polar (fun J _ => if J 0 = J 1 then 1 else 0) ![0, 0] z = 1 ∧
      tensorPullback polar (fun J _ => if J 0 = J 1 then 1 else 0) ![0, 1] z = 0 ∧
      tensorPullback polar (fun J _ => if J 0 = J 1 then 1 else 0) ![1, 1] z = z 0 ^ 2 := by
  simp only [tensorPullback, sum_pairs, Fin.prod_univ_two, fderiv_polar]
  simp
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq (z 1)]
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq (z 1)]

/-- In polar coordinates the tensor `dx ⊗ dy` has the `(r, θ)`-component `r cos² θ` and the
`(θ, r)`-component `-r sin² θ`. -/
theorem tensorPullback_polar_dx_dy (z : EuclideanSpace ℝ (Fin 2)) :
    tensorPullback polar (fun J _ => if J = ![0, 1] then 1 else 0) ![0, 1] z =
        z 0 * Real.cos (z 1) ^ 2 ∧
      tensorPullback polar (fun J _ => if J = ![0, 1] then 1 else 0) ![1, 0] z =
        -(z 0 * Real.sin (z 1) ^ 2) := by
  simp only [tensorPullback, Finset.sum_ite_eq', ite_mul, one_mul, zero_mul, Finset.mem_univ,
    if_true, Fin.prod_univ_two, fderiv_polar]
  constructor
  · simp
    ring
  · simp
    ring

end Published3.Riemannian.TensorPullbackSanity
