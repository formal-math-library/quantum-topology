/-
Tests for the Hilbert tensor product.
-/
import Canon.VonNeumann.HilbertTensor
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for the Hilbert tensor product

* On pure tensors the inner product is multiplicative, the pure tensors are total, and the space
  is complete. These three properties fix it up to a unitary.
* Orthonormal bases of the factors give one of the product, and `ℓ²(ι) ⊗ ℓ²(κ)` is `ℓ²(ι × κ)`.
* `ℂ² ⊗ ℂ³` has dimension six, and `e₀ ⊗ e₀ + e₁ ⊗ e₁` is no pure tensor.
-/

noncomputable section

namespace VonNeumannAlgebra.HilbertTensorTests

open scoped InnerProductSpace TensorProduct

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The inner product of pure tensors is the product of the inner products. -/
theorem inner_pure (x x' : H) (y y' : K) :
    ⟪tensorVector x y, tensorVector x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ :=
  HilbertTensor.inner_tensorVector x x' y y'

/-- The pure tensors are total. -/
theorem dense_span_pure : Dense (Submodule.span ℂ
    (Set.range fun p : H × K => tensorVector p.1 p.2) : Set (HilbertTensor H K)) :=
  HilbertTensor.dense_span

/-- The tensor product is complete, also for factors that are not. -/
theorem completeSpace_hilbertTensor (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] : CompleteSpace (HilbertTensor H K) :=
  inferInstance

/-- Every Hilbert space with a bilinear map from the factors that multiplies inner products and has
total image is the tensor product, by a unitary matching the pure tensors. -/
theorem exists_unitary [CompleteSpace L] (f : H →ₗ[ℂ] K →ₗ[ℂ] L)
    (hf : ∀ x x' y y', ⟪f x y, f x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range fun p : H × K => f p.1 p.2) : Set L)) :
    ∃ e : HilbertTensor H K ≃ₗᵢ[ℂ] L, ∀ x y, e (tensorVector x y) = f x y :=
  HilbertTensor.exists_isometryEquiv f hf hd

/-- Orthonormal bases `b` of `H` and `c` of `K` give the orthonormal basis `b i ⊗ c j` of the tensor
product. -/
theorem exists_hilbertBasis {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ K) :
    ∃ d : HilbertBasis (ι × κ) ℂ (HilbertTensor H K),
      ∀ i j, d (i, j) = tensorVector (b i) (c j) := by
  classical
  have ho : Orthonormal ℂ fun p : ι × κ => tensorVector (b p.1) (c p.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [inner_pure, orthonormal_iff_ite.1 b.orthonormal, orthonormal_iff_ite.1 c.orthonormal]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  have hd := HilbertTensor.dense_span_of_dense (H := H) (K := K) (s := Set.range b)
    (t := Set.range c) (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span)
    (Submodule.dense_iff_topologicalClosure_eq_top.2 c.dense_span)
  have hr : Set.image2 tensorVector (Set.range b) (Set.range c) =
      Set.range fun p : ι × κ => tensorVector (b p.1) (c p.2) := by
    rw [Set.image2_range]
  refine ⟨HilbertBasis.mk ho ?_, fun i j => congrFun (HilbertBasis.coe_mk ho _) (i, j)⟩
  rw [← hr, Submodule.dense_iff_topologicalClosure_eq_top.1 hd]

/-- A real example: `ℓ²(ι) ⊗ ℓ²(κ)` is `ℓ²(ι × κ)`, with `δ_i ⊗ δ_j` the sequence `δ_(i, j)`. -/
theorem exists_unitary_lp (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    ∃ e : HilbertTensor (lp (fun _ : ι => ℂ) 2) (lp (fun _ : κ => ℂ) 2) ≃ₗᵢ[ℂ]
        lp (fun _ : ι × κ => ℂ) 2,
      ∀ i j, e (tensorVector (lp.single 2 i (1 : ℂ)) (lp.single 2 j (1 : ℂ))) =
        lp.single 2 (i, j) (1 : ℂ) := by
  let b : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  let c : HilbertBasis κ ℂ (lp (fun _ : κ => ℂ) 2) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  obtain ⟨d, hd⟩ := exists_hilbertBasis b c
  refine ⟨d.repr, fun i j => ?_⟩
  have hb : b i = lp.single 2 i (1 : ℂ) := b.repr_self i
  have hc : c j = lp.single 2 j (1 : ℂ) := c.repr_self j
  rw [← hb, ← hc, ← hd i j, d.repr_self]

/-- A scalar passes from one factor to the other. -/
theorem tensorVector_smul_comm (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (x : H) (y : K) :
    tensorVector ((2 : ℂ) • x) y = tensorVector x ((2 : ℂ) • y) := by
  unfold tensorVector
  rw [TensorProduct.smul_tmul]

/-- Of two lines the tensor product is a line: every element is a pure tensor. -/
theorem exists_eq_pure_line (z : HilbertTensor ℂ ℂ) : ∃ x y : ℂ, z = tensorVector x y := by
  have := FiniteDimensional.complete ℂ (ℂ ⊗[ℂ] ℂ)
  obtain ⟨t, rfl⟩ := (UniformSpace.Completion.toComplₗᵢ :
    ℂ ⊗[ℂ] ℂ →ₗᵢ[ℂ] _).isometry.isClosedEmbedding.isClosed_range.closure_eq ▸
      UniformSpace.Completion.denseRange_coe z
  refine ⟨TensorProduct.lid ℂ ℂ t, 1, congrArg _ ((TensorProduct.lid ℂ ℂ).injective ?_)⟩
  simp

/-- If every element of the product with a line is pure, the factor is complete. -/
theorem completeSpace_of_forall_pure {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : ∀ z : HilbertTensor E ℂ, ∃ x c, z = tensorVector x c) : CompleteSpace E := by
  have hs : Function.Surjective (UniformSpace.Completion.toComplₗᵢ :
      E ⊗[ℂ] ℂ →ₗᵢ[ℂ] _) := fun z => by
    obtain ⟨x, c, rfl⟩ := h z
    exact ⟨x ⊗ₜ[ℂ] c, rfl⟩
  let e := (LinearIsometryEquiv.ofSurjective (UniformSpace.Completion.toComplₗᵢ :
      E ⊗[ℂ] ℂ →ₗᵢ[ℂ] _) hs).symm.trans
    ((TensorProduct.commIsometry ℂ E ℂ).trans (TensorProduct.lidIsometry ℂ E))
  exact (completeSpace_congr (e := e.toLinearEquiv.toEquiv) e.isometry.isUniformEmbedding).1
    inferInstance

/-- The finitely supported square summable sequences. -/
def finiteSequences : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) where
  carrier := {f | (Function.support (f : ℕ → ℂ)).Finite}
  zero_mem' := by simp [Function.support]
  add_mem' ha hb := (ha.union hb).subset (Function.support_add _ _)
  smul_mem' c a ha := ha.subset (by intro i; simp +contextual)

/-- The space is completed: for an incomplete factor, here the finitely supported sequences, the
tensor product with a line has elements that are no pure tensors. -/
theorem exists_ne_pure :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (z : HilbertTensor H ℂ),
      ∀ (x : H) (c : ℂ), z ≠ tensorVector x c := by
  refine ⟨finiteSequences, inferInstance, inferInstance, ?_⟩
  by_contra! h
  have : CompleteSpace finiteSequences := completeSpace_of_forall_pure h
  have hc : IsClosed (finiteSequences : Set (lp (fun _ : ℕ => ℂ) 2)) :=
    (completeSpace_coe_iff_isComplete.1 this).isClosed
  let f : lp (fun _ : ℕ => ℂ) 2 := ⟨fun n => (1/2 : ℂ) ^ n, by
    refine memℓp_gen ?_
    simpa [← pow_mul, mul_comm] using summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/2)^2)
      (by norm_num)⟩
  have hf : f ∈ (finiteSequences : Set (lp (fun _ : ℕ => ℂ) 2)) := by
    refine hc.mem_of_tendsto (lp.hasSum_single (by norm_num) f)
      (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun i _ => (Set.finite_singleton i).subset (by
      intro j; simp +contextual [lp.coeFn_single, Pi.single_apply])
  exact Set.infinite_univ (α := ℕ) (hf.subset fun n _ => by simp [f])

/-- A real example: `ℂ² ⊗ ℂ³` has dimension six, not five as the direct sum has. -/
theorem finrank_tensor_fin :
    Module.finrank ℂ (HilbertTensor (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 3))) = 6 := by
  have := FiniteDimensional.complete ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 3))
  set c := (UniformSpace.Completion.toComplₗᵢ :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] _)
  have hc : Function.Surjective c := fun z =>
    (c.isometry.isClosedEmbedding.isClosed_range.closure_eq ▸
      UniformSpace.Completion.denseRange_coe z : z ∈ Set.range c)
  rw [← (LinearIsometryEquiv.ofSurjective c hc).toLinearEquiv.finrank_eq,
    Module.finrank_tensorProduct]
  simp

/-- A sum of two pure tensors that is no pure tensor. -/
theorem add_not_pure (x y : EuclideanSpace ℂ (Fin 2)) :
    tensorVector x y ≠
      tensorVector (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (EuclideanSpace.single (0 : Fin 2) 1) +
        tensorVector (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
          (EuclideanSpace.single (1 : Fin 2) 1) := by
  intro h
  have k : ∀ i j : Fin 2, x i * y j = if i = j then 1 else 0 := fun i j => by
    have := congrArg (fun z => ⟪tensorVector (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.single j (1 : ℂ)), z⟫_ℂ) h
    simp only [inner_add_right, inner_pure, EuclideanSpace.inner_single_left, map_one, one_mul]
      at this
    rw [this]
    fin_cases i <;> fin_cases j <;> simp
  have h00 := k 0 0
  have h11 := k 1 1
  have h01 := k 0 1
  simp at h00 h11 h01
  rcases h01 with h01 | h01 <;> simp [h01] at h00 h11

end VonNeumannAlgebra.HilbertTensorTests

end
