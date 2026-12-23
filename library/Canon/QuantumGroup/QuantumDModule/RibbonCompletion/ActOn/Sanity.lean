/-
Tests for the action of a matrix with entries in an algebra on a tensor product.
-/
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion.ActOn
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.CyclicThree

/-!
# The operators of elements of `End W ⊗ X`

A matrix `e` with entries in `X` acts on `W ⊗ M` as a matrix of operators on `M`, and for a
universal R-matrix `R` the element `(π_V ⊗ id) (R₂₁ R)` acts on `V ⊗ M` as the double braiding
`σ_{M,V} σ_{V,M}`, the operator `Y₁` of Jordan.
-/

noncomputable section

namespace Hopf.ActOn.Sanity

universe u v

open TensorProduct

variable {k : Type u} [Field k]

/-- The operator of a pure tensor acts by its first leg on `W` and by its second on the module
beside it. -/
theorem actOn_tmul_apply {W : Type*} [AddCommGroup W] [Module k W] {X : Type*} [Ring X]
    [Algebra k X] {M : Type*} [AddCommGroup M] [Module k M] (α : X →ₐ[k] Module.End k M)
    (f : Module.End k W) (x : X) (w : W) (m : M) :
    actOn k W X α (f ⊗ₜ[k] x) (w ⊗ₜ[k] m) = f w ⊗ₜ[k] α x m := by
  rfl

/-- The first leg alone moves only the vector of `W` and the second alone only that of `M`, and
these two values determine the map: it is the only homomorphism of algebras that has them. -/
theorem actOn_unique {W M X : Type u} [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]
    [Ring X] [Algebra k X] (α : X →ₐ[k] Module.End k M) :
    (∀ f : Module.End k W, actOn k W X α (f ⊗ₜ[k] 1) = f.rTensor M) ∧
      (∀ a : X, actOn k W X α (1 ⊗ₜ[k] a) = (α a).lTensor W) ∧
      ∀ Φ : Module.End k W ⊗[k] X →ₐ[k] Module.End k (W ⊗[k] M),
        (∀ f : Module.End k W, Φ (f ⊗ₜ[k] 1) = f.rTensor M) →
        (∀ a : X, Φ (1 ⊗ₜ[k] a) = (α a).lTensor W) → Φ = actOn k W X α := by
  have h1 : ∀ f : Module.End k W, actOn k W X α (f ⊗ₜ[k] 1) = f.rTensor M := fun f =>
    TensorProduct.ext' fun w m => by simp [actOn_tmul_apply, map_one]
  have h2 : ∀ a : X, actOn k W X α (1 ⊗ₜ[k] a) = (α a).lTensor W := fun a =>
    TensorProduct.ext' fun w m => by simp [actOn_tmul_apply]
  exact ⟨h1, h2, fun Φ hf ha => Algebra.TensorProduct.ext
    (AlgHom.ext fun f => (hf f).trans (h1 f).symm)
    (AlgHom.ext fun a => (ha a).trans (h2 a).symm)⟩

/-- A map of `X`-modules commutes with the operators, so they see the module only through the
action of `X`. -/
theorem actOn_natural {W M N X : Type u} [AddCommGroup W] [Module k W] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] [Ring X] [Algebra k X]
    (α : X →ₐ[k] Module.End k M) (β : X →ₐ[k] Module.End k N) (g : M →ₗ[k] N)
    (hg : ∀ a, g ∘ₗ α a = β a ∘ₗ g) (e : Module.End k W ⊗[k] X) :
    g.lTensor W ∘ₗ actOn k W X α e = actOn k W X β e ∘ₗ g.lTensor W := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul f a =>
    refine TensorProduct.ext' fun w m => ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, actOn_tmul_apply]
    exact congrArg (f w ⊗ₜ[k] ·) (LinearMap.congr_fun (hg a) m)

/-- Along a homomorphism `φ` of algebras, such as `∂_◁ : U → D_U`, the operator of a matrix is
that of its image: `(π_W ⊗ ∂_◁)(e)` acts as `e` does with `U` acting through `∂_◁`. -/
theorem actOn_comp {W M X Y : Type u} [AddCommGroup W] [Module k W] [AddCommGroup M]
    [Module k M] [Ring X] [Algebra k X] [Ring Y] [Algebra k Y] (φ : X →ₐ[k] Y)
    (β : Y →ₐ[k] Module.End k M) (e : Module.End k W ⊗[k] X) :
    actOn k W X (β.comp φ) e =
      actOn k W Y β (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) φ e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f a => exact TensorProduct.ext' fun w m => by simp [actOn_tmul_apply]

/-- A matrix `∑ E_ij ⊗ x_ij` acts as the block matrix of the operators `α x_ij`: it sends
`e_j ⊗ m` to `∑_i e_i ⊗ x_ij m`. -/
theorem actOn_matrix {n : Type} [Fintype n] [DecidableEq n] {X : Type u} [Ring X] [Algebra k X]
    {M : Type u} [AddCommGroup M] [Module k M] (α : X →ₐ[k] Module.End k M) (x : n → n → X)
    (j : n) (m : M) :
    actOn k (n → k) X α
        (∑ i, ∑ l, Matrix.toLin' (Matrix.single i l (1 : k)) ⊗ₜ[k] x i l)
        (Pi.single j 1 ⊗ₜ[k] m) =
      ∑ i, Pi.single i (1 : k) ⊗ₜ[k] α (x i j) m := by
  simp only [map_sum, LinearMap.sum_apply, actOn_tmul_apply]
  have h : ∀ i l : n, Matrix.toLin' (Matrix.single i l (1 : k)) (Pi.single j 1) =
      if l = j then (Pi.single i 1 : n → k) else 0 := by
    intro i l
    funext a
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.single_apply]
    by_cases hl : l = j <;> simp [hl, Pi.single_apply, eq_comm]
  simp [h, ite_tmul]

/-- The projection of `ℚ²` to its first axis. -/
def proj : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- The exchange of the two axes of `ℚ²`. -/
def swap : Module.End ℚ (ℚ × ℚ) := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

/-- With both modules equal to `ℚ²` and `X = End ℚ²` acting as itself, `P ⊗ S`, for the
projection `P` to `e₀` and the exchange `S` of `e₀` and `e₁`, sends `e₀ ⊗ e₀` to `e₀ ⊗ e₁` and
kills `e₁ ⊗ e₀`: the first leg is read on the left factor. -/
theorem actOn_two_by_two :
    actOn ℚ (ℚ × ℚ) (Module.End ℚ (ℚ × ℚ)) (AlgHom.id ℚ (Module.End ℚ (ℚ × ℚ)))
          (proj ⊗ₜ[ℚ] swap) (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ))) =
        ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) ∧
      actOn ℚ (ℚ × ℚ) (Module.End ℚ (ℚ × ℚ)) (AlgHom.id ℚ (Module.End ℚ (ℚ × ℚ)))
          (proj ⊗ₜ[ℚ] swap) (((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ))) = 0 := by
  constructor
  · simp [proj, swap, actOn_tmul_apply]
  · simp [proj, swap, actOn_tmul_apply, show ((0 : ℚ), (0 : ℚ)) = 0 from rfl]

section Representations

variable {U : Type v} [Ring U] [HopfAlgebra k U]

/-- On two representations `(π_V ⊗ id) r` acts as `r` does on the tensor product. -/
theorem actOn_map_eq_tensorAction (V M : FDRep k U) (r : U ⊗[k] U) :
    actOn k V.V U M.ρ (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) r) =
      FDRep.tensorAction V M r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- The operator `Y₁ = σ_{M,V} σ_{V,M}` of a universal R-matrix on `V ⊗ M` is the operator of
`(π_V ⊗ id) (R₂₁ R)`. -/
theorem actOn_eq_double_braiding {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R)
    (V M : FDRep k U) :
    actOn k V.V U M.ρ (Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
        (TensorProduct.comm k U U R * R)) =
      (FDRep.braidingEquiv hR M V).toLinearMap ∘ₗ (FDRep.braidingEquiv hR V M).toLinearMap := by
  have h : ∀ r : U ⊗[k] U, ∀ z : M.V ⊗[k] V.V,
      TensorProduct.comm k M.V V.V (FDRep.tensorAction M V r z) =
        FDRep.tensorAction V M (TensorProduct.comm k U U r) (TensorProduct.comm k M.V V.V z) := by
    intro r z
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m w => rfl
  rw [actOn_map_eq_tensorAction, map_mul]
  refine LinearMap.ext fun z => ?_
  show FDRep.tensorAction V M (TensorProduct.comm k U U R) (FDRep.tensorAction V M R z) =
    TensorProduct.comm k M.V V.V
      (FDRep.tensorAction M V R (TensorProduct.comm k V.V M.V (FDRep.tensorAction V M R z)))
  rw [h]
  congr 1
  exact ((TensorProduct.comm k V.V M.V).symm_apply_apply _).symm

end Representations

/-- For the R-matrix of `ℤ/3` the operator of `(π ⊗ id) (R₂₁ R)` on the regular module taken
twice is not the identity. -/
theorem exists_actOn_ne_one {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ R : MonoidAlgebra k (Multiplicative (ZMod 3)) ⊗[k] MonoidAlgebra k (Multiplicative (ZMod 3)),
      IsUniversalRMatrix k R ∧
      actOn k (MonoidAlgebra k (Multiplicative (ZMod 3)))
        (MonoidAlgebra k (Multiplicative (ZMod 3)))
        (Algebra.lmul k (MonoidAlgebra k (Multiplicative (ZMod 3))))
        (Algebra.TensorProduct.map (Algebra.lmul k (MonoidAlgebra k (Multiplicative (ZMod 3))))
          (AlgHom.id k (MonoidAlgebra k (Multiplicative (ZMod 3))))
          (TensorProduct.comm k _ _ R * R)) ≠ 1 := by
  set A := MonoidAlgebra k (Multiplicative (ZMod 3))
  refine ⟨_, CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k), fun h => ?_⟩
  have hone : ∀ r : A ⊗[k] A, actOn k A A (Algebra.lmul k A)
      (Algebra.TensorProduct.map (Algebra.lmul k A) (AlgHom.id k A) r) ((1 : A) ⊗ₜ[k] (1 : A)) =
        r := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a b =>
      show (a * 1) ⊗ₜ[k] (b * 1) = a ⊗ₜ[k] b
      rw [mul_one, mul_one]
  have h' := LinearMap.congr_fun h ((1 : A) ⊗ₜ[k] (1 : A))
  rw [hone, Module.End.one_apply] at h'
  exact CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ (by rw [h']; exact mul_one _)

end Hopf.ActOn.Sanity

end
