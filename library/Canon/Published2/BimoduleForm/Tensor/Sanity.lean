import Canon.Published2.BimoduleForm.Adjoint
import Canon.Published2.BimoduleForm.Frame
import Canon.Published2.BimoduleForm.Tensor
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests for tensor products of bimodules with inner products

The bimodules over `A` with inner products form a tensor category: the two unit isomorphisms and the
associativity isomorphisms preserve the inner products, and the adjoint of `f ⊗ g` is `f⋆ ⊗ g⋆`.
-/

namespace Published2.BimoduleForm.TensorTests

open CategoryTheory TensorProduct MulOpposite Subfactor

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y Z : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
  (φ : BimodPairing X) (ψ : BimodPairing Y) (χ : BimodPairing Z)

/-- Property. The element `1` alone is a frame of the bimodule `A`. -/
theorem isFrame_unit : IsFrame (unit A) fun _ : Unit => regularBimod.equiv ℂ A 1 := by
  intro x
  obtain ⟨x, rfl⟩ := (regularBimod.equiv ℂ A).surjective x
  simp [unit, regularBimod.smul_equiv]

/-- Property. The only inner product of the bimodule `A` with `⟨1, 1⟩ = 1` is `unit A`. -/
theorem eq_unit {φ : BimodPairing (regularBimod ℂ A)}
    (h : φ (regularBimod.equiv ℂ A 1) (regularBimod.equiv ℂ A 1) = 1) : φ = unit A := by
  refine Subtype.ext (funext₂ fun a b => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective a
  obtain ⟨b, rfl⟩ := (regularBimod.equiv ℂ A).surjective b
  have h1 (a : A) :
      regularBimod.equiv ℂ A a = ((1 : A) ⊗ₜ[ℂ] op a) • regularBimod.equiv ℂ A 1 := by
    rw [regularBimod.smul_equiv, one_mul, one_mul, unop_op]
  change φ _ _ = star ((regularBimod.equiv ℂ A).symm _) * (regularBimod.equiv ℂ A).symm _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, h1 a, h1 b, map_op_smul_left, φ.2.2.1,
    h, one_mul]

/-- Example. For the matrix unit `a = e₀₁` of the complex matrices of size `2` the inner product
`⟨a, a⟩` is `e₁₁`. -/
theorem unit_matrix : unit (Matrix (Fin 2) (Fin 2) ℂ)
    (regularBimod.equiv ℂ _ (Matrix.single 0 1 1)) (regularBimod.equiv ℂ _ (Matrix.single 0 1 1)) =
    Matrix.single 1 1 1 := by
  simp [unit, Matrix.star_eq_conjTranspose]

/-- Property. The inner product of `X ⊗_A Y` on pure tensors. -/
theorem tensor_tmul (x : X) (y : Y) (x' : X) (y' : Y) :
    tensor φ ψ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') =
      ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') :=
  Classical.choose_spec (existsUnique_tensor φ ψ).exists x y x' y'

/-- Property. The tensor product of two frames is a frame. -/
theorem isFrame_tensor {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → X} {v : κ → Y}
    (hu : IsFrame φ u) (hv : IsFrame ψ v) :
    IsFrame (tensor φ ψ) fun i : ι × κ => bimodTensor.tmul (u i.1) (v i.2) :=
  sum_tensor_frame hu hv (g := fun s => AddMonoidHom.mk' (tensor φ ψ s) (map_add_right _ s))
    (tensor_tmul φ ψ)

/-- Property. The isomorphism `A ⊗_A Y ≅ Y` preserves the inner products. -/
theorem leftUnitor_isometry (s t : bimodTensor (regularBimod ℂ A) Y) :
    ψ ((bimodTensor.leftUnitorIso Y).hom.hom s) ((bimodTensor.leftUnitorIso Y).hom.hom t) =
      tensor (unit A) ψ s t := by
  refine isometry_of_tmul (bimodTensor.leftUnitorHom Y) (fun a y b y' => ?_) s t
  rw [bimodTensor.leftUnitorHom_tmul, bimodTensor.leftUnitorHom_tmul, tensor_tmul, ψ.2.2.2.2.1,
    ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- Property. The isomorphism `X ⊗_A A ≅ X` preserves the inner products. -/
theorem rightUnitor_isometry (s t : bimodTensor X (regularBimod ℂ A)) :
    φ ((bimodTensor.rightUnitorIso X).hom.hom s) ((bimodTensor.rightUnitorIso X).hom.hom t) =
      tensor φ (unit A) s t := by
  refine isometry_of_tmul (bimodTensor.rightUnitorHom X) (fun x a x' b => ?_) s t
  obtain ⟨b, rfl⟩ := (regularBimod.equiv ℂ A).surjective b
  rw [bimodTensor.rightUnitorHom_tmul, bimodTensor.rightUnitorHom_tmul, tensor_tmul, φ.2.2.1,
    map_op_smul_left, regularBimod.smul_equiv, unop_one, mul_one, mul_assoc,
    AddEquiv.symm_apply_apply]
  exact congrArg _ ((regularBimod.equiv ℂ A).symm_apply_apply _).symm

/-- Property. The isomorphism `(X ⊗_A Y) ⊗_A Z ≅ X ⊗_A (Y ⊗_A Z)` preserves the inner products. -/
theorem associator_isometry (s t : bimodTensor (bimodTensor X Y) Z) :
    tensor φ (tensor ψ χ) ((bimodTensor.assocIso X Y Z).hom.hom s)
      ((bimodTensor.assocIso X Y Z).hom.hom t) = tensor (tensor φ ψ) χ s t := by
  refine isometry_of_tmul (bimodTensor.assocHom X Y Z) (fun r z r' z' => ?_) s t
  refine induction₂ (p := fun r r' => tensor φ (tensor ψ χ)
    ((bimodTensor.assocHom X Y Z).hom (bimodTensor.tmul r z))
    ((bimodTensor.assocHom X Y Z).hom (bimodTensor.tmul r' z')) =
      tensor (tensor φ ψ) χ (bimodTensor.tmul r z) (bimodTensor.tmul r' z'))
    (fun x y x' y' => ?_) (fun r s t h h' => ?_) (fun r s t h h' => ?_) r r'
  · rw [bimodTensor.assocHom_tmul, bimodTensor.assocHom_tmul, tensor_tmul,
      bimodTensor.left_smul_tmul, tensor_tmul, tensor_tmul, tensor_tmul]
  · rw [bimodTensor.add_tmul, map_add, map_add_left, map_add_left, h, h']
  · rw [bimodTensor.add_tmul, map_add, map_add_right, map_add_right, h, h']

/-- Property. The adjoint of `f ⊗ g` is the tensor product of the adjoints. -/
theorem adjoint_map {X' Y' : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ' : BimodPairing X')
    (ψ' : BimodPairing Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    adjoint (tensor φ ψ) (tensor φ' ψ') (bimodTensor.map f g) =
      bimodTensor.map (adjoint φ φ' f) (adjoint ψ ψ' g) := by
  have h := existsUnique_adjoint (tensor φ ψ) (tensor φ' ψ') (bimodTensor.map f g)
  have hf := (existsUnique_adjoint φ φ' f).choose_spec.1
  have hg := (existsUnique_adjoint ψ ψ' g).choose_spec.1
  refine h.unique h.choose_spec.1 (induction₂ (fun x' y' x y => ?_) (fun r s t h h' => ?_)
    (fun r s t h h' => ?_))
  · rw [bimodTensor.map_tmul, bimodTensor.map_tmul, tensor_tmul, tensor_tmul, ← hf, ← map_smul]
    exact hg _ _
  · rw [map_add, map_add_left, map_add_left, h, h']
  · rw [map_add, map_add_right, map_add_right, h, h']

end Published2.BimoduleForm.TensorTests
