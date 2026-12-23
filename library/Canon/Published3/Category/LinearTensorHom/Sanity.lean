/-
Tests for the tensor product of morphisms in the linear product of two monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.Published3.Category.LinearTensorHom
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the tensor product of morphisms in the linear product of two monoidal categories

It is the tensor product of the monoidal structure of the library on the linear product. It is
determined by its values on pure tensors, and respects identities and composition. For pairs of
vector spaces it multiplies traces.
-/

namespace Published3

universe w v v' u u'

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LinearTensorHomSanity

variable {k : Type w} [Field k]
  {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L]

/-- Value. Pure tensors are tensored factor by factor. -/
theorem tensorHom_tmul (X₁ Y₁ X₂ Y₂ : LinearTensor k K L) (f : X₁.fst ⟶ Y₁.fst)
    (g : X₁.snd ⟶ Y₁.snd) (f' : X₂.fst ⟶ Y₂.fst) (g' : X₂.snd ⟶ Y₂.snd) :
    LinearTensor.tensorHom X₁ Y₁ X₂ Y₂ (f ⊗ₜ[k] g) (f' ⊗ₜ[k] g') = (f ⊗ₘ f') ⊗ₜ[k] (g ⊗ₘ g') :=
  rfl

/-- Uniqueness. A bilinear map with the same values on pure tensors is the same map. -/
theorem tensorHom_unique (X₁ Y₁ X₂ Y₂ : LinearTensor k K L)
    (B : (X₁ ⟶ Y₁) →ₗ[k] (X₂ ⟶ Y₂) →ₗ[k]
      ((⟨X₁.fst ⊗ X₂.fst, X₁.snd ⊗ X₂.snd⟩ : LinearTensor k K L) ⟶
        ⟨Y₁.fst ⊗ Y₂.fst, Y₁.snd ⊗ Y₂.snd⟩))
    (hB : ∀ (f : X₁.fst ⟶ Y₁.fst) (g : X₁.snd ⟶ Y₁.snd) (f' : X₂.fst ⟶ Y₂.fst)
      (g' : X₂.snd ⟶ Y₂.snd), B (f ⊗ₜ[k] g) (f' ⊗ₜ[k] g') = (f ⊗ₘ f') ⊗ₜ[k] (g ⊗ₘ g')) :
    B = LinearTensor.tensorHom X₁ Y₁ X₂ Y₂ := by
  refine TensorProduct.ext' fun f g => TensorProduct.ext' fun f' g' => ?_
  exact hB f g f' g'

/-- Link. It is the tensor product of morphisms of the monoidal category of the library. -/
theorem tensorHom_eq (X₁ Y₁ X₂ Y₂ : LinearTensor k K L) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    LinearTensor.tensorHom X₁ Y₁ X₂ Y₂ f g = f ⊗ₘ g := by
  have h := tensorHom_unique X₁ Y₁ X₂ Y₂ (tensorHomBilin X₁ Y₁ X₂ Y₂) fun a b c d => by
    simp only [tensorHomBilin, LinearMap.mk₂_apply, LinearTensor.tensorHom_def',
      LinearTensor.whiskerRight_def, LinearTensor.whiskerLeft_def, LinearTensor.comp_def,
      TensorProduct.map_tmul]
    simp only [CategoryTheory.LinearTensor.compₗ, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) (MonoidalCategory.tensorHom_def a c).symm
      (MonoidalCategory.tensorHom_def b d).symm
  exact (LinearMap.congr_fun₂ h f g).symm

/-- The tensor product of two identities is the identity. -/
theorem tensorHom_id (X Y : LinearTensor k K L) :
    LinearTensor.tensorHom X X Y Y (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  rw [tensorHom_eq]
  exact id_tensorHom_id X Y

/-- The tensor product respects composition. -/
theorem tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : LinearTensor k K L} (f : X₁ ⟶ Y₁) (f' : Y₁ ⟶ Z₁)
    (g : X₂ ⟶ Y₂) (g' : Y₂ ⟶ Z₂) :
    LinearTensor.tensorHom X₁ Z₁ X₂ Z₂ (f ≫ f') (g ≫ g') =
      LinearTensor.tensorHom X₁ Y₁ X₂ Y₂ f g ≫ LinearTensor.tensorHom Y₁ Z₁ Y₂ Z₂ f' g' := by
  simp only [tensorHom_eq]
  exact (tensorHom_comp_tensorHom f g f' g').symm

/-- The product of the traces of the two factors, for endomorphisms of a pair of vector spaces. -/
noncomputable def pairTrace (X : LinearTensor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) : (X ⟶ X) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (LinearMap.trace ℚ X.fst ∘ₗ (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap)
    (LinearMap.trace ℚ X.snd ∘ₗ (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap)

/-- Value. Over pairs of finite-dimensional spaces the trace of a tensor product is the product of
the traces. -/
theorem pairTrace_tensorHom (X Y : LinearTensor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
    [Module.Finite ℚ X.fst] [Module.Finite ℚ X.snd] [Module.Finite ℚ Y.fst]
    [Module.Finite ℚ Y.snd] (f : X ⟶ X) (g : Y ⟶ Y) :
    pairTrace _ (LinearTensor.tensorHom X X Y Y f g) = pairTrace X f * pairTrace Y g := by
  have h : (LinearTensor.tensorHom X X Y Y).compr₂ (pairTrace _) =
      (LinearMap.mul ℚ ℚ).compl₁₂ (pairTrace X) (pairTrace Y) := by
    refine TensorProduct.ext' fun a b => TensorProduct.ext' fun c d => ?_
    change LinearMap.trace ℚ (X.fst ⊗[ℚ] Y.fst) (TensorProduct.map a.hom c.hom) *
      LinearMap.trace ℚ (X.snd ⊗[ℚ] Y.snd) (TensorProduct.map b.hom d.hom) =
      LinearMap.trace ℚ X.fst a.hom * LinearMap.trace ℚ X.snd b.hom *
        (LinearMap.trace ℚ Y.fst c.hom * LinearMap.trace ℚ Y.snd d.hom)
    rw [LinearMap.trace_tensorProduct', LinearMap.trace_tensorProduct']
    ring
  exact LinearMap.congr_fun₂ h f g

/-- The pair `ℚ² ⊠ ℚ³`. -/
noncomputable def twoThree : LinearTensor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  ⟨ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)⟩

/-- The endomorphism `d ⊗ 1` of `ℚ² ⊠ ℚ³` with `d` the diagonal matrix with the given entries. -/
noncomputable def diag (x y : ℚ) : twoThree ⟶ twoThree :=
  (ModuleCat.ofHom (Matrix.toLin' (Matrix.diagonal ![x, y])) : twoThree.fst ⟶ twoThree.fst) ⊗ₜ[ℚ]
    𝟙 twoThree.snd

/-- Value. The tensor product of `d(1, 2) ⊗ 1` and `d(3, 4) ⊗ 1`, an endomorphism of `ℚ⁴ ⊠ ℚ⁹`,
has trace `(1 + 2) (3 + 4) 9 = 189`. -/
theorem pairTrace_diag : pairTrace _ (LinearTensor.tensorHom twoThree twoThree twoThree twoThree
    (diag 1 2) (diag 3 4)) = 189 := by
  have h (x y : ℚ) : pairTrace twoThree (diag x y) = (x + y) * 3 := by
    change LinearMap.trace ℚ (Fin 2 → ℚ) (Matrix.toLin' (Matrix.diagonal ![x, y])) *
      LinearMap.trace ℚ (Fin 3 → ℚ) LinearMap.id = _
    rw [Matrix.trace_toLin'_eq, LinearMap.trace_id]
    simp [Matrix.trace, Fin.sum_univ_two]
  have : Module.Finite ℚ twoThree.fst := inferInstanceAs (Module.Finite ℚ (Fin 2 → ℚ))
  have : Module.Finite ℚ twoThree.snd := inferInstanceAs (Module.Finite ℚ (Fin 3 → ℚ))
  rw [pairTrace_tensorHom, h, h]
  norm_num

end LinearTensorHomSanity

end Published3
