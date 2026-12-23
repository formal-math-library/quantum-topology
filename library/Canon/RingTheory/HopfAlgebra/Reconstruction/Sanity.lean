import Canon.RingTheory.HopfAlgebra.Reconstruction
import Canon.Comodule.Monoidal
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the tensor product of comodules over a bialgebra

For `Bialgebra.tensorCoaction`: the formula on pure tensors and on sums, the agreement with the
coaction of the tensor product in the monoidal category `FDComod k H` of finite-dimensional
comodules (so that it is coassociative and counital), and the group algebra, where the tensor
product of the one-dimensional comodules of `g` and `h` is that of `g * h`, in this order.

The tests of `Bialgebra.tensorRep` and `Bialgebra.unitRep` are in
`Canon.RingTheory.HopfAlgebra.RepresentationTensor.Sanity`.
-/

namespace BialgebraMonoidalTests

open TensorProduct CategoryTheory MonoidalCategory Bialgebra

section Coaction

/-- The printed formula: if `π_X(x) = x' ⊗ a` and `π_Y(y) = y' ⊗ b`, the coaction of the tensor
product sends `x ⊗ y` to `(x' ⊗ y') ⊗ a * b`. -/
theorem tensorCoaction_tmul_of_tmul (k H X Y : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
    (πX : X →ₗ[k] X ⊗[k] H) (πY : Y →ₗ[k] Y ⊗[k] H) (x x' : X) (y y' : Y) (a b : H)
    (hx : πX x = x' ⊗ₜ a) (hy : πY y = y' ⊗ₜ b) :
    tensorCoaction πX πY (x ⊗ₜ y) = (x' ⊗ₜ y') ⊗ₜ (a * b) := by
  simp [tensorCoaction, hx, hy]

/-- The printed formula for sums: with `π_X(x) = x₁ ⊗ a₁ + x₂ ⊗ a₂` and
`π_Y(y) = y₁ ⊗ b₁ + y₂ ⊗ b₂`, the coaction of `x ⊗ y` is the sum of the four terms
`(xᵢ ⊗ yⱼ) ⊗ aᵢ * bⱼ`. -/
theorem tensorCoaction_tmul_of_add (k H X Y : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
    (πX : X →ₗ[k] X ⊗[k] H) (πY : Y →ₗ[k] Y ⊗[k] H) (x x₁ x₂ : X) (y y₁ y₂ : Y)
    (a₁ a₂ b₁ b₂ : H) (hx : πX x = x₁ ⊗ₜ a₁ + x₂ ⊗ₜ a₂) (hy : πY y = y₁ ⊗ₜ b₁ + y₂ ⊗ₜ b₂) :
    tensorCoaction πX πY (x ⊗ₜ y) =
      (x₁ ⊗ₜ y₁) ⊗ₜ (a₁ * b₁) + (x₂ ⊗ₜ y₁) ⊗ₜ (a₂ * b₁) +
        ((x₁ ⊗ₜ y₂) ⊗ₜ (a₁ * b₂) + (x₂ ⊗ₜ y₂) ⊗ₜ (a₂ * b₂)) := by
  simp [tensorCoaction, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]

/-- The tensor product of two finite-dimensional comodules in the monoidal category
`FDComod k H` has this coaction. -/
theorem tensorCoaction_eq_fdComod_tensorObj_coact (k H : Type) [Field k] [Semiring H]
    [Bialgebra k H] (M N : FDComod k H) :
    tensorCoaction M.coact N.coact = (M ⊗ N : FDComod k H).coact :=
  rfl

/-- For two comodules the tensor coaction is coassociative. -/
theorem tensorCoaction_coassoc (k H : Type) [Field k] [Semiring H] [Bialgebra k H]
    (M N : FDComod k H) :
    (TensorProduct.assoc k (M ⊗[k] N) H H).toLinearMap ∘ₗ
        (tensorCoaction M.coact N.coact).rTensor H ∘ₗ tensorCoaction M.coact N.coact =
      (Coalgebra.comul (R := k) (A := H)).lTensor (M ⊗[k] N) ∘ₗ
        tensorCoaction M.coact N.coact :=
  FDComod.tensorCoact_coassoc M N

/-- For two comodules the tensor coaction is counital. -/
theorem tensorCoaction_counit (k H : Type) [Field k] [Semiring H] [Bialgebra k H]
    (M N : FDComod k H) :
    (Coalgebra.counit (R := k) (A := H)).lTensor (M ⊗[k] N) ∘ₗ tensorCoaction M.coact N.coact =
      (TensorProduct.mk k (M ⊗[k] N) k).flip 1 :=
  FDComod.tensorCoact_counit M N

/-- Over the group algebra of `G`, the line on which the coaction is `c ↦ c ⊗ g` is the
one-dimensional comodule of degree `g`; the tensor product of the lines of degrees `g` and `h`
has degree `g * h`. -/
theorem tensorCoaction_groupLike (G : Type*) [Group G] (g h : G) :
    tensorCoaction (k := ℚ) (H := MonoidAlgebra ℚ G)
        ((TensorProduct.mk ℚ ℚ (MonoidAlgebra ℚ G)).flip (MonoidAlgebra.of ℚ G g))
        ((TensorProduct.mk ℚ ℚ (MonoidAlgebra ℚ G)).flip (MonoidAlgebra.of ℚ G h))
        ((1 : ℚ) ⊗ₜ (1 : ℚ)) =
      ((1 : ℚ) ⊗ₜ (1 : ℚ)) ⊗ₜ MonoidAlgebra.of ℚ G (g * h) := by
  simp [tensorCoaction]

/-- The order of the product matters: for the transpositions `g = (0 1)` and `h = (1 2)` of
three letters, the tensor product of the lines of degrees `g` and `h` does not have degree
`h * g`. -/
theorem tensorCoaction_groupLike_ne :
    tensorCoaction (k := ℚ) (H := MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
        ((TensorProduct.mk ℚ ℚ _).flip (MonoidAlgebra.of ℚ _ (Equiv.swap 0 1)))
        ((TensorProduct.mk ℚ ℚ _).flip (MonoidAlgebra.of ℚ _ (Equiv.swap 1 2)))
        ((1 : ℚ) ⊗ₜ (1 : ℚ)) ≠
      ((1 : ℚ) ⊗ₜ (1 : ℚ)) ⊗ₜ
        MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  intro h
  rw [tensorCoaction_groupLike] at h
  have h2 := congrArg (TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ∘
    (TensorProduct.lid ℚ ℚ).toLinearMap.rTensor (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) h
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul, mul_one, one_smul] at h2
  exact absurd (MonoidAlgebra.of_injective h2) (by decide)

end Coaction

end BialgebraMonoidalTests
