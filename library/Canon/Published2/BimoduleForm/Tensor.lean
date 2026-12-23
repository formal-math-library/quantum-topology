import Canon.Lemmas.Links2.BimoduleForm.Tensor

/-!
# Tensor products of bimodules with inner products

The bimodules over `A` with inner products with values in `A` have a tensor product over `A`, and
the algebra `A` itself is a unit for it.

## Main definitions

* `Published2.BimoduleForm.unit A`: the inner product `⟨a, b⟩ = a⋆ b` of the bimodule `A`.
* `Published2.BimoduleForm.tensor φ ψ`: the inner product of `X ⊗_A Y`.
-/

open TensorProduct Subfactor

universe u

namespace Published2.BimoduleForm

/-- The **inner product of the algebra** `A` as a bimodule over itself: `⟨a, b⟩ = a⋆ b`.

See more: standard textbooks
Convention: the inner product is linear in its second variable for the right action of `A`, a complex algebra with an involution. -/
def unit (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] : BimodPairing (regularBimod ℂ A) :=
  ⟨fun a b => star ((regularBimod.equiv ℂ A).symm a) * (regularBimod.equiv ℂ A).symm b,
    isBimodPairing_regular⟩

/-- The **interior tensor product** of inner products on the bimodules `X` and `Y` with values in
`A`: the inner product on `X ⊗_A Y` with `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`. There is exactly one.

See more: standard textbooks
Convention: the inner products are linear in the second variable for the right action of `A` and have finite frames, so the algebraic tensor product needs no completion; `A` is a complex algebra with an involution. -/
noncomputable def tensor {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : BimodPairing X) (ψ : BimodPairing Y) :
    BimodPairing (bimodTensor X Y) :=
  Classical.choose (p := fun χ : BimodPairing (bimodTensor X Y) => ∀ x y x' y',
    χ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y'))
    (existsUnique_tensor φ ψ).exists

end Published2.BimoduleForm
