import Canon.Analysis.CStarAlgebra.MinTensorMap
import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice

/-!
# The tensor product of two `*`-homomorphisms

Two unital `*`-homomorphisms `f : A → A'` and `g : B → B'` of unital C*-algebras have a tensor
product `f ⊗ g : A ⊗ B → A' ⊗ B'` on the minimal tensor products. With the identity of `A` in the
place of `f` it is the map `id ⊗ g : A ⊗ B → A ⊗ B'`.

## Main definitions

* `Published.CStarAlgebra.tensorMap f g`: the tensor product `f ⊗ g`, a unital `*`-homomorphism.
-/

noncomputable section

universe u

namespace Published.CStarAlgebra

open scoped _root_.CStarAlgebra

variable {A A' B B' : Type u} [CStarAlgebra A] [CStarAlgebra A'] [CStarAlgebra B] [CStarAlgebra B']

/-- The **tensor product `f ⊗ g : A ⊗ B → A' ⊗ B'`** of two unital `*`-homomorphisms, the unital
`*`-homomorphism of the minimal tensor products that sends `a ⊗ b` to `f a ⊗ g b`. It is `id ⊗ g`,
followed by `f ⊗ id`.

See more: standard textbooks -/
def tensorMap (f : A →⋆ₐ[ℂ] A') (g : B →⋆ₐ[ℂ] B') :
    CStarMinTensor A B →⋆ₐ[ℂ] CStarMinTensor A' B' :=
  (CStarMinTensor.swap B' A').comp ((CStarMinTensor.mapRight B' f).comp
    ((CStarMinTensor.swap A B').comp (CStarMinTensor.mapRight A g)))

end Published.CStarAlgebra

end
