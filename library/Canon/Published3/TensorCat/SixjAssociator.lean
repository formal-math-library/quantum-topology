/-
The associativity isomorphism of the tensor category of a system of 6j-symbols.
-/
import Canon.Lemmas.Links3.TensorCat.SixjProduct

/-!
# The associativity isomorphism of a system of 6j-symbols

For a system of 6j-symbols the product `(A ⊗ B) ⊗ C` of three families is at the label `u` the
direct sum of a copy of `(A_a ⊗ B_b) ⊗ C_c` for each left tree with leaves `a`, `b`, `c` and root
`u`, and `A ⊗ (B ⊗ C)` is the same with right trees. The 6j-symbols are the matrix of the
associativity isomorphism between the two.

## Main definitions

* `Published3.SixjSymbols.associatorHom`: the associativity isomorphism.
* `Published3.SixjSymbols.associatorInv`: its inverse.
-/

open CategoryTheory TensorProduct DirectSum

universe u w

noncomputable section

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- The associativity isomorphism `(A ⊗ B) ⊗ C ⟶ A ⊗ (B ⊗ C)`: on the summand
`(A_a ⊗ B_b) ⊗ C_c` of a left tree `l` with leaves `a`, `b`, `c` it is the sum, over the right
trees `r` with these leaves, of `F a b c u l r` times the map `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` to the
summand `A_a ⊗ (B_b ⊗ C_c)` of `r`.

See more: kitaev-anyons p.99 -/
def associatorHom (A B C : D.Cat) :
    tensorObj (tensorObj A B) C ⟶ tensorObj A (tensorObj B C) :=
  fun u => desc fun e c η => TensorProduct.lift <| desc fun a b ξ => TensorProduct.curry <|
    ∑ r, D.F a b c u ⟨e, ξ, η⟩ r •
      (split r.2.1 ∘ₗ (split r.2.2).lTensor (A.space a) ∘ₗ
        (TensorProduct.assoc k (A.space a) (B.space b) (C.space c)).toLinearMap)

/-- The inverse `A ⊗ (B ⊗ C) ⟶ (A ⊗ B) ⊗ C` of the associativity isomorphism: on the summand
`A_a ⊗ (B_b ⊗ C_c)` of a right tree `r` with leaves `a`, `b`, `c` it is the sum, over the left
trees `l` with these leaves, of `Finv a b c u r l` times the map `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z` to
the summand `(A_a ⊗ B_b) ⊗ C_c` of `l`.

See more: kitaev-anyons p.99
Convention: the page gives the isomorphism `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`, and this is its inverse. -/
def associatorInv (A B C : D.Cat) :
    tensorObj A (tensorObj B C) ⟶ tensorObj (tensorObj A B) C :=
  fun u => desc fun a f ξ => TensorProduct.lift <| LinearMap.flip <| desc fun b c η =>
    LinearMap.flip <| TensorProduct.curry <| ∑ l, D.Finv a b c u ⟨f, ξ, η⟩ l •
      (split l.2.2 ∘ₗ (split l.2.1).rTensor (C.space c) ∘ₗ
        (TensorProduct.assoc k (A.space a) (B.space b) (C.space c)).symm.toLinearMap)

end Published3.SixjSymbols
