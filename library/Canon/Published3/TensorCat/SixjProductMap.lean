/-
The product of morphisms in the tensor category of a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjProduct

/-!
# The tensor product of morphisms between families of vector spaces

For a system of 6j-symbols the product `A ⊗ B` of two families is at the label `c` the direct sum
of a copy of `A_a ⊗ B_b` for each basic splitting of `c` into labels `a` and `b`. The product of
two morphisms acts on each summand by itself.

## Main definitions

* `Published3.SixjSymbols.tensorHom`: the tensor product of two morphisms.
-/

open CategoryTheory TensorProduct DirectSum

universe u w

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- The tensor product `(f ⊗ g)_c = ⨁_{a, b} id ⊗ f_a ⊗ g_b` of two morphisms: on the summand
`A_a ⊗ B_b` of a basic splitting of `c` into `a` and `b` it is `f_a ⊗ g_b`, with values in the
summand of the same splitting.

See more: kitaev-anyons p.99 -/
def tensorHom {A A' B B' : D.Cat} (f : A ⟶ A') (g : B ⟶ B') : tensorObj A B ⟶ tensorObj A' B' :=
  fun _ => DirectSum.lmap fun p => TensorProduct.map (f p.1) (g p.2.1)

end Published3.SixjSymbols
