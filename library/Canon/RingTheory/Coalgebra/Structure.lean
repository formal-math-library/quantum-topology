import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Coalgebra structures

`CoalgebraStructure R A` is the type of coalgebra structures on an `R`-module `A`: a
comultiplication and a counit subject to coassociativity and the two counit laws.  It is Mathlib's
class `Coalgebra R A` under the name that the sources use for the structure.
-/

/-- A coalgebra structure on a module `A` over a commutative semiring `R`: linear maps
`Δ : A → A ⊗ A` (the comultiplication) and `ε : A → R` (the counit) such that `Δ` is
coassociative, `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ` up to the associativity isomorphism of the tensor
product, and `ε` is a counit on both sides, `(ε ⊗ id) ∘ Δ = id = (id ⊗ ε) ∘ Δ` up to the
identifications of `R ⊗ A` and `A ⊗ R` with `A`.  A coalgebra over `R` is a module with such a
structure; the sources take `R` to be the field of complex numbers.

See more: freed-quinn-finite-gauge-group p.36
See more: egno-tensor-categories p.29 -/
abbrev CoalgebraStructure (R : Type*) (A : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] : Type _ :=
  Coalgebra R A
