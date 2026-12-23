/-
The cap product of a cochain with a chain.
-/
import Canon.AlgebraicTopology.CochainCup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cap product of a cochain with a chain

The chains of degree `n` of a simplicial set `S` with coefficients in a commutative ring `R` are
the finite linear combinations `S _⦋n⦌ →₀ R` of its `n`-simplices, and the cochains are the
functions `S _⦋n⦌ → R`.  The singular chains and cochains of a space `X` are those of its singular
simplicial set `TopCat.toSSet.obj (TopCat.of X)`.

## Main definition

* `Published2.CapProduct.cap p q α`: the cap product with the `p`-cochain `α`, from chains of
  degree `p + q` to chains of degree `q`.
-/

namespace Published2.CapProduct

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u v

/-- The **cap product** with a `p`-cochain `α` of a simplicial set, for coefficients in a
commutative ring: a simplex of dimension `p + q` with the vertices `v₀, …, v_{p+q}` goes to its
face `[v_p, …, v_{p+q}]`, multiplied by the value of `α` on its face `[v₀, …, v_p]`.  For the
singular simplicial set of a space `X` this is the cap product of a singular cochain with singular
chains of `X`.

See more: standard textbooks
Convention: the cochain is evaluated on the front face and the back face is the result; with the roles of the two faces exchanged the product of a cocycle and a cycle changes by the sign `(-1) ^ (p * q)` and a boundary. -/
noncomputable def cap {R : Type v} [CommRing R] {S : SSet.{u}} (p q : ℕ) (α : S _⦋p⦌ → R) :
    (S _⦋p + q⦌ →₀ R) →ₗ[R] (S _⦋q⦌ →₀ R) :=
  Finsupp.linearCombination R fun s =>
    Finsupp.single (S.map (backFace q (p + q)).op s) (α (S.map (frontFace p (p + q)).op s))

end Published2.CapProduct
