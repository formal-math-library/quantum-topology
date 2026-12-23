/-
The homogeneous parts of an algebra with generators, for degrees in the root lattice.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Multidegrees

The free algebra on generators `x i`, and its quotients by homogeneous relations such as the Nichols
algebras of diagonal type, are graded by the free abelian group on the symbols `α i`: the generator
`x i` has the degree `α i`.

## Main definition

* `Published3.Nichols.multidegreePart k x ν`: the part of degree `ν`.
-/

namespace Published3.Nichols

/-- The part of the **multidegree** `ν` of an algebra with generators `x i`, for `ν` in the free
abelian group on symbols `α i`: the span of the products `x i₁ ⋯ x iₙ` with `α i₁ + ⋯ + α iₙ = ν`.
For the generators of the Nichols algebra of a diagonal braiding these are its homogeneous
components.

See more: lauda-vazirani-crystals p.6
Convention: for any algebra with generators `x i`; the source has the free algebra and its quotient by the radical of Lusztig's form, a Nichols algebra. The part is zero if `ν` has a negative coefficient. -/
def multidegreePart (k : Type*) {I A : Type*} [CommRing k] [Ring A] [Algebra k A] (x : I → A)
    (ν : I →₀ ℤ) : Submodule k A :=
  Submodule.span k
    {a | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧ (w.map x).prod = a}

end Published3.Nichols
