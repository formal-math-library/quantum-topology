/-
Local orientations of a topological manifold at a point, in singular homology.
-/
import Canon.Lemmas.SingularHomology.DetectionBasic

/-!
# Local orientations

For a manifold `M` of dimension `n` and a point `x` of `M`, the local homology module
`H_n(M | x; R) = H_n(M, M ∖ {x}; R)` is free of rank one over the coefficient ring `R`; with
integer coefficients it is an infinite cyclic group.  A local orientation of `M` at `x` is a
generator of this module.  With integer coefficients there are exactly two of them, a generator
and its negative.

The module `H_n(M | x; R)` is `AlgebraicTopology.homologyAlong R {x} n`, the relative singular
homology `AlgebraicTopology.relativeHomology` of the pair formed by `M` and the complement of `x`.

## Main definitions

* `TopManifold.LocalOrientation R n M x`: the type of local orientations of `M` at `x` with
  coefficients in `R`; the integral ones are `TopManifold.LocalOrientation ℤ n M x`.
-/

open AlgebraicTopology

universe u v

namespace TopManifold

/-- A **local orientation** at the point `x` of the space `M`, seen as a manifold of dimension
`n`, with coefficients in the commutative ring `R`: a generator of the local homology module
`H_n(M | x; R) = H_n(M, M ∖ {x}; R)`, that is, a class `μ` of this module whose multiples `r • μ`
are all its classes.  The integral case is `R = ℤ`: the group `H_n(M, M ∖ {x})` is infinite
cyclic when `M` is a manifold of dimension `n`, and a local orientation is one of its two
generators `μ` and `-μ`.

See more: standard textbooks
Convention: M may be any topological space; where it is not an n-manifold near x the definition still reads as a generator of the module, which is the zero class when the module vanishes. The source has R = ℤ; R may be any commutative ring, as for R-orientations. -/
structure LocalOrientation (R : Type v) [CommRing R] (n : ℕ) (M : Type u) [TopologicalSpace M]
    (x : M) where
  /-- The class `μ_x` of the local homology module `H_n(M | x; R)`. -/
  val : homologyAlong R ({x} : Set M) n
  /-- The class `μ_x` generates the module: its multiples are all the classes. -/
  span_eq_top : Submodule.span R {val} = ⊤

end TopManifold
