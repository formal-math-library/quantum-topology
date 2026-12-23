/-
Orientations of a topological manifold with coefficients in a commutative ring, in singular
homology.
-/
import Canon.TopManifold.LocalOrientation

/-!
# `R`-orientations of a manifold

Let `M` be a manifold of dimension `n` without boundary and `R` a commutative ring.  For a subset
`X` of `M`, a class `z` of `H_n(M | X; R) = H_n(M, M ∖ X; R)` is an `R`-fundamental class of `M`
at `X` when its image in `H_n(M | x; R)` is a generator for every point `x` of `X`.  An
`R`-orientation of `M` is a family of generators `μ_x` of the modules `H_n(M | x; R)` which is
locally consistent: every point has an open neighbourhood `U` with an `R`-fundamental class at
`U` whose image in `H_n(M | y; R)` is `μ_y` for every `y` in `U`.  Two `R`-orientations are equal
when they agree at every point.  For `R = ℤ` these are the orientations of `M`.

## Main definitions

* `TopManifold.ROrientation R n M`: the type of `R`-orientations of `M`.
-/

open AlgebraicTopology

universe u v

namespace TopManifold

/-- An **`R`-orientation** of the space `M`, seen as a manifold of dimension `n` without
boundary, for a commutative ring `R`: a function `μ` which assigns to each point `x` of `M` a
generator `μ_x` of the `R`-module `H_n(M | x; R) = H_n(M, M ∖ {x}; R)`, and which is locally
consistent.  Local consistency asks that every point `x` have an open neighbourhood `U` and an
`R`-fundamental class `z` of `M` at `U`, that is, a class of `H_n(M | U; R) = H_n(M, M ∖ U; R)`
whose image in `H_n(M | y; R)` is a generator for every point `y` of `U`, such that the image of
`z` in `H_n(M | y; R)` is `μ_y` for every `y` in `U`.  The maps
`H_n(M | U; R) → H_n(M | y; R)` are induced by the inclusion of the pair `(M, M ∖ U)` into the
pair `(M, M ∖ {y})`.  Two `R`-orientations are equal exactly when they agree at every point, and
an orientation of `M` is a `ℤ`-orientation.

See more: standard textbooks
Convention: M may be any topological space; no manifold hypothesis is imposed, and off the source's domain (n-manifolds without boundary) the definition reads as stated, with the modules as they are. -/
structure ROrientation (R : Type v) [CommRing R] (n : ℕ) (M : Type u) [TopologicalSpace M] where
  /-- The generator `μ_x` of `H_n(M | x; R)` at each point `x`. -/
  toFun : ∀ x : M, LocalOrientation R n M x
  /-- Local consistency: near each point the generators are the images of one `R`-fundamental
  class at an open neighbourhood. -/
  locally_consistent : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ z : homologyAlong R U n,
    (∀ y (hy : y ∈ U), Submodule.span R
      {(homologyAlong.restrict R (Set.singleton_subset_iff.2 hy) n).hom z} = ⊤) ∧
    ∀ y (hy : y ∈ U),
      (homologyAlong.restrict R (Set.singleton_subset_iff.2 hy) n).hom z = (toFun y).val

end TopManifold
