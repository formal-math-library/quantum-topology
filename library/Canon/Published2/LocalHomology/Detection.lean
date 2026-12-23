import Canon.AlgebraicTopology.Manifold.Orientation

/-!
# Local homology along a subset and at its points

A class of the local homology `Hₙ(M, M − K; R)` of a space `M` along a subset `K` has a restriction
to `Hₙ(M, M − x; R)` for every point `x` of `K`.  When `M` is a manifold of dimension `n` and `K` is
compact, these restrictions determine the class.  In this way the local orientations of an oriented
manifold come from one class along each compact subset.

## Main definition

* `Published2.LocalHomology.restrictToPoints`: the map that sends a class of the local homology
  along `K` to its restrictions to the points of `K`.
-/

universe u

open CategoryTheory TopCat

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R] (M : TopCat.{u}) (n : ℤ) (K : Set M)

/-- The **restriction of local homology to the points** of a subset `K` of a space `M`: the linear
map from `Hₙ(M, M − K; R)` to the product of the modules `Hₙ(M, M − x; R)` over the points `x` of
`K` that sends a class to the family of its images under the inclusions of pairs
`(M, M − K) → (M, M − x)`.

See more: Friedl, Algebraic Topology I–VI, Theorem 87.10 (i); May, A Concise Course in Algebraic
Topology
Original citation: Bredon, Topology and Geometry.
See more: standard notion (Miller, Lectures on Algebraic Topology, Lecture 32)
Convention: the values are all families, not only those that are continuous in `x`. -/
noncomputable def restrictToPoints :
    (relativeSingularHomologyFunctor R n).obj (pair M Kᶜ) →ₗ[R]
      ((x : K) → (relativeSingularHomologyFunctor R n).obj (pair M {x.1}ᶜ)) :=
  LinearMap.pi fun x => (localHomologyRestrict R M (Set.singleton_subset_iff.2 x.2) n).hom

end Published2.LocalHomology
