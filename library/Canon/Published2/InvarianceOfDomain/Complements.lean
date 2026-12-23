/-
Subsets whose complements have the homology known from discs and spheres in a sphere.
-/
import Canon.AlgebraicTopology.HomologySphere

/-!
# The homology of the complement of a subset

In the sphere `Sⁿ` the complement of every embedded disc has the homology of a point, and the
complement of every embedded `k`-sphere, `k < n`, has the homology of a sphere of dimension
`n - k - 1`, however wildly the disc or the sphere is embedded.  For `k = n - 1` the second fact is
the Jordan–Brouwer separation theorem.  This file has the two properties of a subset.

## Main definitions

* `Published2.InvarianceOfDomain.HasAcyclicComplement K`: the complement of `K` has the homology of
  a point.
* `Published2.InvarianceOfDomain.HasSphericalComplement d K`: the complement of `K` has the homology
  of the sphere of dimension `d`.
-/

open AlgebraicTopology

universe u

namespace Published2.InvarianceOfDomain

variable {S : Type u} [TopologicalSpace S]

/-- The subset `K` of the space `S` has an *acyclic complement*: the complement `S ∖ K` has the
integral singular homology of a point, so that it is nonempty and its reduced homology vanishes in
all degrees.  This holds for the image of every embedding of a disc into a sphere `Sⁿ`.

Original citation: Hatcher, Algebraic Topology, Proposition 2B.1.
See more: Møller, From singular chains to Alexander Duality, Lemma 3.6
Convention: a property of a subset of any space, which the standard proposition states for the embedded discs in a sphere. -/
def HasAcyclicComplement (K : Set S) : Prop :=
  HasHomologyOfPoint ℤ ↥Kᶜ

/-- The subset `K` of the space `S` has a *spherical complement* of dimension `d`: the complement
`S ∖ K` has the integral singular homology of the sphere `Sᵈ`, so that it is nonempty and its
reduced homology is infinite cyclic in degree `d` and vanishes in all other degrees.  This holds
with `d = n - k - 1` for the image of every embedding of the sphere `Sᵏ` into `Sⁿ`, `k < n`.

Original citation: Hatcher, Algebraic Topology, Proposition 2B.1.
See more: Møller, From singular chains to Alexander Duality, Corollary 3.7
Convention: a property of a subset of any space, which the standard proposition states for the embedded spheres of smaller dimension in a sphere. -/
def HasSphericalComplement (d : ℕ) (K : Set S) : Prop :=
  HasHomologyOfSphere ℤ d ↥Kᶜ

end Published2.InvarianceOfDomain
