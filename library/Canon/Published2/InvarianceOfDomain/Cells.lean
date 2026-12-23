/-
Embedded cells and spheres in a topological space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cells and spheres in a space

A cell, or disc, in a topological space is a subset homeomorphic to a closed Euclidean ball, and a
sphere in it is a subset homeomorphic to a Euclidean unit sphere.  No tameness is asked: these are
the images of arbitrary embeddings of the ball and of the sphere.

## Main definitions

* `Published2.InvarianceOfDomain.IsCell k s`: the subset `s` is a `k`-cell.
* `Published2.InvarianceOfDomain.IsSphere k s`: the subset `s` is a `k`-sphere.
-/

namespace Published2.InvarianceOfDomain

variable {X : Type*} [TopologicalSpace X]

/-- The subset `s` of the space `X` is a *`k`-cell*, also called an embedded disc of dimension `k`:
with the topology of a subspace it is homeomorphic to the closed unit ball `Dᵏ` of `ℝᵏ`, so it is
the image of an embedding of `Dᵏ` into `X`.  The `0`-cells are the sets with one point.

Original citation: Hatcher, Algebraic Topology, Proposition 2B.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 3 §2, before Lemma 3.6; Corollary
3.7 -/
def IsCell (k : ℕ) (s : Set X) : Prop :=
  Nonempty (s ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)

/-- The subset `s` of the space `X` is a *`k`-sphere* in `X`: with the topology of a subspace it is
homeomorphic to the unit sphere `Sᵏ` of `ℝᵏ⁺¹`, so it is the image of an embedding of `Sᵏ` into
`X`.  The `0`-spheres are the discrete sets with two points.

Original citation: Hatcher, Algebraic Topology, Proposition 2B.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 3 §2, before Lemma 3.6; Corollary
3.7 -/
def IsSphere (k : ℕ) (s : Set X) : Prop :=
  Nonempty (s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

end Published2.InvarianceOfDomain
