import Canon.Jacobi.TangleDiagram
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Anti-automorphisms of open Jacobi diagrams

A graph automorphism of a uni-trivalent graph permutes its vertices and half-edges and respects
incidence, with no condition on the cyclic orders at the trivalent vertices. It is an
anti-automorphism when it reverses the cyclic order at an odd number of trivalent vertices.
-/

namespace Jacobi.Diagram

variable {V L : Type*}

/-- A graph automorphism of the uni-trivalent graph `D`: a bijection of its vertices, trivalent
and univalent, with a bijection of its half-edges, respecting incidence: the image of a half-edge
sits at the image of its vertex, and the two halves of an edge go to the two halves of an edge.
Nothing is asked of the cyclic orders at the trivalent vertices. -/
structure Automorphism (D : Diagram V L) where
  /-- The bijection of the vertices. -/
  onVertex : Equiv.Perm (V ⊕ L)
  /-- The bijection of the half-edges. -/
  onHalfEdge : Equiv.Perm (HalfEdge V L)
  /-- The image of a half-edge sits at the image of its vertex. -/
  vertexOf_onHalfEdge : ∀ x, vertexOf (onHalfEdge x) = onVertex (vertexOf x)
  /-- The two halves of an edge go to the two halves of an edge. -/
  pair_onHalfEdge : ∀ x, D.pair (onHalfEdge x) = onHalfEdge (D.pair x)

/-- The half-edge that follows a half-edge in the cyclic order at its vertex: `(v, i)` is
followed by `(v, i + 1)`, and the half-edge of a leg by itself. -/
def next : HalfEdge V L → HalfEdge V L
  | Sum.inl (v, i) => Sum.inl (v, i + 1)
  | Sum.inr l => Sum.inr l

/-- The automorphism `φ` reverses the cyclic order at the trivalent vertex `v`: the cyclic order
`(v, 0), (v, 1), (v, 2)` at `v` is carried by `φ` to the opposite of the cyclic order at the
image of `v`. That is, the image of each half-edge at `v` follows the image of the next one. -/
def Automorphism.ReversesAt {D : Diagram V L} (φ : D.Automorphism) (v : V) : Prop :=
  ∀ i : Fin 3, next (φ.onHalfEdge (Sum.inl (v, i + 1))) = φ.onHalfEdge (Sum.inl (v, i))

/-- A graph automorphism `φ` of an open Jacobi diagram `D` is an *anti-automorphism* when the
number of trivalent vertices of `D` at which `φ` reverses the cyclic order is odd.
The diagram may be any finite uni-trivalent graph with a cyclic order at each trivalent vertex,
of any degree: that each connected component has a univalent vertex, as in an open Jacobi
diagram, is not used.
See more: cdm-vassiliev-book p.143 -/
def Automorphism.IsAnti {D : Diagram V L} (φ : D.Automorphism) : Prop :=
  Odd (Nat.card {v : V // φ.ReversesAt v})

end Jacobi.Diagram
