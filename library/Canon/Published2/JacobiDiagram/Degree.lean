import Canon.Jacobi.TangleDiagram
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The degree and the closed components of a Jacobi diagram

A Jacobi diagram is a skeleton together with a vertex-oriented uni-trivalent graph `Γ`, some of
whose univalent vertices lie on the skeleton while the others are free legs. Its degree is half the
number of the vertices of `Γ`. Some authors allow connected components of `Γ` without univalent
vertices, others do not. Both notions concern `Γ` alone and are stated for it.

## Main definitions

* `Published2.JacobiDiagram.degree`: the degree.
* `Published2.JacobiDiagram.HasNoClosedComponent`: every component has a univalent vertex.
-/

namespace Published2.JacobiDiagram

variable {V L : Type*}

/-- The **degree** of a Jacobi diagram with the graph `Γ`: half the number of the vertices of `Γ`,
the trivalent vertices `V` and the univalent vertices `L` counted together. A univalent vertex may
lie on the skeleton or be a free leg. Components of `Γ` without univalent vertices are allowed. The
number of vertices is finite and even, so the half is a natural number.

See more: bar-natan-le-thurston-wheels p.7
See more: cdm-vassiliev-book p.142
Convention: Jacobi diagrams are finite; infinitely many vertices count as `0`. -/
noncomputable def degree (_Γ : Jacobi.Diagram V L) : ℕ :=
  (Nat.card V + Nat.card L) / 2

/-- A Jacobi diagram with the graph `Γ` **has no closed component**: every connected component of
`Γ`, the skeleton being left out, has a univalent vertex, that is, a vertex on the skeleton or a
free leg.

See more: cdm-vassiliev-book p.141
See more: cdm-vassiliev-book p.155
Convention: a component is given by one of its trivalent vertices, since one without trivalent vertices is an edge with two univalent ends. -/
def HasNoClosedComponent (Γ : Jacobi.Diagram V L) : Prop :=
  ∀ v : V, ∃ l : L, Γ.Linked (Sum.inl v) (Sum.inr l)

end Published2.JacobiDiagram
