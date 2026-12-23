import Canon.Jacobi.TangleSpace

/-!
# Terms of the relations between Jacobi diagrams

The STU relation `S = T - U` and the link relations are made of two operations on the univalent
vertices of a Jacobi diagram: two of them exchange their places, or the edge at one of them is
attached to the edge at the other. In proofs by induction on the number of univalent vertices the
relations are used that involve no diagram with more of them than a given number.

## Main definitions

* `Published2.JacobiRelation.exchangeLegs D p q`: the univalent vertices `p` and `q` exchange
  places.
* `Published2.JacobiRelation.attachLeg D p q hpq`: the edge at `q` is attached to the edge at `p`.
* `Published2.JacobiRelation.relationsAmong k κ P`: the span of the relations between diagrams of a
  class `P`.
-/

namespace Published2.JacobiRelation

open Jacobi

variable {S : Type}

/-- The Jacobi diagram in which the univalent vertices `p` and `q` have **exchanged their places**:
`p` now is where `q` was, on the skeleton or among the free legs, and `q` where `p` was, each with
its edge, and nothing else is changed. If `p` and `q` are the external vertices number `i` and
`i + 1` on a component of the skeleton, this is the action of the transposition `U_i = (i, i + 1)`,
and the new diagram is the diagram `U` of the STU relation in which the given one is `T`.

See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.31 -/
def exchangeLegs (D : TangleDiagram S) (p q : D.L) : TangleDiagram S :=
  D.permLegs (Equiv.swap p q)

/-- The Jacobi diagram in which the edge at the univalent vertex `q` has been **attached to the
edge at the univalent vertex `p`**: the free end of the edge at `q`, whose place is given up, is
glued to an interior point of the edge at `p`. This point becomes a trivalent vertex, with the
cyclic order: half-edge towards `p`, half-edge that comes from `q`, half-edge towards the rest of
the diagram. Nothing else is changed.

If `p` and `q` are free legs with one label, this is the term `D_p` of the link relation of `D` and
`q`. If they follow each other on a component of the skeleton, `p` first, it is the diagram `S` of
the STU relation `S = T - U` in which `D` is `T`.

See more: bar-natan-le-thurston-wheels p.10
See more: cdm-vassiliev-book p.128
See more: cdm-vassiliev-book p.156
See more: bar-natan-le-thurston-wheels p.10
See more: cdm-vassiliev-book p.157; entries p.6309 -/
def attachLeg (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q) : TangleDiagram S :=
  D.fuse p q hpq

/-- The span of the **relations among the diagrams of a class** `P`: in the space of formal
combinations of Jacobi diagrams, the subspace spanned by the antisymmetry, IHX, STU and link
relations that involve no diagram outside of `P`. If `P` consists of the diagrams with at most `n`
external vertices on a directed line, this is the space `I_n` by which the formal combinations of
such diagrams are divided.

Convention: the relations are those of `Jacobi.TangleSpace`, for a skeleton and colours of kinds `κ`, and identify diagrams that differ by the names of their vertices; in the source `P` bounds the number of external vertices, and the word ideal stands for the span.

See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.31 -/
noncomputable def relationsAmong (k : Type*) [CommRing k] (κ : S → SiteKind) (P : TangleDiagram S → Prop) :
    Submodule k (TangleDiagram S →₀ k) :=
  Submodule.span k {x ∈ TangleSpace.relators k κ | ∀ D ∈ x.support, P D}

end Published2.JacobiRelation
