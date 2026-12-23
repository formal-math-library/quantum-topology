/-
The grading of the space of open Jacobi diagrams by the degree and the number of legs.
-/
import Canon.Jacobi.TangleSpace

/-!
# The grading of the space of open Jacobi diagrams

The relations AS and IHX keep the numbers of univalent and of trivalent vertices of an open Jacobi
diagram.  The space `B` of open diagrams is therefore graded by the number of univalent vertices,
the legs, besides the grading by the degree, half the number of all vertices: it is the direct sum
of the spans `Bₙᑫ` of the diagrams with `q` legs and `2 n` vertices in total.

## Main definition

* `Published3.openPart k S n q`: the part `Bₙᑫ` of the space of open diagrams over `k` with legs of
  the colours `S`.
-/

noncomputable section

namespace Published3

open Jacobi

/-- The part `Bₙᑫ` of the **grading of the space of open Jacobi diagrams** over `k` by the degree
and the number of legs: the subspace spanned by the diagrams with `q` legs and `2 n` vertices in
total.  The space is the direct sum of these parts.  Legs are counted together, whatever their
colours.

See more: cdm-vassiliev-book p.144
Convention: any commutative ring `k` and any set `S` of colours, where the source has one colour. -/
def openPart (k : Type*) [CommRing k] (S : Type) (n q : ℕ) :
    Submodule k (TangleSpace k fun _ : S => SiteKind.asterisk) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, Fintype.card D.L = q ∧
    Fintype.card D.V + Fintype.card D.L = 2 * n ∧ x = TangleSpace.of k _ D}

end Published3

end
