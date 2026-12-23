/-
The arc graph of a punctured surface.
-/
import Canon.Teichmuller.IdealArc
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# The arc graph

The vertices of the arc graph of a punctured surface are the ideal arcs up to isotopy, and two of
them are joined when they can be made disjoint.  How often two arcs have to meet is their geometric
intersection number.  The surface is given by its inclusion in the closed surface, as in
`Canon.Teichmuller.IdealArc`.

## Main definitions

* `Published2.ArcGraph.intersectionNumber a b`: the geometric intersection number of two classes of
  arcs.
* `Published2.ArcGraph.InMinimalPosition A B`: two arcs meet as rarely as their classes allow.
* `Published2.ArcGraph.ArcClass ι`: the ideal arcs up to isotopy.
* `Published2.ArcGraph.arcGraph ι`: the arc graph.
-/

namespace Published2.ArcGraph

open Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The *geometric intersection number* of two isotopy classes of arcs: the least number of common
points of an arc of the class `a` and an arc of the class `b`.

See more: hpw-slim-unicorns-uniform p.2
Convention: the value lies in `ℕ∞`; an isotopy may turn the end of an arc about a puncture, where `Surface.geometricIntersection` allows compact supports alone and can be larger. -/
noncomputable def intersectionNumber (a b : IsotopyClass S) : ℕ∞ :=
  ⨅ (A : Set S) (B : Set S) (_ : IsotopyClass.mk A = a ∧ IsotopyClass.mk B = b), (A ∩ B).encard

/-- Two arcs are *in minimal position* when they have finitely many common points, and no two arcs
isotopic to them have fewer.

See more: hpw-slim-unicorns-uniform p.2 -/
def InMinimalPosition (A B : Set S) : Prop :=
  (A ∩ B).Finite ∧ (A ∩ B).encard = intersectionNumber (IsotopyClass.mk A) (IsotopyClass.mk B)

variable (ι : S → Sbar)

/-- The isotopy classes of ideal arcs of the surface `S`, with the inclusion `ι` in the closed
surface: the vertices of the arc graph.

See more: hpw-slim-unicorns-uniform p.2
See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: the source has a compact surface and arcs whose ends may slide along its boundary; here every boundary curve is a puncture. -/
def ArcClass : Type _ :=
  {c : IsotopyClass S // ∃ A, IsIdealArc ι A ∧ IsotopyClass.mk A = c}

/-- The *arc graph* of a punctured surface: its vertices are the isotopy classes of ideal arcs, and
two different classes are joined when they have disjoint members. It is the graph of the edges of
the arc complex.

See more: hpw-slim-unicorns-uniform p.2
See more: fomin-shapiro-thurston-triangulated-surfaces p.8 -/
def arcGraph : SimpleGraph (ArcClass ι) where
  Adj a b := a ≠ b ∧ ∃ A B : Set S, IsotopyClass.mk A = a.1 ∧ IsotopyClass.mk B = b.1 ∧ Disjoint A B
  symm := ⟨fun _ _ ⟨hne, A, B, hA, hB, h⟩ => ⟨hne.symm, B, A, hB, hA, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Published2.ArcGraph
