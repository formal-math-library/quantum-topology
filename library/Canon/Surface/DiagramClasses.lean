/-
The set of isotopy classes of even simple diagrams of a punctured surface.
-/
import Canon.Surface.Even
import Canon.Surface.PeripheralSimpleDiagram

/-!
# Classes of even simple diagrams

Let `F` be a punctured surface, a surface with finitely many of its points removed.  A simple
diagram of `F` is a finite union of pairwise disjoint loops none of which bounds a disc; the
empty diagram is one.  Frohman, Kania-Bartoszynska and Lê write `S` for the set of isotopy
classes of simple diagrams of `F`, and `S^ev` for the subset of the classes of the even simple
diagrams, those whose geometric intersection number with every loop of `F` is even.  The classes
of the peripheral simple diagrams (`Surface.IsPeripheralSimpleDiagram`), those all of whose
loops go once around a puncture, the empty diagram included, lie in `S^ev`: on a punctured
surface a peripheral loop can be pushed towards its puncture, off any given loop.

The set `S` is written out here as the quotient of the simple diagrams of `X`
(`Surface.IsMulticurve`) by isotopy through embeddings (`Surface.IsotopicB`); the surface is a
bare topological space `X`.

## Main definitions

* `Surface.evenDiagramClasses X`: the set `S^ev` of classes of even simple diagrams of `X`.
-/

namespace Surface

variable (X : Type*) [TopologicalSpace X]

/-- The set `S^ev` of the isotopy classes of the *even* simple diagrams of a space `X` (in the
source: a punctured surface, that is, a surface without finitely many of its points), as a
subset of the set `S` of all isotopy classes of simple diagrams of `X`.  A simple diagram is a
finite union of pairwise disjoint loops none of which bounds a disc, the empty diagram included;
it is even when its geometric intersection number with every loop of `X` is an even number.  A
class lies in `S^ev` when it is the class of an even simple diagram.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7
Convention: the punctured surface is a bare topological space and loops are topological circles; `S` is written out as the quotient of the simple diagrams by isotopy through embeddings, and evenness is `Surface.IsEvenDiagram`, whose intersection numbers are least numbers of common points after isotopies of the space with compact support. -/
def evenDiagramClasses :
    Set (Quot fun C D : {C : Set X // IsMulticurve C} => IsotopicB (C : Set X) D) :=
  {c | ∃ α : Set X, (∃ h : IsMulticurve α, Quot.mk _ ⟨α, h⟩ = c) ∧ IsEvenDiagram α}

end Surface
