/-
Disjoint unions of link diagrams.
-/
import Canon.Diagram.Basic

/-!
# Disjoint unions of link diagrams

Diagrams drawn apart from one another form a diagram of the split union of their links.

* `Published.LinkDiagram.IsDisjointUnion E D`: the diagram `D` consists of the diagrams of the
  family `E`, drawn apart from one another.
-/

namespace Published.LinkDiagram

open Diagram

/-- The diagram `D` is the *disjoint union* of the diagrams `E i`, drawn apart from one another: a
bijection `e` matches the crossings of all the `E i` with the crossings of `D`, together with a
rotation `r` of the labels of the four ends at each crossing, so that an arc of `D` joins two ends
when they are the two ends of an arc of one of the `E i`, and the same strands pass over. The
components of `D` without crossings are those of all the `E i`.

See more: lipshitz-sarkar-khovanov-homology-detects p.25
Convention: any finite family of diagrams in place of two; the code of a diagram does not record in which faces of the others its pieces are drawn, so neither does the union. -/
def IsDisjointUnion {ι : Type*} [Fintype ι] (E : ι → PD) (D : PD) : Prop :=
  D.loops = ∑ i, (E i).loops ∧
    ∃ (e : (Σ i, (E i).Crossing) ≃ D.Crossing) (r : (Σ i, (E i).Crossing) → ZMod 4),
      (∀ i c j, D.edge (e ⟨i, c⟩, j + r ⟨i, c⟩) =
        (e ⟨i, ((E i).edge (c, j)).1⟩, ((E i).edge (c, j)).2 + r ⟨i, ((E i).edge (c, j)).1⟩)) ∧
      ∀ i c j, D.isOver (e ⟨i, c⟩, j + r ⟨i, c⟩) = (E i).isOver (c, j)

end Published.LinkDiagram
