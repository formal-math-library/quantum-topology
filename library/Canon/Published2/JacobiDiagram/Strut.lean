import Canon.Jacobi.Diagram
import Mathlib.Tactic.FinCases

/-!
# Struts and strutless graphs

A strut is an edge whose two ends are legs.  Since no other edge ends at these legs, a strut is a
connected component of the graph that contains it.

## Main definitions

* `Published2.JacobiDiagram.struts I`: the disjoint union of struts, one for each element of `I`.
* `Published2.JacobiDiagram.IsStrutless D`: no component of the graph `D` is a strut.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **disjoint union of struts**, one for each element of the finite set `I`.  The strut of `i`
is an edge that joins the legs `(i, 0)` and `(i, 1)`; there are no trivalent vertices.

See more: bgrt-aarhus-integral-rational p.13
See more: chm-functorial-lmo-invariant p.15
Convention: the legs have names instead of labels; for a set `I` of one element this is the strut. -/
def struts (I : Type*) [Finite I] : Diagram Empty (I × Fin 2) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl I) (Equiv.swap 0 1))
  pair_pair := by rintro (⟨v, _⟩ | ⟨i, e⟩) <;> simp
  pair_ne := by
    rintro (⟨v, _⟩ | ⟨i, e⟩)
    · exact v.elim
    · fin_cases e <;> simp

/-- A uni-trivalent graph is **strutless** when none of its connected components is a strut.  An
edge that joins two legs is a whole component, so this means that no edge joins two legs.

See more: bar-natan-le-thurston-wheels p.8
See more: bgrt-aarhus-integral-rational p.13
Convention: the graph may have components without legs. -/
def IsStrutless {V L : Type*} (D : Diagram V L) : Prop :=
  ∀ l l' : L, D.pair (Sum.inr l) ≠ Sum.inr l'

end Published2.JacobiDiagram
