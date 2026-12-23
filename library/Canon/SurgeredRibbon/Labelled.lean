/-
The labelled ribbon graph of an extended surgered ribbon graph, after Walker, On Witten's
3-manifold invariants.
-/
import Canon.SurgeredRibbon.Basic
import Canon.Lemmas.SurgeredRibbon.Adjoin

/-!
# The labelled ribbon graph of an extended surgered ribbon graph

A direction and a label chosen on every surgery ribbon of a ribbon diagram with surgery ribbons
make the surgery ribbons ordinary closed ribbons.  Adjoined to the ribbon graph they form a
ribbon graph with the same source and target, and its isotopy class is the labelled ribbon
graph `(t; l)`.

## Main definitions

* `RibbonGraphB.ESRG.Rep.Labelling`: a direction and a label on every surgery ribbon.
* `RibbonGraphB.ESRG.Rep.Labelling.link`: the surgery ribbons so directed and labelled.
* `RibbonGraphB.ESRG.Rep.labelled`: the isotopy class `(t; l)`.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

namespace ESRG.Rep

/-- The type of the choices of a direction and of a label in the set `L` of objects of `C` on
every surgery ribbon of the ribbon diagram with surgery ribbons `R`: the ribbon diagrams without
ends and without coupons, with the colours of their ribbons in `L`, that do not meet the graph
of `R` and whose ribbons, stripped of their colours and directions, are the surgery ribbons
of `R`. -/
def Labelling (R : ESRG.Rep P A B) (L : Set C) : Type (max u v) :=
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty //
    R.graph.IsSurgeryLink R.ribbons Λ ∧ ∀ r, Λ.colouring.ribbon r ∈ L}

/-- The surgery ribbons of `R` with the directions and the labels of the choice `l`, as a ribbon
diagram without ends and without coupons. -/
def Labelling.link {R : ESRG.Rep P A B} {L : Set C} (l : R.Labelling L) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  l.1

/-- The labelled ribbon graph `(t; l)` of a ribbon diagram with surgery ribbons `R`, which
represents the extended surgered ribbon graph `t`, for a direction and a label of `L` chosen on
every surgery ribbon: the isotopy class of the ribbon diagrams from `A` to `B` that consist of
the ribbon graph of `R` and of its surgery ribbons, adjoined as ordinary closed ribbons with the
chosen directions and with the chosen labels as colours. It has the source and the target
of `R`.

Such a diagram is one whose figure is the union of the figure of the graph of `R` and of the
figure of the closed ribbons. The class is that of a diagram picked among them; there is one,
and all of them are isomorphic.

See more: standard textbooks
Convention: stated for a representative `R` of the extended surgered ribbon graph, with the directions and labels on the surgery ribbons of `R` itself, given as the closed ribbons of `RibbonGraphB.ESRG.Rep.Labelling`; any sets of colours of a monoidal category with right duals replace `R(L)` and `L`. -/
noncomputable def labelled (R : ESRG.Rep P A B) {L : Set C} (l : R.Labelling L) :
    Quot (Diagram.Isomorphic (A := A) (B := B)) :=
  Quot.mk _ (Classical.indefiniteDescription
    (fun E : Diagram A B => E.figure = R.graph.figure ⊔ l.link.figure)
    (R.graph.exists_figure_eq_sup l.link l.2.1.2.1)).1

end ESRG.Rep

end RibbonGraphB
