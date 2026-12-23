/-
The regions of a link diagram.
-/
import Canon.Diagram.Isthmus

/-!
# The regions of a link diagram

The curves of a link diagram cut the sphere into regions.  A region is known from the corners
that it has at the crossings, which follow one another along its boundary, or is a side of a
component without crossings.

## Main definitions

* `Published3.LinkDiagram.Region D`: the regions of the diagram `D`.
* `Published3.LinkDiagram.regionAt D d`: the region with the corner `d`.
* `Published3.LinkDiagram.loopSide D j s`: the sides of the circle `j` without crossings.
-/

namespace Published3.LinkDiagram

open Diagram

/-- Two corners lie in one region when the closed walk around its boundary passes both. -/
def regionSetoid (D : PD) : Setoid D.Dart :=
  Equiv.Perm.SameCycle.setoid D.nextCorner

instance (D : PD) : DecidableRel (regionSetoid D).r := fun d e =>
  inferInstanceAs (Decidable (Equiv.Perm.SameCycle _ d e))

/-- The regions of the link diagram `D`: the connected components of the complement of its
curves.  The diagram lies on a closed surface with one sphere for each of its pieces; if it is
connected, this is the sphere of the plane, and the regions are those of the plane.  A region with
corners at the crossings is given by the closed walk around its boundary,
`Diagram.PD.nextCorner`, which leads from each corner to the next one.  The other regions are the
two sides of each component without crossings.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
See more: kuperberg-what-is-a-virtual-link p.1
Convention: a code is a diagram up to the places of its pieces, so every piece is taken on a sphere of its own. -/
def Region (D : PD) : Type :=
  Quotient (regionSetoid D) ⊕ Fin D.loops × Bool

instance (D : PD) : DecidableEq (Region D) :=
  fun (r s : Quotient (regionSetoid D) ⊕ Fin D.loops × Bool) =>
    decidable_of_iff (Sum.LiftRel Eq Eq r s)
      ⟨fun h => h.casesOn (congrArg _) (congrArg _), fun h => h ▸ r.rec (fun _ => .inl rfl)
        fun _ => .inr rfl⟩

instance (D : PD) : Fintype (Region D) :=
  inferInstanceAs (Fintype (Quotient (regionSetoid D) ⊕ Fin D.loops × Bool))

/-- The region of the link diagram `D` that contains a given corner.  The dart `(c, i)` names the
corner at the crossing `c` between the darts `(c, i - 1)` and `(c, i)`; its region lies on the
right of the arc that leaves `c` at `(c, i)`.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
Convention: the corners are named by the darts as for `Diagram.PD.nextCorner`. -/
def regionAt (D : PD) (d : D.Dart) : Region D :=
  Sum.inl (Quotient.mk _ d)

/-- The two sides of a component of the link diagram `D` without crossings, which is a circle. -/
def loopSide (D : PD) (j : Fin D.loops) (s : Bool) : Region D :=
  Sum.inr (j, s)

/-- Two corners lie in one region exactly when the walk around its boundary leads from the one to
the other. -/
theorem regionAt_eq_iff {D : PD} {d e : D.Dart} :
    regionAt D d = regionAt D e ↔ D.nextCorner.SameCycle d e :=
  Sum.inl_injective.eq_iff.trans Quotient.eq

/-- The sides of the components without crossings have no corner. -/
theorem regionAt_ne_loopSide {D : PD} (d : D.Dart) (j : Fin D.loops) (s : Bool) :
    regionAt D d ≠ loopSide D j s :=
  Sum.inl_ne_inr

/-- A region has a corner or is a side of a component without crossings. -/
theorem exists_regionAt_or_loopSide {D : PD} (r : Region D) :
    (∃ d, regionAt D d = r) ∨ ∃ j s, loopSide D j s = r := by
  rcases r with r | ⟨j, s⟩
  · exact r.inductionOn fun d => Or.inl ⟨d, rfl⟩
  · exact Or.inr ⟨j, s, rfl⟩

end Published3.LinkDiagram
