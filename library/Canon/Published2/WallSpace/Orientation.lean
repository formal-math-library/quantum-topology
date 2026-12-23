/-
Consistent orientations of the walls of a space with walls.
-/
import Canon.Published.GroupTheory.WallSpace

/-!
# Consistent orientations of walls

To orient the walls of a space is to choose a half-space of each.  The orientation is consistent if
the chosen half-spaces meet in pairs, so that no two of them face away from each other.  Sageev's
cube complex dual to the walls has its vertices among these orientations.

## Main definitions

* `Published2.WallSpace.IsConsistent W σ`: the sides `σ` orient the walls of `W` consistently.
-/

universe u v

namespace Published2.WallSpace

open Published.GroupTheory

/-- A choice of a side `σ w` of each wall is a **consistent orientation** of the walls, also called
an ultrafilter, if any two of the chosen half-spaces have a point in common.  This says that with a
half-space every larger half-space is chosen.  Each point of the space gives such an orientation, by
the half-spaces around it.

Original citation: Sageev, Ends of group pairs and non-positively curved cube complexes.
See more: standard notion (Nica, Cubulating spaces with walls, arXiv:math/0309001, Definition 4.2, vertices of
the dual cube complex (after Sageev, 1995); Roller, Poc sets, median algebras and group actions,
ultrafilters; Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, 8.3)
Convention: no finiteness is asked, so ends of the walls are included. -/
def IsConsistent {X : Type u} (W : WallSpace.{u, v} X) (σ : ∀ w, Quotient (W.sides w)) : Prop :=
  ∀ v w, (W.halfSpace v (σ v) ∩ W.halfSpace w (σ w)).Nonempty

end Published2.WallSpace
