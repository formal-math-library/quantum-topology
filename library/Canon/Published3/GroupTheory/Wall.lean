/-
Walls of a set: crossing walls, and the half-space that a wall separates from a point.
-/
import Mathlib.Data.Set.Basic

/-!
# Walls

A wall of a set is a partition of it into two half-spaces.  A set with walls such that finitely many
of them separate any two points is a wallspace; the crossing walls span the cubes of its dual cube
complex.

## Main definitions

* `Published3.WallsCross U V`: the walls with the half-spaces `U` and `V` cross.
* `Published3.farHalfSpace U x`: the half-space of a wall that does not contain `x`.
-/

namespace Published3

/-- Two walls of a set **cross** when each half-space of one meets each half-space of the other: all
four combinations of their sides are realised by points.

See more: F. Haglund and F. Paulin, Simplicité de groupes d'automorphismes d'espaces à courbure négative
Convention: a wall, the partition into a subset and its complement, is given by one of its half-spaces, and it does not matter by which. -/
def WallsCross {X : Type*} (U V : Set X) : Prop :=
  (U ∩ V).Nonempty ∧ (U ∩ Vᶜ).Nonempty ∧ (Uᶜ ∩ V).Nonempty ∧ (Uᶜ ∩ Vᶜ).Nonempty

/-- The **half-space beyond a wall** as seen from the point `x`: the half-space of the wall that
does not contain `x`, which consists of the points that the wall separates from `x`.

See more: F. Haglund and F. Paulin, Simplicité de groupes d'automorphismes d'espaces à courbure négative
Convention: the wall, the partition into a subset and its complement, is given by one of its half-spaces, and it does not matter by which. -/
def farHalfSpace {X : Type*} (U : Set X) (x : X) : Set X :=
  {y | ¬(y ∈ U ↔ x ∈ U)}

end Published3
