/-
Spaces with walls, their half-spaces, and the walls that separate two points.
-/
import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Spaces with walls

A wall of a set `X` is a partition of `X` into two parts, its two sides or half-spaces.  A space
with walls is a set with a family of walls such that only finitely many of them separate any two
given points.  Trees, CAT(0) cube complexes and Coxeter complexes are examples; the number of walls
that separate two points is the wall distance.

* `Published.GroupTheory.WallSpace`: spaces with walls.
* `Published.GroupTheory.WallSpace.halfSpace`: the half-spaces of a wall.
* `Published.GroupTheory.WallSpace.separating`: the walls that separate two points.
-/

universe u v

namespace Published.GroupTheory

/-- A *space with walls*, after Haglund and Paulin: a set `X` with a family of walls.  Each wall is
a partition of `X` into two parts, its sides, and any two points of `X` are separated by finitely
many walls, that is, lie on different sides of finitely many of them.

See more: standard notion (Haglund and Paulin, Simplicité de groupes d'automorphismes d'espaces à courbure négative, espaces à murs)
Convention: both sides of a wall are non-empty; the walls form a family, so that several of them may have the same sides, as for parallel hyperplanes without points between them. -/
structure WallSpace (X : Type u) where
  /-- The walls. -/
  Wall : Type v
  /-- The partition of the space into the sides of a wall: two points are related when they lie on
  the same side. -/
  sides : Wall → Setoid X
  /-- A wall has two sides. -/
  card_sides : ∀ w, Nat.card (Quotient (sides w)) = 2
  /-- Finitely many walls separate two points. -/
  finite_separating : ∀ x y, {w | ¬ sides w x y}.Finite

namespace WallSpace

variable {X : Type u} (W : WallSpace.{u, v} X)

/-- The *half-space* of the wall `w` on the side `s`: the set of the points that lie on this side of
the wall.

See more: standard notion (Haglund and Paulin, Simplicité de groupes d'automorphismes d'espaces à courbure négative, demi-espaces) -/
def halfSpace (w : W.Wall) (s : Quotient (W.sides w)) : Set X :=
  {x | Quotient.mk _ x = s}

/-- The walls that *separate* the points `x` and `y` of a space with walls: those for which `x` and
`y` lie on different sides.  Their number is the wall distance of `x` and `y`.

See more: standard notion (Haglund and Paulin, Simplicité de groupes d'automorphismes d'espaces à courbure négative, murs séparant deux points) -/
def separating (x y : X) : Set W.Wall :=
  {w | ¬ W.sides w x y}

end WallSpace

end Published.GroupTheory
