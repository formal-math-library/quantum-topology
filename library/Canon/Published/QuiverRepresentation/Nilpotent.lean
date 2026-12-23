/-
Nilpotent representations of a quiver.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Nilpotent representations of a quiver

A representation of a quiver over a ring gives a module to every vertex and a linear map to every
arrow. It is the same as a functor from the category of paths of the quiver to the category of
modules, which sends a path to the composite of the maps of its arrows.

## Main definition

* `Published.QuiverRepresentation.IsNilpotent M`: all paths of some length act by zero on `M`.
-/

namespace Published.QuiverRepresentation

open CategoryTheory

/-- A representation `M` of a quiver over a ring `k` is nilpotent when there is a number `N` such
that every path of `N` arrows acts on `M` by zero. Then every longer path acts by zero, too.

See more: standard textbooks
Convention: a representation is a functor from the category of paths of the quiver to the `k`-modules; the quiver may be infinite and the modules need not be finitely generated. -/
def IsNilpotent {Q : Type*} [Quiver Q] {k : Type*} [Ring k] (M : Paths Q ⥤ ModuleCat k) : Prop :=
  ∃ N : ℕ, ∀ (a b : Paths Q) (p : a ⟶ b), Quiver.Path.length p = N → M.map p = 0

end Published.QuiverRepresentation
