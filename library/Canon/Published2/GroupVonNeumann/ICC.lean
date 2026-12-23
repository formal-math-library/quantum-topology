/-
Groups with infinite conjugacy classes.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Set.Finite.Basic

/-!
# Groups with infinite conjugacy classes

These are the groups whose von Neumann algebra is a factor.

## Main definitions

* `Published2.GroupVonNeumann.IsICC G`: every element of `G` other than `1` has infinitely many
  conjugates.
-/

namespace Published2.GroupVonNeumann

universe u

/-- A group `G` is an ICC group, or has infinite conjugacy classes, when every element of `G` other
than the neutral one has infinitely many conjugates.

See more: banica-principles-operator-algebras p.229; jones-morrison-snyder-index-5 p.6
Convention: the trivial group is an ICC group, since it has no element other than `1`. -/
def IsICC (G : Type u) [Group G] : Prop :=
  ∀ h : G, h ≠ 1 → (conjugatesOf h).Infinite

end Published2.GroupVonNeumann
