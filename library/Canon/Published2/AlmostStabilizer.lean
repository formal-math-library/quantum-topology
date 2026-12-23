/-
The elements of a group that move only finitely many points of a set out of it or into it.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# The almost stabiliser of a set

Two subsets of a set are almost equal if they differ by finitely many elements. A group that acts on
the set permutes the classes of almost equal subsets, and the almost stabiliser of a subset is the
stabiliser of its class. For the action of a group on itself these are the elements under which a
subset of the group is almost invariant, as in the theory of ends of groups.

## Main definitions

* `Published2.AlmostStabilizer.almostStabilizer G S`: the almost stabiliser of `S` in `G`.
-/

open scoped Pointwise symmDiff

namespace Published2.AlmostStabilizer

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- The **almost stabiliser** of a subset `S` of a set on which the group `G` acts: the subgroup of
the elements `g` such that `g • S` and `S` are almost equal, that is, differ by finitely many
elements.

See more: standard textbooks -/
def almostStabilizer (S : Set X) : Subgroup G where
  carrier := {g | ((g • S) ∆ S).Finite}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have h₁ : (g • (h • S) ∆ S).Finite := hh.image (g • ·)
    rw [Set.smul_set_symmDiff, smul_smul] at h₁
    exact (h₁.union hg).subset (symmDiff_triangle _ _ _)
  inv_mem' {g} hg := by
    have h : (g⁻¹ • (g • S) ∆ S).Finite := hg.image (g⁻¹ • ·)
    rwa [Set.smul_set_symmDiff, inv_smul_smul, symmDiff_comm] at h

end Published2.AlmostStabilizer
