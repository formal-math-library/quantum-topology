/-
The finitary symmetric group of a set.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Finite.Basic

/-!
# The finitary symmetric group

The permutations of a set that move only finitely many points form a group.  For the natural numbers
it is the infinite symmetric group `S_∞`, the increasing union of the finite symmetric groups.

## Main definition

* `Published2.finitarySymmetricGroup α`: the finitary symmetric group of `α`.
-/

namespace Published2

/-- The *finitary symmetric group* of `α`: the permutations of `α` that move only finitely many
points.  For `α = ℕ` it is the infinite symmetric group `S_∞`.

See more: banica-principles-operator-algebras p.279 -/
def finitarySymmetricGroup (α : Type*) : Subgroup (Equiv.Perm α) where
  carrier := {σ | {x | σ x ≠ x}.Finite}
  one_mem' := by simp
  mul_mem' {σ τ} hσ hτ := (hσ.union hτ).subset fun x hx => by
    by_contra h
    obtain ⟨h₁, h₂⟩ : σ x = x ∧ τ x = x := by simpa using h
    exact hx (by rw [Equiv.Perm.mul_apply, h₂, h₁])
  inv_mem' {σ} hσ := hσ.subset fun x hx h => hx (by rw [Equiv.Perm.inv_eq_iff_eq, h])

end Published2
