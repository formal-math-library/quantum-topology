import Canon.Lemmas.Links2.GroupTheory.FreePairs
import Canon.Published2.GroupTheory.FreePairs

/-!
# Tests for groups whose two-generator subgroups are free abelian or free

* These are the torsion-free groups in which two elements that do not commute are a basis of a free
  subgroup.
* Free groups and free abelian groups are of this kind.
* A finite group is of this kind only if it is trivial, and the group of the Klein bottle is not.
-/

namespace Published2.FreePairsSanity

open FreeGroup

variable {G : Type*} [Group G]

/-- These are the groups without torsion in which two elements that do not commute are a basis of a
free subgroup. -/
theorem hasFreePairs_iff : HasFreePairs G ↔
    IsMulTorsionFree G ∧ ∀ a b : G, ¬ Commute a b → Function.Injective (lift ![a, b]) :=
  Links.hasFreePairs_iff

/-- Free groups are of this kind. -/
theorem hasFreePairs_of_isFreeGroup [IsFreeGroup G] : HasFreePairs G := fun _ _ =>
  .inl inferInstance

/-- The torsion-free commutative groups are of this kind, and no others with commuting elements. -/
theorem hasFreePairs_iff_of_comm {A : Type*} [CommGroup A] :
    HasFreePairs A ↔ IsMulTorsionFree A :=
  hasFreePairs_iff.trans (and_iff_left fun a b h => absurd (mul_comm a b) h)

/-- A finite group is of this kind only if it is trivial. -/
theorem subsingleton_of_finite [Finite G] (h : HasFreePairs G) : Subsingleton G := by
  have := (hasFreePairs_iff.1 h).1
  exact ⟨fun a b => this.pow_left_injective (Nat.card_pos (α := G)).ne' (by simp)⟩

/-- In such a group an element other than `1` is not conjugate to its inverse. So the group of the
Klein bottle is not of this kind. -/
theorem eq_one_of_conj_eq_inv (h : HasFreePairs G) {a b : G} (hab : a * b * a⁻¹ = b⁻¹) : b = 1 := by
  obtain ⟨h1, h2⟩ := hasFreePairs_iff.1 h
  by_cases hc : Commute a b
  · rw [hc.eq, mul_inv_cancel_right] at hab
    exact h1.pow_left_injective two_ne_zero (by simp [pow_two, eq_inv_iff_mul_eq_one.1 hab])
  · exact absurd (@h2 a b hc (of 0 * of 1 * (of 0)⁻¹ * of 1) 1 (by simp [hab])) (by decide)

end Published2.FreePairsSanity
