/-
Commutators of lifts along a homomorphism with central kernel.
-/
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# Commutators of lifts in a central extension

Let `p : E →* G` have central kernel.  The commutator of lifts of two elements depends only on
the elements; for commuting elements it lies in the kernel, does not change when both are
conjugated, is antisymmetric, and is multiplicative in each of them.

## Main statements

* `MonoidHom.commutatorElement_eq_of_map_eq`: the commutator depends only on the images.
* `MonoidHom.commutatorElement_eq_of_conj`: invariance under conjugation.
* `MonoidHom.commutatorElement_mul_left`: multiplicativity on a centraliser.
-/

open scoped commutatorElement

namespace MonoidHom

variable {E G : Type*} [Group E] [Group G] {p : E →* G}

/-- An element of a central kernel commutes with everything. -/
theorem commute_of_map_eq_one (hp : p.ker ≤ Subgroup.center E) {z : E} (hz : p z = 1) (a : E) :
    Commute z a :=
  (Subgroup.mem_center_iff.1 (hp hz) a).symm

/-- Conjugation by a lift depends only on the element lifted. -/
theorem conj_eq_of_map_eq (hp : p.ker ≤ Subgroup.center E) {m m' a : E} (h : p m = p m') :
    m * a * m⁻¹ = m' * a * m'⁻¹ := by
  have hz := commute_of_map_eq_one hp (z := m'⁻¹ * m) (by simp [h]) a
  calc m * a * m⁻¹ = m' * (m'⁻¹ * m * a) * (m'⁻¹ * m)⁻¹ * m'⁻¹ := by group
    _ = m' * a * m'⁻¹ := by rw [hz.eq]; group

/-- The commutator of lifts depends only on the elements lifted. -/
theorem commutatorElement_eq_of_map_eq (hp : p.ker ≤ Subgroup.center E) {a a' b b' : E}
    (ha : p a = p a') (hb : p b = p b') : ⁅a, b⁆ = ⁅a', b'⁆ := by
  have hz := commute_of_map_eq_one hp (z := a'⁻¹ * a) (by simp [ha])
  have hw := commute_of_map_eq_one hp (z := b'⁻¹ * b) (by simp [hb])
  obtain ⟨z, rfl⟩ : ∃ z, a = a' * z := ⟨a'⁻¹ * a, by group⟩
  obtain ⟨w, rfl⟩ : ∃ w, b = b' * w := ⟨b'⁻¹ * b, by group⟩
  rw [inv_mul_cancel_left] at hz hw
  have e₁ : ⁅a' * z, b' * w⁆ = a' * (z * (b' * w) * z⁻¹) * a'⁻¹ * (b' * w)⁻¹ := by
    rw [commutatorElement_def]; group
  have e₂ : a' * (b' * w) * a'⁻¹ * (b' * w)⁻¹ = a' * b' * (w * a'⁻¹) * w⁻¹ * b'⁻¹ := by group
  rw [e₁, (hz _).eq, mul_inv_cancel_right, e₂, (hw _).eq, ← mul_assoc, mul_inv_cancel_right,
    commutatorElement_def]

/-- The commutator of lifts of commuting elements lies in the kernel. -/
theorem map_commutatorElement_eq_one {a b : E} (h : Commute (p a) (p b)) : p ⁅a, b⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact h

/-- Conjugating both of two commuting elements keeps the commutator of their lifts. -/
theorem commutatorElement_eq_of_conj (hp : p.ker ≤ Subgroup.center E) {a a' b b' : E} (q : E)
    (h : Commute (p a) (p b)) (ha : p q * p a * (p q)⁻¹ = p a')
    (hb : p q * p b * (p q)⁻¹ = p b') : ⁅a', b'⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_eq_of_map_eq hp (a' := q * a * q⁻¹) (b' := q * b * q⁻¹)
    (by simp [ha]) (by simp [hb]), show ⁅q * a * q⁻¹, q * b * q⁻¹⁆ = q * ⁅a, b⁆ * q⁻¹ by
      simp only [commutatorElement_def]; group,
    (commute_of_map_eq_one hp (map_commutatorElement_eq_one h) q).symm.eq, mul_inv_cancel_right]

/-- The commutator of lifts is multiplicative in the first element, on a centraliser. -/
theorem commutatorElement_mul_left (hp : p.ker ≤ Subgroup.center E) {a b c : E}
    (hb : Commute (p b) (p c)) : ⁅a * b, c⁆ = ⁅b, c⁆ * ⁅a, c⁆ := by
  have e : ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
    simp only [commutatorElement_def]; group
  rw [e, ← (commute_of_map_eq_one hp (map_commutatorElement_eq_one hb) a).eq,
    mul_inv_cancel_right]

/-- The commutator of a lift of a product with an element commuting with every factor. -/
theorem commutatorElement_list_prod_left (hp : p.ker ≤ Subgroup.center E) {c κ : E} :
    ∀ {l : List E}, (∀ a ∈ l, Commute (p a) (p c) ∧ ⁅a, c⁆ = κ) → ⁅l.prod, c⁆ = κ ^ l.length
  | [], _ => by simp [commutatorElement_def]
  | a :: l, h => by
    have hl : ∀ b ∈ l, Commute (p b) (p c) ∧ ⁅b, c⁆ = κ := fun b hb => h b (List.mem_cons_of_mem a hb)
    have hprod : Commute (p l.prod) (p c) := by
      rw [map_list_prod]
      refine Commute.list_prod_left _ _ fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact (hl b hb).1
    rw [List.prod_cons, commutatorElement_mul_left hp hprod,
      commutatorElement_list_prod_left hp hl, (h a List.mem_cons_self).2, List.length_cons,
      pow_succ]

end MonoidHom
