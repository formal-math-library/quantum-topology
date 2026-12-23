import Canon.GroupCohomology.Cocycle3
import Canon.Published3.FusionCategory.FSymbolSystem
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The F-symbols of a pointed fusion category

The simple objects of the category `Vec_G^ω` of vector spaces graded by a finite group `G` are the
elements of `G`, with fusion given by the multiplication of `G`, and its associator is a 3-cocycle
`ω`.

## Main definition

* `Published3.pointedFSymbolSystem ω h`: the F-symbols of `Vec_G^ω`.
-/

universe u v

namespace Published3

variable {k : Type v} [CommRing k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- The **F-symbols of the pointed fusion category** `Vec_G^ω` of a finite group `G` and a
normalized 3-cocycle `ω`: the labels are the elements of `G`, the product of `a` and `b` is `a * b`,
and the F-symbol of `a`, `b`, `c` is `ω a b c` at the only trees that exist, with the inner labels
`a * b` and `b * c` and the total label `a * b * c`.

See more: bbcw-symmetry-fractionalization-defects p.125
Convention: the values of `ω` are units of any commutative ring. -/
def pointedFSymbolSystem (ω : G → G → G → kˣ) (hω : groupCohomology.IsNormalizedMulCocycle₃ ω) :
    FSymbolSystem k G where
  N a b c := a * b = c
  vacuum := 1
  F a b c d e f := if a * b = e ∧ b * c = f ∧ a * b * c = d then (ω a b c : k) else 0
  FInv a b c d f e := if a * b = e ∧ b * c = f ∧ a * b * c = d then (↑(ω a b c)⁻¹ : k) else 0
  vacuum_left a b := by rw [one_mul]
  vacuum_right a b := by rw [mul_one]
  F_support a b c d e f h := by
    obtain ⟨rfl, rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨rfl, rfl, rfl, (mul_assoc a b c).symm⟩
  FInv_support a b c d f e h := by
    obtain ⟨rfl, rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨rfl, rfl, rfl, (mul_assoc a b c).symm⟩
  F_mul_FInv a b c d e e' := by
    rw [Finset.sum_eq_single (b * c) (fun f _ hf => by rw [if_neg fun h => hf h.2.1.symm, zero_mul])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases h1 : a * b = e
    · subst h1
      by_cases h2 : a * b = e'
      · subst h2
        by_cases h3 : a * b * c = d <;> simp [h3]
      · simp [h2]
    · simp [h1]
  FInv_mul_F a b c d f f' := by
    rw [Finset.sum_eq_single (a * b) (fun e _ he => by rw [if_neg fun h => he h.1.symm, zero_mul])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases h1 : b * c = f
    · subst h1
      by_cases h2 : b * c = f'
      · subst h2
        by_cases h3 : a * (b * c) = d <;> simp [h3, mul_assoc]
      · simp [h2]
    · simp [h1]
  triangle a b c h := by
    rw [if_pos ⟨mul_one a, one_mul b, by rw [mul_one, h]⟩, hω.2, Units.val_one]
  pentagon a b c d e f g l k := by
    rw [Finset.sum_eq_single (b * c) (fun h _ hh => by
      rw [if_neg fun h' => hh h'.2.1.symm, zero_mul, zero_mul])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases h1 : a * b = f ∧ c * d = l ∧ a * b * c = g ∧ b * (c * d) = k ∧ a * b * c * d = e
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
      have := congrArg Units.val (hω.1 a b c d)
      simp only [Units.val_mul] at this
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    · rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, if_neg, if_neg]
      · rintro ⟨⟨⟨h2, -, h3⟩, -, h4, h5⟩, -, h6, -⟩
        exact h1 ⟨h2, h6, h3, by rw [← mul_assoc, h4], by rw [← h5, mul_assoc a b c]⟩
      · rintro ⟨⟨h2, h3, h4⟩, h5, h6, -⟩
        subst h5 h3
        exact h1 ⟨rfl, rfl, h2, h6, h4⟩
  exists_antiparticle a := ⟨a⁻¹, by
    rw [if_pos ⟨mul_inv_cancel a, inv_mul_cancel a, by rw [mul_inv_cancel, one_mul]⟩]
    exact (ω a a⁻¹ a).isUnit⟩

end Published3
