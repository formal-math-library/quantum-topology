/-
Tests for Mochizuki's cocycle of the dihedral quandle.
-/
import Canon.Algebra.Quandle.DihedralCocycle
import Canon.Published2.DihedralQuandle.ThreeCocycle
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Basic

/-!
# Tests for Mochizuki's cocycle of the dihedral quandle

* It is a quandle three-cocycle for every order `n`.
* Its value on the cycle of the torus link `T(2, n)` is `-1`, so it is no coboundary for `n > 1`.
* For a prime `n` it differs by a coboundary from Mochizuki's formula.
* For `n = 3` its inverse has the class of the cocycle that tells the two trefoils apart.
-/

namespace Published2.DihedralQuandle.ThreeCocycleSanity

open Quandles

variable {n : ℕ} [NeZero n]

/-- The integer in the formula, without the division. -/
theorem exists_carry (y z : ZMod n) : ∃ c : ℤ, (y.val + (2 * z - y).val - 2 * z.val : ℤ) = n * c ∧
    ∀ x, threeCocycle x y z = (x - y) * c := by
  have h : (n : ℤ) ∣ (y.val + (2 * z - y).val - 2 * z.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  rw [threeCocycle, hc, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne n)]

/-- The cocycle equation, written additively. -/
theorem threeCocycle_add (p q r s : ZMod n) :
    threeCocycle p q r + threeCocycle (2 * r - p) (2 * r - q) s + threeCocycle p r s =
      threeCocycle (2 * q - p) r s + threeCocycle p q s +
        threeCocycle (2 * s - p) (2 * s - q) (2 * s - r) := by
  obtain ⟨c₁, h₁, e₁⟩ := exists_carry q r
  obtain ⟨c₂, h₂, e₂⟩ := exists_carry (2 * r - q) s
  obtain ⟨c₃, h₃, e₃⟩ := exists_carry r s
  obtain ⟨c₄, h₄, e₄⟩ := exists_carry q s
  obtain ⟨c₅, h₅, e₅⟩ := exists_carry (2 * s - q) (2 * s - r)
  rw [show 2 * (2 * s - r) - (2 * s - q) = 2 * s - (2 * r - q) by ring] at h₅
  have h : c₁ - c₂ + 2 * c₃ - c₄ + c₅ = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n)
    linear_combination h₂ - h₁ - 2 * h₃ + h₄ - h₅
  have h' : (c₁ - c₂ + 2 * c₃ - c₄ + c₅ : ZMod n) = 0 := by
    exact_mod_cast congrArg (Int.cast (R := ZMod n)) h
  rw [e₁, e₂, e₃, e₃, e₄, e₅]
  linear_combination (p - q) * h'

/-- The function is a three-cocycle of the dihedral quandle. -/
theorem isThreeCocycle : Quandle.IsThreeCocycle (X := Quandle.Dihedral n)
    fun x y z => Multiplicative.ofAdd (threeCocycle (n := n) x y z) := by
  refine ⟨fun (a b : ZMod n) => ⟨?_, ?_⟩, fun (p q r s : ZMod n) =>
    congrArg Multiplicative.ofAdd (threeCocycle_add p q r s)⟩
  · obtain ⟨c, -, h⟩ := exists_carry a b
    exact congrArg Multiplicative.ofAdd ((h a).trans (by rw [sub_self, zero_mul]))
  · obtain ⟨c, hc, h⟩ := exists_carry b b
    have : c = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n)
      rw [← hc, show 2 * b - b = b by ring]
      ring
    exact congrArg Multiplicative.ofAdd ((h a).trans (by rw [this, Int.cast_zero, mul_zero]))

/-! ### The cohomology class -/

/-- The coboundary of a function of two variables on the dihedral quandle. -/
def coboundary (f : ZMod n → ZMod n → ZMod n) (x y z : ZMod n) : ZMod n :=
  f x z - f (2 * y - x) z - f x y + f (2 * z - x) (2 * z - y)

/-- Colour the arcs of the torus link `T(2, n)` by `0, …, n - 1`, in their order, and the region between
its strands and the outside by `c`: the sum of the values of the cocycle at the crossings is `-1`. -/
theorem sum_torusLink [Fact (1 < n)] (c : ZMod n) : ∑ i, threeCocycle c i (i + 1) = -1 := by
  let e : ZMod n → ℤ := fun i => if i = -1 then -1 else 0
  have he : ∀ i : ZMod n, ((i + 1).val : ℤ) = i.val + 1 + n * e i := fun i => by
    have h := ZMod.val_add i 1
    rw [ZMod.val_one] at h
    have hi := i.val_lt
    by_cases hn : i.val + 1 < n
    · have : i ≠ -1 := by
        rintro rfl
        rw [neg_add_cancel, ZMod.val_zero, Nat.mod_eq_of_lt hn] at h
        omega
      simp only [e, if_neg this]
      rw [h, Nat.mod_eq_of_lt hn]
      push_cast
      ring
    · have hn' : i.val + 1 = n := by omega
      rw [hn', Nat.mod_self] at h
      have : i = -1 := eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).1 h)
      simp only [e, if_pos this, h]
      push_cast [← hn']
      ring
  have hc : ∀ i : ZMod n, threeCocycle c i (i + 1) = (c - i) * (e (i + 1) - e i : ℤ) := fun i => by
    obtain ⟨a, ha, h⟩ := exists_carry i (i + 1)
    have : a = e (i + 1) - e i := by
      refine mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n) ?_
      rw [← ha, show 2 * (i + 1) - i = i + 1 + 1 by ring, he (i + 1), he i]
      ring
    rw [h, this]
  have h1 : ∑ i : ZMod n, (c - i) * (e (i + 1) : ZMod n) =
      ∑ i : ZMod n, (c - (i - 1)) * (e i : ZMod n) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i => (c - (i - 1)) * (e i : ZMod n)]
    simp
  simp only [hc, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [h1, ← Finset.sum_sub_distrib]
  have h2 : ∀ i : ZMod n, (c - (i - 1)) * (e i : ZMod n) - (c - i) * (e i : ZMod n) =
      if i = -1 then -1 else 0 := fun i => by
    simp only [e]
    split_ifs <;> push_cast <;> ring
  simp [h2]

/-- The sum for the torus knot `T(2, 5)`. -/
theorem sum_five : ∑ i : ZMod 5, threeCocycle 2 i (i + 1) = 4 := by decide

/-- The cocycle is no coboundary. -/
theorem ne_coboundary [Fact (1 < n)] (f : ZMod n → ZMod n → ZMod n) :
    (threeCocycle (n := n)) ≠ coboundary f := by
  intro h
  have h0 : ∑ i : ZMod n, coboundary f 0 i (i + 1) = 0 := by
    have h1 := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i => f 0 i
    have h2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i => f (2 * i - 0) (i + 1)
    simp only [coboundary, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
    simp only [Equiv.coe_addRight]
    have h3 : ∀ i : ZMod n, 2 * (i + 1) - i = i + 1 + 1 := fun i => by ring
    simp only [h3]
    ring
  rw [← h, sum_torusLink] at h0
  exact neg_ne_zero.2 one_ne_zero h0

/-- For a prime `p` the cocycle differs by a coboundary from Mochizuki's cocycle
`(x - y) (y ^ p + (2 z - y) ^ p - 2 z ^ p) / p`. -/
theorem exists_mochizuki (p : ℕ) [Fact p.Prime] : ∃ f : ZMod p → ZMod p → ZMod p, (∀ x, f x x = 0) ∧
    ∀ x y z : ZMod p, threeCocycle x y z =
      (x - y) * (((y.val ^ p + (2 * z.val - y.val) ^ p - 2 * z.val ^ p : ℤ) / p : ℤ) : ZMod p) +
        coboundary f x y z := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : ∀ y : ZMod p, ∃ l : ℤ, (y.val : ℤ) ^ p - y.val = p * l := fun y => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.pow_card, sub_self]
  choose l hl using hl
  refine ⟨fun x y => (x - y) * l y, fun x => by simp, fun x y z => ?_⟩
  obtain ⟨c, hc, h⟩ := exists_carry y z
  have hw : (p : ℤ) ∣ (2 * z.val - y.val) - (2 * z - y).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := dvd_sub_pow_of_dvd_sub hw 1
  rw [pow_one] at hk
  have hM : (y.val ^ p + (2 * z.val - y.val) ^ p - 2 * z.val ^ p : ℤ) =
      p * (l y + l (2 * z - y) - 2 * l z + c + p * k) := by
    linear_combination hk + hl y + hl (2 * z - y) - 2 * hl z + hc
  rw [h, hM, Int.mul_ediv_cancel_left _ hp]
  push_cast
  rw [ZMod.natCast_self, coboundary]
  ring

/-- For `n = 3` the inverse of the cocycle has the class of the cocycle `Quandle.dihedralThreeCocycle`,
which tells the two trefoils apart. -/
theorem exists_dihedralThreeCocycle : ∃ f : ZMod 3 → ZMod 3 → ZMod 3, (∀ x, f x x = 0) ∧
    ∀ x y z : ZMod 3, (Quandle.dihedralThreeCocycle x y z).toAdd =
      -threeCocycle x y z + coboundary f x y z :=
  ⟨![![0, 0, 0], ![2, 0, 2], ![1, 2, 0]], by decide, by decide⟩

end Published2.DihedralQuandle.ThreeCocycleSanity
