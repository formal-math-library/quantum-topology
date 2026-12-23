/-
Tests for the standard 3-cocycle of a cyclic group and its inflations.
-/
import Canon.Published.TwistedDouble.InflatedCocycle
import Mathlib

/-!
# Tests for the standard 3-cocycle of a cyclic group and its inflations

* `κ (1, -1, 1) = exp (2 π i / n)`, and `κ (j, k, l) = 1` when `[j] + [k] < n`. On the group of
  order two `κ (a, b, c) = (-1) ^ (a b c)`.
* `κ` is normalized and its `n`-th power is trivial. The power `κ ^ u` is a coboundary exactly when
  `n` divides `u`: the class of `κ` has order `n`.
* An inflated cocycle is trivial on the kernel of the projection.
-/

namespace Published.TwistedDouble

namespace InflatedCocycleSanity

open Complex groupCohomology Multiplicative

section Cyclic

variable (n : ℕ) [NeZero n]

/-- The value of the cocycle as a complex number. -/
theorem cyclicCocycle_apply (j k l : ZMod n) :
    ((cyclicCocycle n).1 (ofAdd j) (ofAdd k) (ofAdd l) : ℂ) =
      exp (2 * Real.pi * I / n ^ 2 * (l.val * (j.val + k.val - (j + k).val))) :=
  rfl

/-- Value. The cocycle is trivial where the addition of the first two arguments has no carry. -/
theorem cyclicCocycle_eq_one {j k : ZMod n} (h : j.val + k.val < n) (l : ZMod n) :
    (cyclicCocycle n).1 (ofAdd j) (ofAdd k) (ofAdd l) = 1 := by
  ext
  rw [cyclicCocycle_apply, ZMod.val_add_of_lt h]
  push_cast
  simp

/-- Value. Where the addition of the first two arguments has a carry, the cocycle is the power of
`exp (2 π i / n)` whose exponent is the third argument. -/
theorem cyclicCocycle_eq_pow {j k : ZMod n} (h : n ≤ j.val + k.val) (l : ZMod n) :
    ((cyclicCocycle n).1 (ofAdd j) (ofAdd k) (ofAdd l) : ℂ) =
      exp (2 * Real.pi * I / n) ^ l.val := by
  have hc : j.val + k.val = (j + k).val + n * 1 := by
    rw [mul_one]
    exact ZMod.val_add_val_of_le h
  rw [cyclicCocycle_apply, exp_eq_pow_carry n _ _ _ _ hc, mul_one]

/-- Value. `κ (-1, 1, 1) = exp (2 π i / n)` for `n ≥ 2`. -/
theorem cyclicCocycle_neg_one (hn : 2 ≤ n) :
    ((cyclicCocycle n).1 (ofAdd (-1)) (ofAdd 1) (ofAdd 1) : ℂ) = exp (2 * Real.pi * I / n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : Fact (1 < m + 2) := ⟨by omega⟩
  have h1 : (1 : ZMod (m + 2)).val = 1 := ZMod.val_one _
  have h2 : (-1 : ZMod (m + 2)).val = m + 1 := ZMod.val_neg_one _
  rw [cyclicCocycle_eq_pow (m + 2) (by rw [h1, h2]), h1, pow_one]

/-- Value. On the group of order two the cocycle takes the value `-1` at `(1, 1, 1)`. -/
theorem cyclicCocycle_two : (cyclicCocycle 2).1 (ofAdd 1) (ofAdd 1) (ofAdd 1) = -1 := by
  ext
  have h := cyclicCocycle_neg_one 2 le_rfl
  rw [show (-1 : ZMod 2) = 1 by decide] at h
  rw [h, Units.val_neg, Units.val_one, ← exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- Property. The cocycle is normalized. -/
theorem isNormalized_cyclicCocycle : IsNormalizedMulCocycle₃ (cyclicCocycle n).1 := by
  refine ⟨mem_mulCocycles₃.1 (cyclicCocycle n).2, fun g h => ?_⟩
  have := cyclicCocycle_eq_one n (j := g.toAdd) (k := 0)
    (by rw [ZMod.val_zero, add_zero]; exact ZMod.val_lt _) h.toAdd
  simpa using this

/-- Property. The values of the cocycle are `n`-th roots of unity. -/
theorem cyclicCocycle_pow : cyclicCocycle n ^ n = 1 := by
  ext a b c
  change (((cyclicCocycle n).1 a b c ^ n : ℂˣ) : ℂ) = 1
  rw [Units.val_pow_eq_pow_val]
  have h1 : exp (2 * Real.pi * I / n) ^ n = 1 := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), exp_two_pi_mul_I]
  obtain ⟨r, hr⟩ := exists_carry n a.toAdd b.toAdd
  have h := exp_eq_pow_carry n (2 * Real.pi * I) a.toAdd b.toAdd c.toAdd hr
  rw [← cyclicCocycle_apply] at h
  rw [show (cyclicCocycle n).1 a b c =
    (cyclicCocycle n).1 (ofAdd a.toAdd) (ofAdd b.toAdd) (ofAdd c.toAdd) from rfl, h, pow_right_comm,
    h1, one_pow]

/-- The 3-cocycle `ω` is the coboundary of a 2-cochain. -/
def IsCoboundary {G M : Type*} [Group G] [CommGroup M] (ω : mulCocycles₃ G M) : Prop :=
  ∃ ψ : G → G → M, ∀ a b c, ω.1 a b c = ψ a b * ψ (a * b) c / (ψ a (b * c) * ψ b c)

/-- The product of the values `ω (1, j, 1)` over the cyclic group is trivial for a coboundary. -/
theorem prod_eq_one_of_isCoboundary {ω : mulCocycles₃ (Multiplicative (ZMod n)) ℂˣ}
    (h : IsCoboundary ω) : ∏ j : ZMod n, ω.1 (ofAdd 1) (ofAdd j) (ofAdd 1) = 1 := by
  obtain ⟨ψ, hψ⟩ := h
  simp only [hψ, ← ofAdd_add]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, div_eq_one]
  congr 1
  · exact (Fintype.prod_equiv (Equiv.addRight (1 : ZMod n)) _
      (fun j => ψ (ofAdd 1) (ofAdd j)) fun j => rfl).symm
  · exact Fintype.prod_equiv (Equiv.addLeft (1 : ZMod n)) _
      (fun j => ψ (ofAdd j) (ofAdd 1)) fun j => rfl

/-- The product of the values `κ (1, j, 1)` over the cyclic group is `exp (2 π i / n)`. -/
theorem prod_cyclicCocycle :
    ((∏ j : ZMod n, (cyclicCocycle n).1 (ofAdd 1) (ofAdd j) (ofAdd 1) : ℂˣ) : ℂ) =
      exp (2 * Real.pi * I / n) := by
  obtain _ | _ | m := n
  · exact absurd rfl (NeZero.ne 0)
  · have h : cyclicCocycle 1 = 1 := by simpa using cyclicCocycle_pow 1
    have h2 : exp (2 * Real.pi * I / (0 + 1 : ℕ)) = 1 := by
      rw [zero_add, Nat.cast_one, div_one, exp_two_pi_mul_I]
    rw [h2]
    simp only [h]
    simp
  · have : Fact (1 < m + 2) := ⟨by omega⟩
    have h1 : (1 : ZMod (m + 2)).val = 1 := ZMod.val_one _
    have h2 : (-1 : ZMod (m + 2)).val = m + 1 := ZMod.val_neg_one _
    rw [Finset.prod_eq_single (-1)]
    · rw [cyclicCocycle_eq_pow (m + 2) (by rw [h1, h2]; omega), h1, pow_one]
    · intro j _ hj
      refine cyclicCocycle_eq_one (m + 2) ?_ 1
      have hj' : j.val ≠ m + 1 := fun h => hj (ZMod.val_injective _ (h.trans h2.symm))
      have := ZMod.val_lt j
      omega
    · exact fun h => absurd (Finset.mem_univ _) h

/-- Property. The power `κ ^ u` is a coboundary exactly when `n` divides `u`: the class of `κ` has
order `n`. -/
theorem isCoboundary_cyclicCocycle_zpow_iff (u : ℤ) :
    IsCoboundary (cyclicCocycle n ^ u) ↔ (n : ℤ) ∣ u := by
  constructor
  · intro h
    have h1 := congrArg Units.val (prod_eq_one_of_isCoboundary n h)
    have h2 : ∏ j : ZMod n, (cyclicCocycle n ^ u).1 (ofAdd 1) (ofAdd j) (ofAdd 1) =
        (∏ j : ZMod n, (cyclicCocycle n).1 (ofAdd 1) (ofAdd j) (ofAdd 1)) ^ u := by
      rw [← Finset.prod_zpow]
      rfl
    rw [h2, Units.val_zpow_eq_zpow_val, prod_cyclicCocycle, Units.val_one] at h1
    exact (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).zpow_eq_one_iff_dvd u |>.1 h1
  · rintro ⟨v, rfl⟩
    refine ⟨fun _ _ => 1, fun a b c => ?_⟩
    rw [zpow_mul, zpow_natCast, cyclicCocycle_pow, one_zpow]
    simp

end Cyclic

section Inflation

variable {G Q M : Type*} [Group G] [Group Q] [CommGroup M]

/-- Property. The inflation is trivial on the kernel of the homomorphism. -/
theorem inflation_of_mem_ker (π : G →* Q) (ω : mulCocycles₃ Q M) {a b c : G}
    (ha : a ∈ π.ker) (hb : b ∈ π.ker) (hc : c ∈ π.ker) : (inflation π ω).1 a b c = 1 := by
  change ω.1 (π a) (π b) (π c) = 1
  rw [MonoidHom.mem_ker.1 ha, MonoidHom.mem_ker.1 hb, MonoidHom.mem_ker.1 hc]
  exact IsMulCocycle₃B.map_one_one_one (mem_mulCocycles₃.1 ω.2)

/-- Property. Along the identity a cocycle is unchanged. -/
theorem inflation_id (ω : mulCocycles₃ Q M) : inflation (MonoidHom.id Q) ω = ω :=
  rfl

/-- Value. On the cyclic group itself the inflated cocycle takes the value `exp (2 π i u / n)` at
`(-1, 1, 1)`. -/
theorem inflatedCocycle_neg_one (n : ℕ) [NeZero n] (hn : 2 ≤ n) (u : ℤ) :
    ((inflatedCocycle (MonoidHom.id (Multiplicative (ZMod n))) u).1
      (ofAdd (-1)) (ofAdd 1) (ofAdd 1) : ℂ) = exp (2 * Real.pi * I / n) ^ u := by
  rw [← cyclicCocycle_neg_one n hn, ← Units.val_zpow_eq_zpow_val]
  rfl

/-- Example. The product `ℤ/3 × ℤ/2` with its projection to the first factor: the inflated cocycle
does not depend on the second components. -/
theorem inflatedCocycle_fst (u : ℤ) (a b c : Multiplicative (ZMod 3))
    (x y z : Multiplicative (ZMod 2)) :
    (inflatedCocycle (MonoidHom.fst _ (Multiplicative (ZMod 2))) u).1 (a, x) (b, y) (c, z) =
      (cyclicCocycle 3).1 a b c ^ u :=
  rfl

end Inflation

end InflatedCocycleSanity

end Published.TwistedDouble
