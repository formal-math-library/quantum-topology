/-
Tests of the Gauss sum of a linking pairing.
-/
import Canon.Lemmas.Links3.Algebra.CyclicPairing
import Canon.Published3.Algebra.LinkingGaussSum

/-!
# Tests of the Gauss sum of a linking pairing

* The sum for rational representatives of the values, and values for the pairing `xy / n` of `ℤ/n`.
* The trivial pairing has the order of the group as its sum.
* The two signs give conjugate complex numbers; a change of the sign of the pairing exchanges them.
* Orthogonal sums of pairings have the product of the sums.
* The sum is that of the pre-metric group with the quadratic form `exp (2πi b(y, y))`.
-/

noncomputable section

namespace Published3.LinkingGaussSumSanity

open Complex Published3.Links.CyclicPairing

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Property: if the rational number `f y` represents `b(y, y)`, the Gauss sum is the sum of the
numbers `exp (2πi ε f y)`. -/
theorem linkingGaussSum_eq_sum [Fintype G] (b : G →+ G →+ AddCircle (1 : ℚ)) (ε : ℤˣ) (f : G → ℚ)
    (hf : ∀ y, b y y = f y) :
    linkingGaussSum b ε = ∑ y, exp (2 * Real.pi * I * (ε : ℤ) * f y) := by
  rw [linkingGaussSum, gaussBrown_eq_sum _ (fun y => (ε : ℤ) * f y) fun y => ?_]
  · refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    congr 1
    ring
  · change (ε : ℤ) • b y y = _
    rw [hf, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

omit [Finite G] in
/-- Every pairing has rational representatives of its values on the diagonal. -/
theorem exists_rational (b : G →+ G →+ AddCircle (1 : ℚ)) : ∃ f : G → ℚ, ∀ y, b y y = f y := by
  choose f hf using fun y => QuotientAddGroup.mk_surjective (b y y)
  exact ⟨f, fun y => (hf y).symm⟩

/-- Value: the sum of the pairing with the value `0` is the order of the group. -/
theorem linkingGaussSum_zero (ε : ℤˣ) :
    linkingGaussSum (0 : G →+ G →+ AddCircle (1 : ℚ)) ε = Nat.card G := by
  have := Fintype.ofFinite G
  rw [linkingGaussSum_eq_sum 0 ε (fun _ => 0) fun y => by simp]
  simp

/-- Property: the sums for the two signs are conjugate complex numbers. -/
theorem linkingGaussSum_neg_one (b : G →+ G →+ AddCircle (1 : ℚ)) :
    linkingGaussSum b (-1) = (starRingEnd ℂ) (linkingGaussSum b 1) := by
  have := Fintype.ofFinite G
  obtain ⟨f, hf⟩ := exists_rational b
  rw [linkingGaussSum_eq_sum b _ f hf, linkingGaussSum_eq_sum b _ f hf, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← exp_conj]
  congr 1
  simp [map_ofNat]

/-- Property: the sign `-1` gives the sum of the opposite pairing. -/
theorem linkingGaussSum_neg (b : G →+ G →+ AddCircle (1 : ℚ)) :
    linkingGaussSum (-b) 1 = linkingGaussSum b (-1) := by
  have := Fintype.ofFinite G
  obtain ⟨f, hf⟩ := exists_rational b
  rw [linkingGaussSum_eq_sum b _ f hf, linkingGaussSum_eq_sum (-b) _ (-f) fun y => by simp [hf]]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp

/-- Property: an orthogonal sum of pairings has the product of the two Gauss sums. -/
theorem linkingGaussSum_prod {H : Type*} [AddCommGroup H] [Finite H]
    (b : G →+ G →+ AddCircle (1 : ℚ)) (c : H →+ H →+ AddCircle (1 : ℚ))
    (d : G × H →+ G × H →+ AddCircle (1 : ℚ)) (hd : ∀ y, d y y = b y.1 y.1 + c y.2 y.2)
    (ε : ℤˣ) : linkingGaussSum d ε = linkingGaussSum b ε * linkingGaussSum c ε := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  obtain ⟨f, hf⟩ := exists_rational b
  obtain ⟨g, hg⟩ := exists_rational c
  rw [linkingGaussSum_eq_sum b _ f hf, linkingGaussSum_eq_sum c _ g hg,
    linkingGaussSum_eq_sum d _ (fun y => f y.1 + g y.2) fun y => by rw [hd, hf, hg]; rfl,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← exp_add]
  congr 1
  push_cast
  ring

/-- Agreement: in the pre-metric group with the quadratic form `y ↦ exp (2πi b(y, y))` this is the
Gauss sum of the form. -/
theorem gaussSum_eq_linkingGaussSum (P : PreMetricGroup ℂˣ)
    (b : P.carrier →+ P.carrier →+ AddCircle (1 : ℚ)) (f : P.carrier → ℚ) (hf : ∀ y, b y y = f y)
    (hP : ∀ y, ((Additive.toMul (P.form y) : ℂˣ) : ℂ) = exp (2 * Real.pi * I * f y)) (ε : ℤˣ) :
    P.gaussSum ε = linkingGaussSum b ε := by
  have := Fintype.ofFinite P.carrier
  rw [linkingGaussSum_eq_sum b _ f hf, PreMetricGroup.gaussSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Units.val_zpow_eq_zpow_val, hP, ← exp_int_mul]
  congr 1
  ring

/-! ### Cyclic groups -/

/-- Value: the pairing `xy / 2` of `ℤ/2`, the linking pairing of the real projective space, has the
sum `0`. -/
theorem linkingGaussSum_two : linkingGaussSum (cyclicPairing 2) 1 = 0 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [linkingGaussSum_eq_sum _ _ _ (cyclicPairing_self 2),
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
    ZMod.val_zero, h1]
  have h2 : 2 * (Real.pi : ℂ) * I * ((1 : ℤˣ) : ℤ) * (((1 : ℕ) ^ 2 / (2 : ℕ) : ℚ) : ℂ) =
      Real.pi * I := by push_cast; ring
  rw [h2, exp_pi_mul_I]
  simp

/-- Value: the pairing `xy / 4` of `ℤ/4` has the sum `2 + 2i`. -/
theorem linkingGaussSum_four : linkingGaussSum (cyclicPairing 4) 1 = 2 + 2 * I := by
  rw [linkingGaussSum_eq_sum _ _ _ (cyclicPairing_self 4), ← sum_exp_four]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

end Published3.LinkingGaussSumSanity

end
