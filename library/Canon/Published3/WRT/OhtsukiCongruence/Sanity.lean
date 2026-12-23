import Canon.GukovManolescu.Zhat
import Canon.Lemmas.Links3.WRT.OhtsukiCongruence
import Canon.Published3.WRT.OhtsukiCongruence
import Canon.WRT.OhtsukiSeries
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Tests for the congruences and the Laplace transform

* for series with integral coefficients the congruences in `ℤ[ζ]` are those of the Ohtsuki series;
* square roots of roots of unity; two numbers that are not congruent; a coefficient `1 / 2`;
* the Laplace transform of a power of `y`, its symmetry, and completion of the square;
* comparison with the Laplace transform of Gukov and Manolescu, whose variable is `x = y²`;
* the Laplace transform interpolates the quotients of Gauss sums.
-/

namespace Published3.OhtsukiCongruenceSanity

open PowerSeries LaurentPolynomial

section Congruence

/-- Without denominators the congruences modulo all powers of `ζ - 1` say that the series converges
to the number, as in the definition of the Ohtsuki series of a homology sphere. -/
theorem hasAdicValue_iff (x : PowerSeries ℤ) (ζ t : ℂ) :
    WRT.IsOhtsukiSeries.HasAdicValue x ζ t ↔
      ∀ N, IsOhtsukiCongruent 0 N ζ (x.map (Int.castRingHom ℚ)) t := by
  simp [WRT.IsOhtsukiSeries.HasAdicValue, IsOhtsukiCongruent]

/-- **A series with denominators**: a root of unity `ζ` of odd prime order has a square root among
its powers, and this root is congruent to the binomial series of the square root of `q`. -/
theorem sqrt_congruent {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ℂ} (h : ζ ^ p = 1) (h1 : ζ ≠ 1)
    (N : ℕ) : IsOhtsukiCongruent p N ζ (binomialSeries ℚ (1 / 2 : ℚ)) (ζ ^ ((p + 1) / 2)) := by
  have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
  have h3 : (1 / 2 : ℚ).num = 1 := by norm_num
  have h4 := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  refine Links.OhtsukiCongruence.pow_congruent h h1 ?_ ?_ N
  · rw [h2, Nat.coprime_two_left]
    exact h4
  · have h5 : 2 * ((p + 1) / 2) = p + 1 := Nat.mul_div_cancel' (h4.add_odd odd_one).two_dvd
    rw [h2, h3, ← Nat.cast_mul, h5]
    simp [Int.ModEq]

/-- Modulo `2` the number `1` is not congruent to `0`. -/
theorem not_congruent : ¬ IsOhtsukiCongruent 2 1 (-1) 0 1 := by
  rintro ⟨-, c, hc, m, hm, h⟩
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, (z : ℂ) = c := by
    have h2 : Algebra.adjoin ℤ {(-1 : ℂ)} ≤ ⊥ := Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (neg_mem (one_mem _)))
    simpa [Algebra.mem_bot] using h2 hc
  rw [Nat.coprime_two_right] at hm
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.pos.ne'
  simp only [map_zero, Rat.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero, pow_one] at h
  field_simp at h
  have h3 : (m : ℤ) = (-1 - 1) * z := by exact_mod_cast h
  have h4 := hm.natCast (R := ℤ)
  rw [h3] at h4
  exact absurd h4 (by simp [parity_simps])

/-- The number `1 / 2` is not in `ℤ_(2)`. -/
theorem not_integral (x : ℂ) : ¬ IsOhtsukiCongruent 2 1 (-1) (C (1 / 2)) x := by
  intro h
  have := h.1 0 one_pos
  norm_num at this

end Congruence

section LaplaceTransform

variable (f : ℚ)

/-- The Laplace transform of a power of `y`. -/
theorem surgeryLaplaceTransform_T (e : ℤ) :
    surgeryLaplaceTransform f (T e) = PowerSeries.binomialSeries ℚ (-(e : ℚ) ^ 2 / (4 * f)) := by
  refine (Finsupp.linearCombination_single ℚ⟦X⟧ 1 e).trans ?_
  rw [one_smul]

/-- The Laplace transform does not change when `y` is replaced by its inverse. -/
theorem surgeryLaplaceTransform_invert (g : ℚ⟦X⟧[T;T⁻¹]) :
    surgeryLaplaceTransform f (invert g) = surgeryLaplaceTransform f g := by
  induction g using LaurentPolynomial.induction_on' with
  | add g h hg hh => rw [map_add, map_add, map_add, hg, hh]
  | C_mul_T e c =>
    rw [map_mul, invert_C, invert_T, ← LaurentPolynomial.smul_eq_C_mul,
      ← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul,
      surgeryLaplaceTransform_T, surgeryLaplaceTransform_T, Int.cast_neg, neg_sq]

/-- **Completing the square**: a translation of the Gaussian integral by `c`. -/
theorem surgeryLaplaceTransform_add (f : ℤ) (hf : f ≠ 0) (e c : ℤ) :
    PowerSeries.binomialSeries ℚ (f * c ^ 2 + c * e : ℚ) *
      surgeryLaplaceTransform f (T (e + 2 * f * c)) = surgeryLaplaceTransform f (T e) := by
  have hf' : (f : ℚ) ≠ 0 := Int.cast_ne_zero.2 hf
  rw [surgeryLaplaceTransform_T, surgeryLaplaceTransform_T, ← binomialSeries_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The Laplace transform of Gukov and Manolescu for the surgery coefficient `p / r`, applied to
`y ^ n = x ^ (n / 2)`, has its only term at the exponent of `q` found here. -/
theorem eq_of_laplaceCoeff_ne_zero {p : ℤ} {r : ℕ} {b e : ℚ} {n : ℤ}
    (h : GukovManolescu.laplaceCoeff p r b (fun u => if u = n / 2 then 1 else 0) e ≠ 0) :
    surgeryLaplaceTransform (p / r) (T n) = PowerSeries.binomialSeries ℚ e := by
  obtain ⟨u, hu⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  have hu2 : (if u = n / 2 then (1 : HahnSeries ℚ ℚ) else 0).coeff (e + r * u ^ 2 / p) ≠ 0 :=
    fun h2 => hu (by rw [h2, ite_self])
  obtain rfl : u = n / 2 := by
    by_contra h2
    simp [h2] at hu2
  have hu3 : e + r * (n / 2 : ℚ) ^ 2 / p = 0 := by
    by_contra h2
    simp [HahnSeries.coeff_one, h2] at hu2
  rw [surgeryLaplaceTransform_T, eq_neg_of_add_eq_zero_left hu3]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **Gauss sums**: at a root of unity `ζ ≠ 1` of odd prime order `p`, the quotient of the sums
`∑ ζ ^ (f k² + e k)` and `∑ ζ ^ (f k²)`, a discrete Gaussian integral of `y ^ e`, is congruent to
the Laplace transform of `y ^ e` modulo every power of `ζ - 1`. -/
theorem exists_gaussSum_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ℂ} (h : ζ ^ p = 1) (h1 : ζ ≠ 1)
    {f : ℤ} (hf : (f : ZMod p) ≠ 0) (e : ℤ) :
    ∃ x : ℂ, ∑ k : ZMod p, AddChar.zmodChar p h (f * k ^ 2 + e * k) =
        x * ∑ k : ZMod p, AddChar.zmodChar p h (f * k ^ 2) ∧
      ∀ N, IsOhtsukiCongruent p N ζ (surgeryLaplaceTransform f (T e)) x := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 p).not.2 fun h =>
      hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
    simpa using this
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  refine ⟨AddChar.zmodChar p h (-e ^ 2 / (4 * f)), ?_, fun N => ?_⟩
  · rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (e / (2 * f) : ZMod p)) (fun k =>
      AddChar.zmodChar p h (-e ^ 2 / (4 * f)) * AddChar.zmodChar p h (f * k ^ 2))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
    congr 1
    field_simp
    ring
  · have hf' : (f : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => hf (by rw [h, Int.cast_zero])
    rw [surgeryLaplaceTransform_T, AddChar.zmodChar_apply]
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r = -(e : ℚ) ^ 2 / (4 * (f : ℚ)) := ⟨_, rfl⟩
    have h5 : (r.den : ℤ) ∣ 4 * f := by
      convert Rat.den_dvd (-e ^ 2) (4 * f)
      rw [hr, Rat.divInt_eq_div]
      push_cast
      rfl
    have h6 : r.num * (4 * f) = -e ^ 2 * r.den := by
      have h7 : (r.num : ℚ) * (4 * f) = -e ^ 2 * r.den := by
        rw [← r.mul_den_eq_num, mul_right_comm, hr,
          div_mul_cancel₀ _ (mul_ne_zero four_ne_zero hf')]
      exact_mod_cast h7
    rw [← hr]
    refine Links.OhtsukiCongruence.pow_congruent h h1 ?_ ?_ N
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
      intro h7
      have h8 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ((Int.natCast_dvd_natCast.2 h7).trans h5)
      push_cast at h8
      exact mul_ne_zero h4 hf h8
    · rw [← ZMod.intCast_eq_intCast_iff]
      have h7 := congrArg (Int.cast : ℤ → ZMod p) h6
      push_cast at h7 ⊢
      rw [ZMod.natCast_zmod_val, mul_div_assoc', eq_comm, eq_div_iff (mul_ne_zero h4 hf), h7,
        mul_comm]

end LaplaceTransform

end Published3.OhtsukiCongruenceSanity
