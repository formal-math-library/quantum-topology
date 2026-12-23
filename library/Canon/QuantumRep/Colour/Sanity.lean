/-
Tests for the colours at a level and the scalars `λ_c`.
-/
import Canon.QuantumRep.Colour
import Canon.Lemmas.QuantumRep.Colour

/-!
# Tests for `QuantumRep.colours`, `QuantumRep.evenColours`, `QuantumRep.peripheralValue`, `QuantumRep.twistValue`

The colour sets at small levels are listed and counted; the scalars `λ_c` are computed at the
levels 2, 3 and 5 and at a rational parameter, and their main properties are proved: dependence on
`q = A ^ 2` alone, the Chebyshev form, the mirror symmetry at a root of unity (so that they are
not distinct beyond the colours of the level), and pairwise distinctness on the colours.  The
twists `μ_c` are computed for the first colours and at a rational parameter, with their recursion,
their behaviour under `A ↦ A⁻¹` and `A ↦ -A`, their order at a root of unity, and their values
on the even colours at level 9.
-/

namespace QuantumRep

section Colours

/-- Value: at level 2 the only colour is 0. -/
theorem colours_two : colours 2 = {0} := by decide

/-- Example: the colours at level 5 are 0, 1, 2, 3. -/
theorem colours_five : colours 5 = {0, 1, 2, 3} := by decide

/-- Membership: `c` is a colour at level `r` iff `c + 2 ≤ r`. -/
theorem mem_colours_iff (r c : ℕ) : c ∈ colours r ↔ c + 2 ≤ r :=
  mem_colours

/-- In the range `r ≥ 3` of the sources the colours are the natural numbers up to `r - 2`. -/
theorem colours_eq_Iic (r : ℕ) (hr : 3 ≤ r) : colours r = Finset.Iic (r - 2) := by
  ext c
  rw [mem_colours, Finset.mem_Iic]
  omega

/-- The number of colours at level `r` is `r - 1`. -/
theorem card_colours_eq (r : ℕ) : (colours r).card = r - 1 :=
  card_colours r

/-- Non-example: `r - 1` is never a colour at level `r`. -/
theorem sub_one_not_mem_colours (r : ℕ) : r - 1 ∉ colours r := by
  rw [mem_colours]
  omega

/-- Below level 2 there is no colour. -/
theorem colours_eq_empty_iff (r : ℕ) : colours r = ∅ ↔ r ≤ 1 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    have := h 0
    rw [mem_colours] at this
    omega
  · intro h c
    rw [mem_colours]
    omega

/-- The mirror `c ↦ r - 2 - c` maps colours to colours. -/
theorem mirror_mem_colours_of_mem (r c : ℕ) (hc : c ∈ colours r) : r - 2 - c ∈ colours r :=
  mirror_mem_colours hc

end Colours

section EvenColours

/-- Value: at level 3 the only even colour is 0. -/
theorem evenColours_three : evenColours 3 = {0} := by decide

/-- Example: the even colours at level 5 are 0 and 2. -/
theorem evenColours_five : evenColours 5 = {0, 2} := by decide

/-- Example: the even colours at level 7 are 0, 2 and 4. -/
theorem evenColours_seven : evenColours 7 = {0, 2, 4} := by decide

/-- Example: the even colours at level 9 are 0, 2, 4 and 6. -/
theorem evenColours_nine : evenColours 9 = {0, 2, 4, 6} := by decide

/-- At an even level, outside the setting of the sources, the top colour is kept. -/
theorem evenColours_six : evenColours 6 = {0, 2, 4} := by decide

/-- For odd `r` the even colours are the even numbers `c` with `c + 3 ≤ r`. -/
theorem mem_evenColours_iff_of_odd (r c : ℕ) (hr : Odd r) :
    c ∈ evenColours r ↔ Even c ∧ c + 3 ≤ r :=
  mem_evenColours_of_odd hr

/-- For odd `r` there are `(r - 1) / 2` even colours. -/
theorem card_evenColours_eq_of_odd (r : ℕ) (hr : Odd r) : (evenColours r).card = (r - 1) / 2 :=
  card_evenColours_of_odd hr

/-- Every even colour is a colour. -/
theorem evenColours_subset_colours (r : ℕ) : evenColours r ⊆ colours r :=
  Finset.filter_subset _ _

/-- Non-example: 1 is never an even colour. -/
theorem one_not_mem_evenColours (r : ℕ) : 1 ∉ evenColours r := by
  rw [mem_evenColours]
  rintro ⟨h, -⟩
  exact Nat.not_even_one h

/-- For odd `r`, exactly one of a colour `c` and its mirror `r - 2 - c` is an even colour. -/
theorem mem_evenColours_iff_mirror (r c : ℕ) (hr : Odd r) (hc : c ∈ colours r) :
    c ∈ evenColours r ↔ r - 2 - c ∉ evenColours r :=
  mem_evenColours_iff_mirror_not_mem hr hc

end EvenColours

section PeripheralValue

variable {K : Type*} [Field K]

/-- The scalar in terms of `q = A ^ 2`: `λ_c = -(q ^ (c + 1) + q⁻¹ ^ (c + 1))`. -/
theorem peripheralValue_eq_sq_form (A : K) (c : ℕ) :
    peripheralValue A c = -((A ^ 2) ^ (c + 1) + (A ^ 2)⁻¹ ^ (c + 1)) :=
  peripheralValue_eq_sq A c

/-- Value: `λ_0` is the value `-(A ^ 2 + A⁻¹ ^ 2)` of a trivial loop. -/
theorem peripheralValue_zero_eq (A : K) : peripheralValue A 0 = -(A ^ 2 + A⁻¹ ^ 2) :=
  peripheralValue_zero A

/-- Value: at `A = 2` in `ℚ`, `λ_0 = -(4 + 1/4)`. -/
theorem peripheralValue_two_zero : peripheralValue (2 : ℚ) 0 = -(17 / 4) := by
  norm_num [peripheralValue]

/-- Value: at `A = 2` in `ℚ`, `λ_1 = -(16 + 1/16)`. -/
theorem peripheralValue_two_one : peripheralValue (2 : ℚ) 1 = -(257 / 16) := by
  norm_num [peripheralValue]

/-- Value: at `A = 1` every scalar is `-2`. -/
theorem peripheralValue_one (c : ℕ) : peripheralValue (1 : K) c = -2 := by
  simp [peripheralValue]
  norm_num

/-- The scalars depend on `A` only through `A ^ 2`: they are unchanged under `A ↦ -A`. -/
theorem peripheralValue_neg_eq (A : K) (c : ℕ) : peripheralValue (-A) c = peripheralValue A c :=
  peripheralValue_neg A c

/-- The scalars are unchanged under `A ↦ A⁻¹`. -/
theorem peripheralValue_inv_eq (A : K) (c : ℕ) : peripheralValue A⁻¹ c = peripheralValue A c :=
  peripheralValue_inv A c

/-- Chebyshev form: `λ_c = -C_{c+1}(A ^ 2 + A⁻¹ ^ 2)`. -/
theorem peripheralValue_eq_neg_chebyshev (A : K) (hA : A ≠ 0) (c : ℕ) :
    peripheralValue A c = -(Polynomial.Chebyshev.C K (c + 1 : ℕ)).eval (A ^ 2 + A⁻¹ ^ 2) :=
  peripheralValue_eq_chebyshev hA c

/-- Level 2 (`A` a primitive 8th root of unity): the only colour has `λ_0 = 0`. -/
theorem peripheralValue_level_two (A : K) (hA : IsPrimitiveRoot A 8) : peripheralValue A 0 = 0 := by
  have h4 : A ^ 4 = -1 :=
    (hA.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 8)).eq_neg_one_of_two_right
  have hA0 : A ≠ 0 := hA.ne_zero (by norm_num)
  have h2 : A⁻¹ ^ 2 = -A ^ 2 := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-1 : K) * h4
  rw [peripheralValue_zero, h2]
  ring

/-- Level 3 (`A` a primitive 12th root of unity): the colours 0 and 1 have `λ_0 = -1` and
`λ_1 = 1`. -/
theorem peripheralValue_level_three (A : K) (hA : IsPrimitiveRoot A 12) :
    peripheralValue A 0 = -1 ∧ peripheralValue A 1 = 1 := by
  have h6 : A ^ 6 = -1 :=
    (hA.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hA0 : A ≠ 0 := hA.ne_zero (by norm_num)
  have hne : A ^ 2 + 1 ≠ 0 := by
    intro h
    have h4 : A ^ 4 = 1 := by linear_combination (A ^ 2 - 1) * h
    have := (hA.pow_eq_one_iff_dvd 4).1 h4
    omega
  have hq : A ^ 4 - A ^ 2 + 1 = 0 := by
    have h : (A ^ 2 + 1) * (A ^ 4 - A ^ 2 + 1) = 0 := by linear_combination h6
    exact (mul_eq_zero.1 h).resolve_left hne
  have hi2 : A⁻¹ ^ 2 = -A ^ 4 := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-1 : K) * h6
  have hi4 : A⁻¹ ^ 4 = -A ^ 2 := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-1 : K) * h6
  constructor
  · rw [peripheralValue_zero, hi2]
    linear_combination hq
  · have e1 : peripheralValue A 1 = -(A ^ 4 + A⁻¹ ^ 4) := rfl
    rw [e1, hi4]
    linear_combination (-1 : K) * hq

/-- Level 5 of the SO(3) theory (`A` a primitive 10th root of unity): the scalars of the even
colours 0 and 2 are the two roots of `x ^ 2 - x - 1`. -/
theorem peripheralValue_level_five (A : K) (hA : IsPrimitiveRoot A 10) :
    peripheralValue A 0 + peripheralValue A 2 = 1 ∧
      peripheralValue A 0 * peripheralValue A 2 = -1 := by
  have h5 : A ^ 5 = -1 :=
    (hA.pow_of_dvd (by norm_num) (by norm_num : 5 ∣ 10)).eq_neg_one_of_two_right
  have hA0 : A ≠ 0 := hA.ne_zero (by norm_num)
  have hne : A ^ 2 - 1 ≠ 0 := by
    intro h
    have h2 : A ^ 2 = 1 := by linear_combination h
    have := (hA.pow_eq_one_iff_dvd 2).1 h2
    omega
  have hq : A ^ 8 + A ^ 6 + A ^ 4 + A ^ 2 + 1 = 0 := by
    have h : (A ^ 2 - 1) * (A ^ 8 + A ^ 6 + A ^ 4 + A ^ 2 + 1) = 0 := by
      linear_combination (A ^ 5 - 1) * h5
    exact (mul_eq_zero.1 h).resolve_left hne
  have hi2 : A⁻¹ ^ 2 = A ^ 8 := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (A ^ 5 - 1) * h5
  have hi6 : A⁻¹ ^ 6 = A ^ 4 := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (A ^ 5 - 1) * h5
  have e0 : peripheralValue A 0 = -(A ^ 2 + A ^ 8) := by rw [peripheralValue_zero, hi2]
  have e2 : peripheralValue A 2 = -(A ^ 6 + A ^ 4) := by
    have e : peripheralValue A 2 = -(A ^ 6 + A⁻¹ ^ 6) := rfl
    rw [e, hi6]
  have h10 : A ^ 10 = 1 := by linear_combination (A ^ 5 - 1) * h5
  rw [e0, e2]
  constructor
  · linear_combination (-1 : K) * hq
  · linear_combination hq + (A ^ 4 + A ^ 2) * h10

/-- At `A = exp (π i / (2 r))` the scalar of the colour `c` is `-2 cos (π (c + 1) / r)`. -/
theorem peripheralValue_exp_eq (r c : ℕ) :
    peripheralValue (Complex.exp (Real.pi * Complex.I / (2 * r))) c =
      -(2 * Real.cos (Real.pi * (c + 1) / r) : ℝ) :=
  peripheralValue_exp r c

/-- Property: the scalars of the colours at level `r` are pairwise distinct when `A` is a
primitive `4 * r`-th root of unity. -/
theorem peripheralValue_injOn_colours_of_primitive (A : K) (r : ℕ)
    (hA : IsPrimitiveRoot A (4 * r)) : Set.InjOn (peripheralValue A) (colours r) :=
  peripheralValue_injOn_colours hA

/-- Property: the scalars of the even colours at an odd level `r` are pairwise distinct when `A`
is a primitive `2 * r`-th root of unity. -/
theorem peripheralValue_injOn_evenColours_of_primitive (A : K) (r : ℕ) (hr : Odd r)
    (hA : IsPrimitiveRoot A (2 * r)) : Set.InjOn (peripheralValue A) (evenColours r) :=
  peripheralValue_injOn_evenColours hr hA

/-- Property: at a root of unity of odd order `N` the scalars `λ_c`, `c ≤ (N - 3) / 2`, are
pairwise distinct. -/
theorem peripheralValue_injOn_range_of_odd_order (A : K) (N : ℕ) (hN : Odd N)
    (hA : IsPrimitiveRoot A N) : Set.InjOn (peripheralValue A) (Finset.range ((N - 1) / 2)) :=
  peripheralValue_injOn_of_odd_order hN hA

/-- Mirror symmetry at a root of unity: if `A ^ (4 * r) = 1` then `λ_{2r-2-c} = λ_c`. -/
theorem peripheralValue_mirror_eq (A : K) (r c : ℕ) (hA : A ^ (4 * r) = 1) (hc : c + 2 ≤ 2 * r) :
    peripheralValue A (2 * r - 2 - c) = peripheralValue A c :=
  peripheralValue_mirror (m := 2 * r) (by rw [← hA]; congr 1; ring) hc

/-- The distinctness stops at the colours of the level: if `A ^ (4 * r) = 1` and `2 ≤ r`, the
non-colour `r` has the same scalar as the colour `r - 2`. -/
theorem peripheralValue_self_eq_sub_two (A : K) (r : ℕ) (hr : 2 ≤ r) (hA : A ^ (4 * r) = 1) :
    peripheralValue A r = peripheralValue A (r - 2) := by
  have h := peripheralValue_mirror (A := A) (m := 2 * r) (c := r - 2)
    (by rw [← hA]; congr 1; ring) (by omega)
  have he : 2 * r - 2 - (r - 2) = r := by omega
  rw [he] at h
  exact h

end PeripheralValue

section TwistValue

variable {K : Type*} [Field K]

/-- Value: the twist of the colour 0 is 1. -/
theorem twistValue_colour_zero (A : K) : twistValue A 0 = 1 :=
  twistValue_zero A

/-- Value: the twist of the colour 1 is `-A ^ 3`, the factor of a kink in the Kauffman bracket. -/
theorem twistValue_colour_one (A : K) : twistValue A 1 = -A ^ 3 :=
  twistValue_one A

/-- Value: the twist of the colour 2 is `A ^ 8`. -/
theorem twistValue_colour_two (A : K) : twistValue A 2 = A ^ 8 := by
  rw [twistValue_succ, twistValue_one]
  ring

/-- Value: the twist of the colour 3 is `-A ^ 15`. -/
theorem twistValue_colour_three (A : K) : twistValue A 3 = -A ^ 15 := by
  rw [twistValue_succ, twistValue_succ, twistValue_one]
  ring

/-- Value at the rational parameter `A = 2`, colour 1. -/
theorem twistValue_two_one : twistValue (2 : ℚ) 1 = -8 := by
  norm_num [twistValue]

/-- Value at the rational parameter `A = 2`, colour 2. -/
theorem twistValue_two_two : twistValue (2 : ℚ) 2 = 256 := by
  norm_num [twistValue]

/-- Value at the rational parameter `A = 1 / 2`, colour 3. -/
theorem twistValue_half_three : twistValue (1 / 2 : ℚ) 3 = -(1 / 32768) := by
  norm_num [twistValue]

/-- Non-example: at `A = 2` the twist of the colour 1 is not 1, so twisting is not trivial. -/
theorem twistValue_two_one_ne_one : twistValue (2 : ℚ) 1 ≠ 1 := by
  norm_num [twistValue]

/-- Recursion: passing from `c` to `c + 1` multiplies the twist by `-A ^ (2 * c + 3)`. -/
theorem twistValue_succ_eq (A : K) (c : ℕ) :
    twistValue A (c + 1) = -A ^ (2 * c + 3) * twistValue A c :=
  twistValue_succ A c

/-- The recursion and the value at 0 determine the twists: any sequence with them is `μ`. -/
theorem eq_twistValue_of_recursion (A : K) (f : ℕ → K) (h0 : f 0 = 1)
    (hs : ∀ c, f (c + 1) = -A ^ (2 * c + 3) * f c) (c : ℕ) : f c = twistValue A c := by
  induction c with
  | zero => rw [h0, twistValue_zero]
  | succ c ih => rw [hs, ih, twistValue_succ]

/-- Handedness: the twist at `A⁻¹` is the inverse of the twist at `A`. -/
theorem twistValue_inv_eq (A : K) (c : ℕ) : twistValue A⁻¹ c = (twistValue A c)⁻¹ :=
  twistValue_inv A c

/-- The sign: replacing `A` by `-A` turns the twist into `A ^ (c * (c + 2))`. -/
theorem twistValue_neg_eq (A : K) (c : ℕ) : twistValue (-A) c = A ^ (c * (c + 2)) :=
  twistValue_neg A c

/-- The twists are not zero when `A` is not zero. -/
theorem twistValue_ne_zero_of_ne_zero (A : K) (hA : A ≠ 0) (c : ℕ) : twistValue A c ≠ 0 :=
  twistValue_ne_zero hA c

/-- At a `4 * r`-th root of unity `A` the twists are `8 * r`-th roots of unity. -/
theorem twistValue_pow_eight_mul (A : K) (r : ℕ) (hA : A ^ (4 * r) = 1) (c : ℕ) :
    twistValue A c ^ (8 * r) = 1 := by
  have h := twistValue_pow_eq_one hA c
  rwa [← mul_assoc] at h

/-- Level 2 (`A ^ 4 = -1`): the twist of the colour 1 is `A⁻¹`, a primitive 8-th root of unity up
to inversion, and the twist of the colour 2 is 1. -/
theorem twistValue_level_two (A : K) (hA : A ^ 4 = -1) :
    twistValue A 1 = A⁻¹ ∧ twistValue A 2 = 1 := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hA
  refine ⟨?_, ?_⟩
  · rw [twistValue_one]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination -hA
  · rw [twistValue_colour_two]
    linear_combination (A ^ 4 - 1) * hA

/-- Level 9 of the SO(3) theory, the theory `(A₁, 7)` with half of its labels, at
`A = i * exp (2 π i / 36)`: the twists of the even colours 0, 6, 2 and 4 are `1`,
`exp (2 π i / 3)`, `exp (4 π i / 9)` and `exp (4 π i / 3)`. -/
theorem twistValue_level_nine :
    twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 0 = 1 ∧
      twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 6 =
        Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 2 =
        Complex.exp (4 * Real.pi * Complex.I / 9) ∧
      twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 4 =
        Complex.exp (4 * Real.pi * Complex.I / 3) := by
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hI8 : Complex.I ^ 8 = 1 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, hI4, one_pow]
  have hI24 : Complex.I ^ 24 = 1 := by
    rw [show 24 = 4 * 6 from rfl, pow_mul, hI4, one_pow]
  have hI48 : Complex.I ^ 48 = 1 := by
    rw [show 48 = 4 * 12 from rfl, pow_mul, hI4, one_pow]
  refine ⟨twistValue_zero _, ?_, ?_, ?_⟩
  · have h : twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 6 =
        (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) ^ 48 := by
      norm_num [twistValue]
    rw [h, mul_pow, hI48, one_mul, ← Complex.exp_nat_mul,
      show ((48 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 36) =
        2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have h : twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 2 =
        (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) ^ 8 := by
      norm_num [twistValue]
    rw [h, mul_pow, hI8, one_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · have h : twistValue (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) 4 =
        (Complex.I * Complex.exp (2 * Real.pi * Complex.I / 36)) ^ 24 := by
      norm_num [twistValue]
    rw [h, mul_pow, hI24, one_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

end TwistValue

end QuantumRep
