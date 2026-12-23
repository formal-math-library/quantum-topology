import Canon.Soergel.EulerCharacteristic
import Canon.Soergel.HochschildHomology.Sanity
import Canon.Braid.ClosureDiagram
import Canon.Braid.Stabilisation
import Canon.LinkPoly.HomflyPolynomial
import Canon.Lemmas.Homfly.LaurentList
import Canon.Lemmas.Soergel.EulerFinite
import Canon.Lemmas.Soergel.EulerHomfly
import Canon.Lemmas.Soergel.HochschildHomology
import Canon.Lemmas.Braid.ExponentSum

/-!
# Tests of the Euler characteristic of triply graded homology

The Euler characteristic of a braid word is computed for three braid words whose closure is the
unknot: the empty word on one strand, with exponent sum `0`, and the words `σ_1` and `σ_1⁻¹` on
two strands, with exponent sums `1` and `-1`.  The homology of the three Rouquier complexes
lies in different degrees, but the three Euler characteristics are equal: each is the expansion
of `(a - a⁻¹) / (q - q⁻¹)` in powers of `q`.  Normalised by another integer than the exponent
sum, the value is a different one.  For the empty word on two strands, whose closure is the
unlink of two components, the value is the square of `(a - a⁻¹) / (q - q⁻¹)`, which is not the
value on the unknot, and the three words on two strands satisfy the skein relation
`a * χ(σ_1) - a⁻¹ * χ(σ_1⁻¹) = (q - q⁻¹) * χ(1)` of the HOMFLY-PT polynomial.  The tests also
show how the Euler characteristic of a complex depends on the normalising integer, and that it
vanishes for the cone of an identity map.  Last, for every braid word no default value enters
the Euler characteristic; for every braid word on `n ≥ 1` strands the Euler characteristic is
`(a - a⁻¹) / (q - q⁻¹)` times the HOMFLY-PT polynomial of the closure diagram at
`z = q - q⁻¹`; and its value is computed for the word `σ_1³` on two strands, whose closure is
the right-handed trefoil.  It follows that the Euler characteristic is the same for braid words
of Markov equivalent braids, that it satisfies the skein relation at every letter of every braid
word, and what it is for the words `σ_1^(2r+1)` on two strands, whose closures are the torus
knots of type `(2, 2r + 1)`.
-/

namespace Soergel.EulerCharacteristicSanity

open Soergel BimoduleComplex LaurentPolynomial

variable {k : Type} [CommRing k] {n : ℕ}

/-- The coefficients of the Euler characteristic of a complex whose triply graded homology has
rank one in the cohomological degree `b₀`, the Hochschild degrees `i₀` and `i₀ + 1` and the
polynomial degrees `p` with `P p`, and rank zero in all other degrees. -/
theorem eulerCoeff_of_finrank (M : BimoduleComplex k n) (i₀ b₀ : ℤ) (P : ℤ → Prop)
    [DecidablePred P]
    (h : ∀ i p b : ℤ, Module.finrank k (tripleHomology M i p b) =
      if b = b₀ ∧ (i = i₀ ∨ i = i₀ + 1) ∧ P p then 1 else 0) (w m : ℤ) :
    eulerCoeff M w m =
      if P (m - n) then
        ((i₀ + b₀).negOnePow : ℤ) •
          (T (2 * i₀ - n - w) - T (2 * i₀ + 2 - n - w) : LaurentPolynomial ℤ)
      else 0 := by
  unfold eulerCoeff
  by_cases hm : P (m - n)
  · rw [if_pos hm]
    have hsupp : (Function.support fun x : ℤ × ℤ =>
        (((x.1 + x.2).negOnePow : ℤ) *
          (Module.finrank k (tripleHomology M x.1 (m - n) x.2) : ℤ)) •
            (T (2 * x.1 - n - w) : LaurentPolynomial ℤ)) ⊆
        ↑({(i₀, b₀), (i₀ + 1, b₀)} : Finset (ℤ × ℤ)) := by
      rintro ⟨i, j⟩ hx
      by_contra hmem
      apply hx
      have : ¬(j = b₀ ∧ (i = i₀ ∨ i = i₀ + 1) ∧ P (m - n)) := by
        rintro ⟨rfl, hi, -⟩
        apply hmem
        rcases hi with rfl | rfl <;> simp
      simp only [h, if_neg this]
      simp
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by simp), h, h,
      if_pos ⟨rfl, Or.inl rfl, hm⟩, if_pos ⟨rfl, Or.inr rfl, hm⟩]
    have e : i₀ + 1 + b₀ = i₀ + b₀ + 1 := by ring
    have e' : 2 * (i₀ + 1) - (n : ℤ) - w = 2 * i₀ + 2 - n - w := by ring
    dsimp only
    rw [e, e', Int.negOnePow_succ, Units.val_neg, Nat.cast_one, mul_one, mul_one, neg_smul,
      ← sub_eq_add_neg, smul_sub]
  · rw [if_neg hm]
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    rw [h, if_neg fun h' => hm h'.2.2]
    simp

/-- The Euler characteristic of a complex whose triply graded homology is that of a braid word
with closure the unknot, in the normalisation: its coefficient of `q ^ m` is `a⁻¹ - a` for odd
`m ≥ 1` and zero otherwise. -/
theorem coeff_eulerCharacteristic_of_eulerCoeff (M : BimoduleComplex k n) (w : ℤ)
    (h : ∀ m : ℤ, eulerCoeff M w m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0) (m : ℤ) :
    (eulerCharacteristic M w).coeff m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0 := by
  have hb : BddBelow (Function.support (eulerCoeff M w)) := by
    refine ⟨1, fun m hm => ?_⟩
    by_contra h'
    apply hm
    rw [h, if_neg fun h'' => h' h''.1]
  rw [eulerCharacteristic, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow, h]

/-- The Laurent series in `q` with the coefficient `a⁻¹ - a` at `q ^ m` for odd `m ≥ 1` and
zero otherwise is `(a - a⁻¹) / (q - q⁻¹)`: its product with `q - q⁻¹` is `a - a⁻¹`. -/
theorem eulerCharacteristic_of_eulerCoeff (M : BimoduleComplex k n) (w : ℤ)
    (h : ∀ m : ℤ, eulerCoeff M w m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0) :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        eulerCharacteristic M w =
      HahnSeries.single 0 (T 1 - T (-1)) := by
  apply HahnSeries.ext
  funext m
  rw [sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    coeff_eulerCharacteristic_of_eulerCoeff M w h, coeff_eulerCharacteristic_of_eulerCoeff M w h,
    HahnSeries.coeff_single, one_mul, one_mul]
  by_cases h0 : m = 0
  · subst h0
    rw [if_neg (by omega), if_pos ⟨by omega, ⟨0, by omega⟩⟩, if_pos rfl]
    ring
  · rw [if_neg h0]
    by_cases he : Even m
    · obtain ⟨c, hc⟩ := he
      by_cases h2 : 2 ≤ m
      · rw [if_pos ⟨by omega, ⟨c - 1, by omega⟩⟩, if_pos ⟨by omega, ⟨c, by omega⟩⟩, sub_self]
      · rw [if_neg (by omega), if_neg (by omega), sub_self]
    · have ho : Odd m := Int.not_even_iff_odd.mp he
      obtain ⟨c, hc⟩ := ho
      rw [if_neg (fun h => by obtain ⟨d, hd⟩ := h.2; omega),
        if_neg (fun h => by obtain ⟨d, hd⟩ := h.2; omega), sub_self]

/-! ### The normalisation by the exponent sum -/

/-- The Euler characteristic of a braid word is the Euler characteristic of the triply graded
homology of its Rouquier complex over `ℚ`, normalised by the number of letters of the word that
are generators minus the number of letters that are inverses of generators. -/
theorem braidEulerCharacteristic_eq_eulerCharacteristic (n : ℕ) (β : List (Fin (n - 1) × Bool)) :
    braidEulerCharacteristic n β =
      eulerCharacteristic (rouquierEH ℚ n β)
        ((β.countP fun x => x.2 = true) - (β.countP fun x => x.2 = false)) := by
  rw [braidEulerCharacteristic, Braid.BraidGroup.toAdd_exponentSum_mk]

/-- The Euler characteristic of the empty braid word on `n` strands is the Euler characteristic
of the triply graded homology of the regular bimodule in `n` variables, normalised by zero. -/
theorem braidEulerCharacteristic_nil (n : ℕ) :
    braidEulerCharacteristic n [] = eulerCharacteristic (regular ℚ n) 0 := by
  rw [braidEulerCharacteristic_eq_eulerCharacteristic, List.countP_nil, List.countP_nil,
    Nat.cast_zero, sub_zero]
  rfl

/-! ### The empty braid word on one strand -/

/-- The coefficients of the Euler characteristic of the triply graded homology of the regular
bimodule in one variable. -/
theorem eulerCoeff_regular_one (w m : ℤ) :
    eulerCoeff (regular ℚ 1) w m =
      if 1 ≤ m ∧ Odd m then (T (-1 - w) - T (1 - w) : LaurentPolynomial ℤ) else 0 := by
  rw [eulerCoeff_of_finrank (regular ℚ 1) 0 0 (fun p => 0 ≤ p ∧ Even p)
    HochschildHomologySanity.finrank_tripleHomology_regular_one]
  refine (if_congr ?_ ?_ rfl)
  · rw [Int.even_iff, Int.odd_iff]
    push_cast
    omega
  · rw [show (2 * (0 : ℤ) - ((1 : ℕ) : ℤ) - w) = -1 - w by push_cast; ring,
      show (2 * (0 : ℤ) + 2 - ((1 : ℕ) : ℤ) - w) = 1 - w by push_cast; ring]
    simp

/-- The Euler characteristic of the empty braid word on one strand, whose closure is the
unknot: the coefficient of `q ^ m` is `a⁻¹ - a` for odd `m ≥ 1` and zero otherwise, the
expansion of `(a - a⁻¹) / (q - q⁻¹)`. -/
theorem coeff_braidEulerCharacteristic_nil_one (m : ℤ) :
    (braidEulerCharacteristic 1 []).coeff m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0 := by
  rw [braidEulerCharacteristic_nil]
  exact coeff_eulerCharacteristic_of_eulerCoeff _ _
    (fun m => by rw [eulerCoeff_regular_one, sub_zero, sub_zero]) m

/-- The Euler characteristic of the empty braid word on one strand, whose closure is the
unknot, is `(a - a⁻¹) / (q - q⁻¹)`. -/
theorem braidEulerCharacteristic_nil_one :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEulerCharacteristic 1 [] =
      HahnSeries.single 0 (T 1 - T (-1)) := by
  rw [braidEulerCharacteristic_nil]
  exact eulerCharacteristic_of_eulerCoeff _ _
    fun m => by rw [eulerCoeff_regular_one, sub_zero, sub_zero]

/-! ### The braid words with one crossing on two strands -/

/-- The coefficients of the Euler characteristic of the Rouquier complex of the braid word
`σ_1` on two strands, normalised by an integer `w`.  The homology lies in cohomological degree
one and in Hochschild degrees one and two. -/
theorem eulerCoeff_rouquierEH_crossing (w m : ℤ) :
    eulerCoeff (rouquierEH ℚ 2 [(0, true)]) w m =
      if 1 ≤ m ∧ Odd m then (T (-w) - T (2 - w) : LaurentPolynomial ℤ) else 0 := by
  rw [eulerCoeff_of_finrank (rouquierEH ℚ 2 [(0, true)]) 1 1 (fun p => -1 ≤ p ∧ Odd p)
    HochschildHomologySanity.finrank_tripleHomology_rouquierEH_crossing]
  refine (if_congr ?_ ?_ rfl)
  · rw [Int.odd_iff, Int.odd_iff]
    push_cast
    omega
  · rw [show (2 * (1 : ℤ) - ((2 : ℕ) : ℤ) - w) = -w by push_cast; ring,
      show (2 * (1 : ℤ) + 2 - ((2 : ℕ) : ℤ) - w) = 2 - w by push_cast; ring]
    simp

/-- The Euler characteristic of the braid word `σ_1` on two strands, whose closure is the
unknot and whose exponent sum is `1`: the coefficient of `q ^ m` is `a⁻¹ - a` for odd `m ≥ 1`
and zero otherwise, as for the braid on one strand. -/
theorem coeff_braidEulerCharacteristic_crossing (m : ℤ) :
    (braidEulerCharacteristic 2 [(0, true)]).coeff m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0 := by
  have h : braidEulerCharacteristic 2 [(0, true)] =
      eulerCharacteristic (rouquierEH ℚ 2 [(0, true)]) 1 := by
    rw [braidEulerCharacteristic_eq_eulerCharacteristic]
    norm_num
  rw [h]
  exact coeff_eulerCharacteristic_of_eulerCoeff _ _
    (fun m => by rw [eulerCoeff_rouquierEH_crossing]; norm_num) m

/-- The Euler characteristic of the braid word `σ_1` on two strands is the Euler characteristic
of the empty braid word on one strand: both braids close to the unknot. -/
theorem braidEulerCharacteristic_crossing :
    braidEulerCharacteristic 2 [(0, true)] = braidEulerCharacteristic 1 [] := by
  apply HahnSeries.ext
  funext m
  rw [coeff_braidEulerCharacteristic_crossing, coeff_braidEulerCharacteristic_nil_one]

/-- Normalised by the integer `0` in place of the exponent sum `1`, the Euler characteristic of
the Rouquier complex of the braid word `σ_1` on two strands is not the Euler characteristic of
the empty braid word on one strand, although both braids close to the unknot. -/
theorem eulerCharacteristic_rouquierEH_crossing_zero_ne :
    eulerCharacteristic (rouquierEH ℚ 2 [(0, true)]) 0 ≠ braidEulerCharacteristic 1 [] := by
  intro h
  have hb : BddBelow (Function.support (eulerCoeff (rouquierEH ℚ 2 [(0, true)]) 0)) := by
    refine ⟨1, fun m hm => ?_⟩
    by_contra h'
    apply hm
    rw [eulerCoeff_rouquierEH_crossing, if_neg fun h'' => h' h''.1]
  have h1 := congrArg (fun x : LaurentSeries (LaurentPolynomial ℤ) => x.coeff 1) h
  simp only [coeff_braidEulerCharacteristic_nil_one] at h1
  rw [eulerCharacteristic, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow,
    eulerCoeff_rouquierEH_crossing, if_pos ⟨le_refl 1, odd_one⟩,
    if_pos ⟨le_refl 1, odd_one⟩] at h1
  have h2 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 0) h1
  simp at h2

/-- The coefficients of the Euler characteristic of the Rouquier complex of the braid word
`σ_1⁻¹` on two strands, normalised by an integer `w`.  The homology lies in cohomological
degree zero and in Hochschild degrees zero and one. -/
theorem eulerCoeff_rouquierEH_inverse_crossing (w m : ℤ) :
    eulerCoeff (rouquierEH ℚ 2 [(0, false)]) w m =
      if 1 ≤ m ∧ Odd m then (T (-2 - w) - T (-w) : LaurentPolynomial ℤ) else 0 := by
  rw [eulerCoeff_of_finrank (rouquierEH ℚ 2 [(0, false)]) 0 0 (fun p => -1 ≤ p ∧ Odd p)
    HochschildHomologySanity.finrank_tripleHomology_rouquierEH_inverse_crossing]
  refine (if_congr ?_ ?_ rfl)
  · rw [Int.odd_iff, Int.odd_iff]
    push_cast
    omega
  · rw [show (2 * (0 : ℤ) - ((2 : ℕ) : ℤ) - w) = -2 - w by push_cast; ring,
      show (2 * (0 : ℤ) + 2 - ((2 : ℕ) : ℤ) - w) = -w by push_cast; ring]
    simp

/-- The Euler characteristic of the braid word `σ_1⁻¹` on two strands, whose closure is the
unknot and whose exponent sum is `-1`: the coefficient of `q ^ m` is `a⁻¹ - a` for odd `m ≥ 1`
and zero otherwise, as for the braid on one strand. -/
theorem coeff_braidEulerCharacteristic_inverse_crossing (m : ℤ) :
    (braidEulerCharacteristic 2 [(0, false)]).coeff m =
      if 1 ≤ m ∧ Odd m then (T (-1) - T 1 : LaurentPolynomial ℤ) else 0 := by
  have h : braidEulerCharacteristic 2 [(0, false)] =
      eulerCharacteristic (rouquierEH ℚ 2 [(0, false)]) (-1) := by
    rw [braidEulerCharacteristic_eq_eulerCharacteristic]
    norm_num
  rw [h]
  exact coeff_eulerCharacteristic_of_eulerCoeff _ _
    (fun m => by rw [eulerCoeff_rouquierEH_inverse_crossing]; norm_num) m

/-- The Euler characteristic of the braid word `σ_1⁻¹` on two strands is the Euler
characteristic of the empty braid word on one strand: both braids close to the unknot. -/
theorem braidEulerCharacteristic_inverse_crossing :
    braidEulerCharacteristic 2 [(0, false)] = braidEulerCharacteristic 1 [] := by
  apply HahnSeries.ext
  funext m
  rw [coeff_braidEulerCharacteristic_inverse_crossing, coeff_braidEulerCharacteristic_nil_one]

/-! ### The empty braid word on two strands and the skein relation -/

/-- The coefficients of the Euler characteristic of the regular bimodule in two variables. -/
theorem eulerCoeff_regular_two (w m : ℤ) :
    eulerCoeff (regular ℚ 2) w m =
      if 2 ≤ m ∧ Even m then
        (m / 2) • (T (-2 - w) - 2 • T (-w) + T (2 - w) : LaurentPolynomial ℤ)
      else 0 := by
  unfold eulerCoeff
  by_cases hm : 2 ≤ m ∧ Even m
  · rw [if_pos hm]
    obtain ⟨h2, c, hc⟩ := hm
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c - 1)
    have hp : m - ((2 : ℕ) : ℤ) = 2 * (d : ℤ) := by push_cast; omega
    have hm2 : m / 2 = (d : ℤ) + 1 := by omega
    have hr : ∀ i j : ℤ, Module.finrank ℚ (tripleHomology (regular ℚ 2) i (2 * (d : ℤ)) j) =
        if j = 0 ∧ 0 ≤ i then Nat.choose 2 i.toNat * (d + 1) else 0 := by
      intro i j
      rw [finrank_tripleHomology_regular, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
        Int.toNat_natCast, Nat.multichoose_two]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2, -, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by positivity, ⟨d, by ring⟩⟩
    rw [hp, hm2]
    have hsupp : (Function.support fun x : ℤ × ℤ =>
        (((x.1 + x.2).negOnePow : ℤ) *
          (Module.finrank ℚ (tripleHomology (regular ℚ 2) x.1 (2 * (d : ℤ)) x.2) : ℤ)) •
            (T (2 * x.1 - ((2 : ℕ) : ℤ) - w) : LaurentPolynomial ℤ)) ⊆
        ↑({(0, 0), (1, 0), (2, 0)} : Finset (ℤ × ℤ)) := by
      rintro ⟨i, j⟩ hx
      by_contra hmem
      apply hx
      simp only [hr]
      by_cases hij : j = 0 ∧ 0 ≤ i
      · obtain ⟨rfl, hi⟩ := hij
        have h3 : 2 < i.toNat := by
          by_contra h3
          apply hmem
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp
        rw [if_pos ⟨rfl, hi⟩, Nat.choose_eq_zero_of_lt h3]
        simp
      · rw [if_neg hij]
        simp
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp only [hr]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have e0 : (2 * (0 : ℤ) - ((2 : ℕ) : ℤ) - w) = -2 - w := by push_cast; ring
    have e1 : (2 * (1 : ℤ) - ((2 : ℕ) : ℤ) - w) = -w := by push_cast; ring
    have e2 : (2 * (2 : ℤ) - ((2 : ℕ) : ℤ) - w) = 2 - w := by push_cast; ring
    have s0 : (((0 : ℤ) + 0).negOnePow : ℤ) = 1 := by simp
    have s1 : (((1 : ℤ) + 0).negOnePow : ℤ) = -1 := by simp
    have s2 : (((2 : ℤ) + 0).negOnePow : ℤ) = 1 := by
      rw [Int.negOnePow_even _ ⟨1, by norm_num⟩, Units.val_one]
    dsimp only
    rw [e0, e1, e2, s0, s1, s2, if_pos ⟨rfl, le_refl 0⟩, if_pos ⟨rfl, by norm_num⟩,
      if_pos ⟨rfl, by norm_num⟩]
    have c0 : Nat.choose 2 (0 : ℤ).toNat = 1 := rfl
    have c1 : Nat.choose 2 (1 : ℤ).toNat = 2 := rfl
    have c2 : Nat.choose 2 (2 : ℤ).toNat = 1 := rfl
    rw [c0, c1, c2]
    push_cast
    module
  · rw [if_neg hm]
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    rw [finrank_tripleHomology_regular, if_neg]
    · simp
    · rintro ⟨-, -, h0, c, hc⟩
      exact hm ⟨by push_cast at h0; omega, c + 1, by push_cast at hc; omega⟩

/-- The Euler characteristic of the empty braid word on two strands, whose closure is the
unlink of two components: the coefficient of `q ^ m` is `(m / 2) * (a⁻¹ - a) ^ 2` for even
`m ≥ 2` and zero otherwise, the expansion of the square of `(a - a⁻¹) / (q - q⁻¹)`. -/
theorem coeff_braidEulerCharacteristic_nil_two (m : ℤ) :
    (braidEulerCharacteristic 2 []).coeff m =
      if 2 ≤ m ∧ Even m then (m / 2) • (T (-1) - T 1 : LaurentPolynomial ℤ) ^ 2 else 0 := by
  have hb : BddBelow (Function.support (eulerCoeff (regular ℚ 2) 0)) := by
    refine ⟨2, fun m hm => ?_⟩
    by_contra h'
    apply hm
    rw [eulerCoeff_regular_two, if_neg fun h'' => h' h''.1]
  have hsq : (T (-2 - 0) - 2 • T (-0) + T (2 - 0) : LaurentPolynomial ℤ) = (T (-1) - T 1) ^ 2 := by
    rw [sq, sub_mul, mul_sub, mul_sub, ← T_add, ← T_add, ← T_add, ← T_add]
    norm_num
    ring
  rw [braidEulerCharacteristic_nil, eulerCharacteristic, dif_pos hb,
    HahnSeries.coeff_ofSuppBddBelow, eulerCoeff_regular_two, hsq]

/-- The Euler characteristic of the empty braid word on two strands, whose closure is the
unlink of two components, is not the Euler characteristic of the empty braid word on one
strand, whose closure is the unknot: the coefficients of `q` differ. -/
theorem braidEulerCharacteristic_nil_two_ne :
    braidEulerCharacteristic 2 [] ≠ braidEulerCharacteristic 1 [] := by
  intro h
  have h1 := congrArg (fun x : LaurentSeries (LaurentPolynomial ℤ) => x.coeff 1) h
  simp only [coeff_braidEulerCharacteristic_nil_two, coeff_braidEulerCharacteristic_nil_one] at h1
  rw [if_neg (by norm_num), if_pos ⟨le_refl 1, odd_one⟩] at h1
  have h2 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 1) h1
  simp at h2

/-- The skein relation at the crossing of the one-crossing diagrams of the unknot: for the
braid words `σ_1` and `σ_1⁻¹` and the empty word on two strands, whose closure is the unlink of
two components, the Euler characteristics satisfy
`a * χ(σ_1) - a⁻¹ * χ(σ_1⁻¹) = (q - q⁻¹) * χ(1)`. -/
theorem braidEulerCharacteristic_skein :
    HahnSeries.C (T 1) * braidEulerCharacteristic 2 [(0, true)] -
        HahnSeries.C (T (-1)) * braidEulerCharacteristic 2 [(0, false)] =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEulerCharacteristic 2 [] := by
  apply HahnSeries.ext
  funext m
  rw [HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_braidEulerCharacteristic_crossing,
    coeff_braidEulerCharacteristic_inverse_crossing, sub_mul, HahnSeries.coeff_sub,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
    coeff_braidEulerCharacteristic_nil_two, coeff_braidEulerCharacteristic_nil_two]
  have hT : (T 1 : LaurentPolynomial ℤ) • (T (-1) - T 1 : LaurentPolynomial ℤ) -
      (T (-1) : LaurentPolynomial ℤ) • (T (-1) - T 1 : LaurentPolynomial ℤ) =
        -(T (-1) - T 1 : LaurentPolynomial ℤ) ^ 2 := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  by_cases ho : 1 ≤ m ∧ Odd m
  · obtain ⟨h1, c, hc⟩ := ho
    have hp : 2 ≤ m - -1 ∧ Even (m - -1) := ⟨by omega, c + 1, by omega⟩
    rw [if_pos ⟨h1, c, hc⟩, hT, if_pos hp, show (m - -1) / 2 = c + 1 by omega]
    by_cases h3 : 3 ≤ m
    · have hq : 2 ≤ m - 1 ∧ Even (m - 1) := ⟨by omega, c, by omega⟩
      rw [if_pos hq, show (m - 1) / 2 = c by omega]
      module
    · have hq : ¬(2 ≤ m - 1 ∧ Even (m - 1)) := fun h => by have := h.1; omega
      rw [if_neg hq]
      obtain rfl : c = 0 := by omega
      module
  · rw [if_neg ho, smul_zero, smul_zero, sub_zero]
    by_cases he : Even m
    · obtain ⟨c, hc⟩ := he
      have hq1 : ¬(2 ≤ m - 1 ∧ Even (m - 1)) := fun h => by obtain ⟨d, hd⟩ := h.2; omega
      have hq2 : ¬(2 ≤ m - -1 ∧ Even (m - -1)) := fun h => by obtain ⟨d, hd⟩ := h.2; omega
      rw [if_neg hq1, if_neg hq2, sub_zero]
    · have hodd : Odd m := Int.not_even_iff_odd.mp he
      have hlt : m < 1 := by
        by_contra h'
        exact ho ⟨by omega, hodd⟩
      have hq1 : ¬(2 ≤ m - 1 ∧ Even (m - 1)) := fun h => by have := h.1; omega
      have hq2 : ¬(2 ≤ m - -1 ∧ Even (m - -1)) := fun h => by have := h.1; omega
      rw [if_neg hq1, if_neg hq2, sub_zero]

/-- The Euler characteristic of the empty braid word on two strands, whose closure is the
unlink of two components, is the square of `(a - a⁻¹) / (q - q⁻¹)`, the value on the unknot. -/
theorem braidEulerCharacteristic_nil_two :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) ^ 2 *
        braidEulerCharacteristic 2 [] =
      HahnSeries.single 0 ((T 1 - T (-1)) ^ 2) := by
  rw [sq, mul_assoc, ← braidEulerCharacteristic_skein, braidEulerCharacteristic_crossing,
    braidEulerCharacteristic_inverse_crossing, mul_sub, mul_left_comm,
    braidEulerCharacteristic_nil_one, mul_left_comm, braidEulerCharacteristic_nil_one,
    HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, add_zero, ← HahnSeries.single_sub, ← sub_mul, sq]

/-! ### The normalising integer and complexes without homology -/

/-- Raising the normalising integer by one divides the Euler characteristic by `a`. -/
theorem eulerCoeff_add_one (M : BimoduleComplex k n) (w m : ℤ) :
    eulerCoeff M (w + 1) m = T (-1) * eulerCoeff M w m := by
  unfold eulerCoeff
  have hinj : Function.Injective (AddMonoidHom.mulLeft (T (-1) : LaurentPolynomial ℤ)) := by
    intro x y hxy
    have := congrArg (fun z => (T 1 : LaurentPolynomial ℤ) * z) hxy
    simpa [← mul_assoc, ← T_add] using this
  have h := AddMonoidHom.map_finsum_of_injective
    (AddMonoidHom.mulLeft (T (-1) : LaurentPolynomial ℤ)) hinj
    (fun x : ℤ × ℤ => (((x.1 + x.2).negOnePow : ℤ) *
      (Module.finrank k (tripleHomology M x.1 (m - n) x.2) : ℤ)) •
        (T (2 * x.1 - n - w) : LaurentPolynomial ℤ))
  rw [AddMonoidHom.coe_mulLeft] at h
  rw [h]
  refine finsum_congr fun x => ?_
  rw [mul_smul_comm, ← T_add]
  congr 2
  ring

/-- A complex without triply graded homology has Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero [Nontrivial k] (M : BimoduleComplex k n)
    (h : ∀ i p b : ℤ, Subsingleton (tripleHomology M i p b)) (w : ℤ) :
    eulerCharacteristic M w = 0 := by
  have h0 : eulerCoeff M w = 0 := by
    funext m
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    have := h x.1 (m - n) x.2
    rw [Module.finrank_zero_of_subsingleton]
    simp
  unfold eulerCharacteristic
  split_ifs with hb
  · rw [HahnSeries.ofSuppBddBelow_eq_zero]
    exact h0
  · rfl

/-- The cone of an identity map has Euler characteristic zero. -/
theorem eulerCharacteristic_idCone [Nontrivial k] (M : BimoduleComplex k n) (w : ℤ) :
    eulerCharacteristic (HochschildHomologySanity.idCone M) w = 0 :=
  eulerCharacteristic_eq_zero _
    (fun i p b => HochschildHomologySanity.subsingleton_tripleHomology_idCone M i p b) w

/-- Raising the normalising integer by one divides the Euler characteristic by `a`. -/
theorem eulerCharacteristic_add_one (M : BimoduleComplex k n) (w : ℤ) :
    eulerCharacteristic M (w + 1) = HahnSeries.C (T (-1)) * eulerCharacteristic M w := by
  have hsupp : Function.support (eulerCoeff M (w + 1)) = Function.support (eulerCoeff M w) := by
    ext m
    rw [Function.mem_support, Function.mem_support, eulerCoeff_add_one]
    constructor
    · intro h h0
      exact h (by rw [h0, mul_zero])
    · intro h h0
      apply h
      have := congrArg (fun z => (T 1 : LaurentPolynomial ℤ) * z) h0
      simpa [← mul_assoc, ← T_add] using this
  unfold eulerCharacteristic
  by_cases hb : BddBelow (Function.support (eulerCoeff M w))
  · rw [dif_pos hb, dif_pos (hsupp ▸ hb)]
    apply HahnSeries.ext
    funext m
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_ofSuppBddBelow,
      HahnSeries.coeff_ofSuppBddBelow, eulerCoeff_add_one, smul_eq_mul]
  · rw [dif_neg hb, dif_neg (hsupp ▸ hb), mul_zero]

/-! ### Every braid word, and the right-handed trefoil -/

/-- The coefficients of the Euler characteristic of a complex vanish below some power of `q` if
the polynomial degrees of the pieces of its triply graded homology that are not zero are
bounded below. -/
theorem bddBelow_support_eulerCoeff [Nontrivial k] (M : BimoduleComplex k n) (w : ℤ)
    (h : BddBelow {p : ℤ | ∃ i b : ℤ, Nontrivial (tripleHomology M i p b)}) :
    BddBelow (Function.support (eulerCoeff M w)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c + n, fun m hm => ?_⟩
  by_contra hlt
  refine hm (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
  have hs : Subsingleton (tripleHomology M x.1 (m - n) x.2) := by
    by_contra hns
    have := hc ⟨x.1, x.2, not_subsingleton_iff_nontrivial.mp hns⟩
    omega
  rw [Module.finrank_zero_of_subsingleton]
  simp

/-- No default value enters the Euler characteristic of a braid word.  Every piece of the triply
graded homology of the Rouquier complex over `ℚ` is finite-dimensional, so that its rank is its
dimension; for each polynomial degree only finitely many pieces are not zero, so that every
coefficient is a finite sum; and the coefficients vanish below some power of `q`, so that the
series is the one with these coefficients. -/
theorem braidEulerCharacteristic_no_default (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (∀ i p b : ℤ, Module.Finite ℚ (tripleHomology (rouquierEH ℚ n w) i p b)) ∧
    (∀ p : ℤ, {x : ℤ × ℤ | Nontrivial (tripleHomology (rouquierEH ℚ n w) x.1 p x.2)}.Finite) ∧
    BddBelow (Function.support (eulerCoeff (rouquierEH ℚ n w)
      (Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))))) ∧
    ∀ m : ℤ, (braidEulerCharacteristic n w).coeff m =
      eulerCoeff (rouquierEH ℚ n w)
        (Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) m := by
  obtain ⟨h1, h2, h3⟩ := finite_tripleHomology_rouquierEH (K := ℚ) w
  have hb := bddBelow_support_eulerCoeff (rouquierEH ℚ n w)
    (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) h3
  refine ⟨h1, h2, hb, fun m => ?_⟩
  rw [braidEulerCharacteristic, eulerCharacteristic, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow]

/-- The series `q - q⁻¹` is a unit of the ring of Laurent series in `q`. -/
theorem exists_unit_eq :
    ∃ u : (LaurentSeries (LaurentPolynomial ℤ))ˣ,
      (u : LaurentSeries (LaurentPolynomial ℤ)) =
        HahnSeries.single 1 1 - HahnSeries.single (-1) 1 := by
  have h1 : IsUnit (HahnSeries.single (-1) 1 : LaurentSeries (LaurentPolynomial ℤ)) :=
    IsUnit.of_mul_eq_one (HahnSeries.single 1 1) (by
      rw [HahnSeries.single_mul_single]
      norm_num)
  have h2 : IsUnit (1 - HahnSeries.single 2 1 : LaurentSeries (LaurentPolynomial ℤ)) := by
    refine HahnSeries.isUnit_of_orderTop_pos ?_
    rw [sub_sub_cancel_left, HahnSeries.orderTop_neg, HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have e : (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 :
      LaurentSeries (LaurentPolynomial ℤ)) =
      -(HahnSeries.single (-1) 1 * (1 - HahnSeries.single 2 1)) := by
    rw [mul_sub, mul_one, HahnSeries.single_mul_single]
    norm_num
  obtain ⟨u, hu⟩ := (h1.mul h2).neg
  exact ⟨u, hu.trans e.symm⟩

/-- The Euler characteristic of a braid word is the HOMFLY-PT polynomial of the closure of the
braid: for every braid word `w` on `n ≥ 1` strands,
`(q - q⁻¹) * χ(w) = (a - a⁻¹) * P(a, q - q⁻¹)`, where `P(a, z)` is the HOMFLY-PT polynomial of
the closure diagram of `w`, with the value `1` on the unknot, and the unit `u` of the ring of
Laurent series is `q - q⁻¹`. -/
theorem braidEulerCharacteristic_mul_eq_homflyPT {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (u : (LaurentSeries (LaurentPolynomial ℤ))ˣ)
    (hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1) :
    (u : LaurentSeries (LaurentPolynomial ℤ)) * braidEulerCharacteristic n w =
      HahnSeries.C (T 1 - T (-1)) *
        LaurentPolynomial.eval₂ HahnSeries.C u
          (LinkPoly.homflyPT (Braid.closureDiagram w) (Braid.closureOrientation w)) :=
  eulerCharacteristic_rouquierEH_mul_eq_homflyPT hn w u hu

/-- The decision tree of the skein-template algorithm on the closure diagram of the braid word
`σ_1³` on two strands. -/
theorem skeinTemplateLeaves_closureDiagram_trefoil :
    LinkPoly.skeinTemplateLeaves
        (Braid.closureDiagram ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation [(0, true), (0, true), (0, true)]) [] =
      [(0, 0, -2, 1), (1, 0, -3, 2), (2, 0, -2, 1)] := by
  decide

/-- The HOMFLY-PT polynomial of the closure diagram of the braid word `σ_1³` on two strands, a
diagram of the right-handed trefoil: `(2 * a⁻² - a⁻⁴) + a⁻² * z²`. -/
theorem homflyPT_closureDiagram_trefoil :
    LinkPoly.homflyPT
        (Braid.closureDiagram ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation [(0, true), (0, true), (0, true)]) =
      2 * C (T (-2)) - C (T (-4)) + C (T (-2)) * T 2 := by
  rw [LinkPoly.homflyPT, LinkPoly.skeinTemplateSum, skeinTemplateLeaves_closureDiagram_trefoil]
  exact LaurentList.sum_terms_eq (m := [(-2, 0, 2), (-4, 0, -1), (-2, 2, 1)]) (-1) 1 (-1) (-1)
    (fun c => c - 1) (by simp) (by decide)
    (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

/-- The Euler characteristic of the braid word `σ_1³` on two strands, whose closure is the
right-handed trefoil, the torus knot of type `(2, 3)`:
`(q - q⁻¹) * χ = (a - a⁻¹) * (a⁻² * q² + a⁻² * q⁻² - a⁻⁴)`.  The second factor is the
HOMFLY-PT polynomial `(2 * a⁻² - a⁻⁴) + a⁻² * z²` of the knot at `z = q - q⁻¹`. -/
theorem braidEulerCharacteristic_trefoil :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEulerCharacteristic 2 [(0, true), (0, true), (0, true)] =
      HahnSeries.C (T 1 - T (-1)) *
        (HahnSeries.single 2 (T (-2)) + HahnSeries.single (-2) (T (-2)) -
          HahnSeries.single 0 (T (-4))) := by
  obtain ⟨u, hu⟩ := exists_unit_eq
  rw [← hu, braidEulerCharacteristic_mul_eq_homflyPT (by norm_num) _ u hu,
    homflyPT_closureDiagram_trefoil]
  congr 1
  have hsq : (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) ^ 2 =
      HahnSeries.single 2 1 + HahnSeries.single (-2) 1 - 2 * HahnSeries.single 0 1 := by
    rw [sq, sub_mul, mul_sub, mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    norm_num
    ring
  have hC : ∀ c : LaurentPolynomial ℤ, ∀ m : ℤ,
      (HahnSeries.C c : LaurentSeries (LaurentPolynomial ℤ)) * HahnSeries.single m 1 =
        HahnSeries.single m c := fun c m => by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [map_add, map_sub, map_mul, map_mul, eval₂_C, eval₂_C, map_ofNat,
    eval₂_T, zpow_ofNat, Units.val_pow_eq_pow_val, hu, hsq, mul_sub, mul_add, hC, hC,
    mul_left_comm, hC]
  simp only [HahnSeries.C_apply]
  ring

/-! ### Markov moves, the skein relation and the torus knots on two strands -/

/-- The Euler characteristic is an invariant of the closure: two braid words, on any numbers of
strands, have the same Euler characteristic if their braids are Markov equivalent.  No shift
of the gradings is left. -/
theorem braidEulerCharacteristic_eq_of_markovEquiv {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    braidEulerCharacteristic n w = braidEulerCharacteristic n' w' :=
  eulerCharacteristic_rouquierEH_eq_of_markovEquiv w w' h

/-- Two words of the same braid have the same Euler characteristic. -/
theorem braidEulerCharacteristic_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    braidEulerCharacteristic n w = braidEulerCharacteristic n w' :=
  braidEulerCharacteristic_eq_of_markovEquiv w w' (h ▸ Relation.EqvGen.refl _)

/-- The skein relation at a letter of a braid word: for braid words `x`, `y` on `n` strands and
a generator `σ_i`, the Euler characteristics satisfy
`a * χ(x σ_i y) - a⁻¹ * χ(x σ_i⁻¹ y) = (q - q⁻¹) * χ(x y)`. -/
theorem braidEulerCharacteristic_skein_append {n : ℕ} (x y : List (Fin (n - 1) × Bool))
    (i : Fin (n - 1)) :
    HahnSeries.C (T 1) * braidEulerCharacteristic n (x ++ (i, true) :: y) -
        HahnSeries.C (T (-1)) * braidEulerCharacteristic n (x ++ (i, false) :: y) =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEulerCharacteristic n (x ++ y) :=
  eulerCharacteristic_rouquierEH_skein x y i

/-- The Euler characteristics `χ_m` of the braid words `σ_1^m` on two strands satisfy
`a * χ_(m+2) - a⁻¹ * χ_m = (q - q⁻¹) * χ_(m+1)`. -/
theorem braidEulerCharacteristic_replicate_add_two (m : ℕ) :
    HahnSeries.C (T 1) * braidEulerCharacteristic 2 (List.replicate (m + 2) (0, true)) -
        HahnSeries.C (T (-1)) * braidEulerCharacteristic 2 (List.replicate m (0, true)) =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEulerCharacteristic 2 (List.replicate (m + 1) (0, true)) := by
  have h := braidEulerCharacteristic_skein_append (n := 2) (List.replicate (m + 1) (0, true)) [] 0
  rw [List.append_nil, ← List.replicate_succ'] at h
  have e : braidEulerCharacteristic 2 (List.replicate (m + 1) (0, true) ++ [(0, false)]) =
      braidEulerCharacteristic 2 (List.replicate m (0, true)) :=
    braidEulerCharacteristic_eq_of_mk_eq (by
      rw [List.replicate_succ', List.append_assoc]
      refine congrArg _ ?_
      have := Quot.sound (FreeGroup.Red.Step.not (L₁ := List.replicate m ((0 : Fin (2 - 1)), true))
        (L₂ := []) (x := (0 : Fin (2 - 1))) (b := true))
      rw [List.append_nil] at this
      exact this)
  rw [e] at h
  exact h

/-- In a commutative ring with elements `a`, `q` and their inverses `a'`, `q'`, a sequence with
`a * X_(m+2) - a' * X_m = (q - q') * X_(m+1)`, `(q - q')² * X_0 = (a - a')²` and
`(q - q') * X_1 = a - a'` satisfies
`(q - q')² * (q + q') * X_m = (a - a') * a'ᵐ * ((a q - a' q') qᵐ + (-1)ᵐ (a q' - a' q) q'ᵐ)`. -/
theorem eq_of_skein_recursion {R : Type*} [CommRing R] (a a' q q' : R) (ha : a * a' = 1)
    (hq : q * q' = 1) (X : ℕ → R) (h0 : (q - q') ^ 2 * X 0 = (a - a') ^ 2)
    (h1 : (q - q') * X 1 = a - a')
    (hrec : ∀ m, a * X (m + 2) - a' * X m = (q - q') * X (m + 1)) (m : ℕ) :
    (q - q') ^ 2 * (q + q') * X m =
      (a - a') * a' ^ m *
        ((a * q - a' * q') * q ^ m + (-1) ^ m * (a * q' - a' * q) * q' ^ m) := by
  induction m using Nat.twoStepInduction with
  | zero => linear_combination (q + q') * h0
  | one =>
    linear_combination (q - q') * (q + q') * h1 - (a - a') * (q ^ 2 - q' ^ 2) * ha
  | more m ih0 ih1 =>
    linear_combination ((q - q') ^ 2 * (q + q') * a') * hrec m + a' ^ 2 * ih0 +
      a' * (q - q') * ih1 - (q - q') ^ 2 * (q + q') * X (m + 2) * ha -
      (a - a') * a' ^ (m + 2) *
        ((a * q - a' * q') * q ^ m + (-1) ^ m * (a * q' - a' * q) * q' ^ m) * hq

/-- If moreover `1 - q⁴` is a unit, the terms of odd index of such a sequence are given by
`(q - q') * X_(2r+1) = (a - a') * (a'^(2r) * S_(r+1) - a'^(2r+2) * S_r)`, where `S_j` is the sum
of the `j` products `q^(2k) * q'^(2(j-1-k))`. -/
theorem eq_of_skein_recursion_odd {R : Type*} [CommRing R] (a a' q q' : R) (ha : a * a' = 1)
    (hq : q * q' = 1) (hu : IsUnit (1 - q ^ 4)) (X : ℕ → R)
    (h0 : (q - q') ^ 2 * X 0 = (a - a') ^ 2) (h1 : (q - q') * X 1 = a - a')
    (hrec : ∀ m, a * X (m + 2) - a' * X m = (q - q') * X (m + 1)) (r : ℕ) :
    (q - q') * X (2 * r + 1) =
      (a - a') *
        (a' ^ (2 * r) * ∑ k ∈ Finset.range (r + 1), (q ^ 2) ^ k * (q' ^ 2) ^ (r + 1 - 1 - k) -
          a' ^ (2 * r + 2) * ∑ k ∈ Finset.range r, (q ^ 2) ^ k * (q' ^ 2) ^ (r - 1 - k)) := by
  have key := eq_of_skein_recursion a a' q q' ha hq X h0 h1 hrec (2 * r + 1)
  rw [Odd.neg_one_pow ⟨r, rfl⟩] at key
  have hS1 := geom_sum₂_mul (q ^ 2) (q' ^ 2) (r + 1)
  have hS2 := geom_sum₂_mul (q ^ 2) (q' ^ 2) r
  have hu' : IsUnit (q ^ 2 - q' ^ 2) := by
    have u1 : IsUnit (q' ^ 2) := (IsUnit.of_mul_eq_one q (by rw [mul_comm]; exact hq)).pow 2
    have e : q ^ 2 - q' ^ 2 = -(q' ^ 2 * (1 - q ^ 4)) := by
      linear_combination (-(q ^ 2 * (q * q' + 1))) * hq
    rw [e]
    exact (u1.mul hu).neg
  refine hu'.mul_left_cancel ?_
  linear_combination key - (a - a') * a' ^ (2 * r) * hS1 + (a - a') * a' ^ (2 * r + 2) * hS2 +
    (a - a') * a' ^ (2 * r) * (q ^ (2 * r + 2) - q' ^ (2 * r + 2)) * ha -
    (a - a') * a' ^ (2 * r + 2) * (q ^ (2 * r) - q' ^ (2 * r)) * hq

/-- The monomial `a⁻ᵉ * q^(2k - 2j)` of the ring of Laurent series in `q` with coefficients
Laurent polynomials in `a`, as a product of powers of `a⁻¹`, `q²` and `q⁻²`. -/
theorem C_pow_mul_single_pow_mul_single_pow (e k j : ℕ) :
    (HahnSeries.C (T (-1)) : LaurentSeries (LaurentPolynomial ℤ)) ^ e *
        ((HahnSeries.single 1 (1 : LaurentPolynomial ℤ) ^ 2) ^ k *
          (HahnSeries.single (-1) (1 : LaurentPolynomial ℤ) ^ 2) ^ j) =
      HahnSeries.single (2 * (k : ℤ) - 2 * j) (T (-(e : ℤ))) := by
  rw [← map_pow, T_pow, ← pow_mul, ← pow_mul, HahnSeries.single_pow, HahnSeries.single_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_pow,
    one_pow, mul_one, mul_one]
  have e1 : (0 : ℤ) + ((2 * k) • (1 : ℤ) + (2 * j) • (-1 : ℤ)) = 2 * (k : ℤ) - 2 * j := by
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [e1, mul_neg_one]

/-- The Euler characteristic of the braid word `σ_1^(2r+1)` on two strands, whose closure is
the torus knot of type `(2, 2r + 1)`:
`(q - q⁻¹) * χ = (a - a⁻¹) * (a^(-2r) * (q^(-2r) + q^(4-2r) + ⋯ + q^(2r)) -
a^(-2r-2) * (q^(2-2r) + q^(6-2r) + ⋯ + q^(2r-2)))`.
The second factor has `2r + 1` terms, `r + 1` with the sign `+` and `r` with the sign `-`; for
`r = 0` it is `1`, the unknot, and for `r = 1` it is the value on the right-handed trefoil. -/
theorem braidEulerCharacteristic_torusKnot (r : ℕ) :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEulerCharacteristic 2 (List.replicate (2 * r + 1) (0, true)) =
      HahnSeries.C (T 1 - T (-1)) *
        (∑ k ∈ Finset.range (r + 1),
            HahnSeries.single (4 * (k : ℤ) - 2 * r) (T (-(2 * (r : ℤ)))) -
          ∑ k ∈ Finset.range r,
            HahnSeries.single (4 * (k : ℤ) - 2 * r + 2) (T (-(2 * (r : ℤ)) - 2))) := by
  have hA : (HahnSeries.C (T 1) : LaurentSeries (LaurentPolynomial ℤ)) *
      HahnSeries.C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]
    norm_num
  have hQ : (HahnSeries.single 1 (1 : LaurentPolynomial ℤ)) * HahnSeries.single (-1) 1 = 1 := by
    rw [HahnSeries.single_mul_single]
    norm_num
  have hu : IsUnit (1 - HahnSeries.single (1 : ℤ) (1 : LaurentPolynomial ℤ) ^ 4) := by
    refine HahnSeries.isUnit_of_orderTop_pos ?_
    rw [sub_sub_cancel_left, HahnSeries.orderTop_neg, HahnSeries.single_pow, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have h0 : (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) ^ 2 *
      braidEulerCharacteristic 2 (List.replicate 0 (0, true)) =
      (HahnSeries.C (T 1) - HahnSeries.C (T (-1))) ^ 2 := by
    rw [List.replicate_zero, braidEulerCharacteristic_nil_two, ← map_sub, ← map_pow,
      HahnSeries.C_apply]
  have h1 : (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
      braidEulerCharacteristic 2 (List.replicate 1 (0, true)) =
      HahnSeries.C (T 1) - HahnSeries.C (T (-1)) := by
    rw [List.replicate_one, braidEulerCharacteristic_crossing, braidEulerCharacteristic_nil_one,
      ← map_sub, HahnSeries.C_apply]
  rw [eq_of_skein_recursion_odd _ _ _ _ hA hQ hu
    (fun m => braidEulerCharacteristic 2 (List.replicate m (0, true))) h0 h1
    braidEulerCharacteristic_replicate_add_two r, map_sub, Finset.mul_sum, Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e1 : 2 * (k : ℤ) - 2 * ((r : ℤ) - k) = 4 * k - 2 * r := by ring
    have e2 : -((2 * r : ℕ) : ℤ) = -(2 * (r : ℤ)) := by push_cast; ring
    rw [C_pow_mul_single_pow_mul_single_pow, show r + 1 - 1 - k = r - k by omega,
      Nat.cast_sub hk', e1, e2]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 ≤ r := Finset.mem_range.mp hk
    have e1 : 2 * (k : ℤ) - 2 * ((r : ℤ) - ((k + 1 : ℕ) : ℤ)) = 4 * k - 2 * r + 2 := by
      push_cast; ring
    have e2 : -((2 * r + 2 : ℕ) : ℤ) = -(2 * (r : ℤ)) - 2 := by push_cast; ring
    rw [C_pow_mul_single_pow_mul_single_pow, show r - 1 - k = r - (k + 1) by omega,
      Nat.cast_sub hk', e1, e2]

end Soergel.EulerCharacteristicSanity
