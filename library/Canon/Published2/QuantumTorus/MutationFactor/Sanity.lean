import Canon.Published2.QuantumTorus.Mutation.Sanity
import Canon.Published2.QuantumTorus.MutationFactor

/-!
# Tests of the factors of quantum mutations

* They are the ratios of quantum dilogarithms of the library, with the opposite integer.
* The mutation automorphism and the conjugation by the quantum dilogarithm multiply all generators
  by them.
* Values for small integers.
-/

namespace Published2.QuantumTorus.MutationFactorSanity

open Skein Skein.QuantumTorus

section DivisionRing

variable {R D : Type*} [CommRing R] [DivisionRing D] [Algebra R D] (q : Rˣ) (x : D)

/-- The factor of `-r` is the product of `r` binomials. -/
theorem mutationFactor_neg (r : ℕ) : mutationFactor q x (-r) =
    ((List.range r).map fun k => 1 + (q : R) ^ (2 * k + 1) • x).prod := by
  rw [mutationFactor, if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast]

/-- The factor of `r` is the inverse of a product of `r` binomials. -/
theorem mutationFactor_natCast (r : ℕ) : mutationFactor q x r =
    ((List.range r).map fun k => 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * k + 1) • x).prod⁻¹ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [mutationFactor]
  · rw [mutationFactor, if_neg (by omega), Int.natAbs_natCast]

/-- The binomials with negative powers of the parameter, multiplied in the opposite order. -/
theorem prod_range_inv (r : ℕ) :
    ((List.range r).map fun k => 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * k + 1) • x).prod =
      dilogPoly q (((q ^ (2 * -(r : ℤ)) : Rˣ) : R) • x) r := by
  have hcomm (a : ℤ) (c : R) (n : ℕ) : Commute (dilogFactor q x a) (dilogPoly q (c • x) n) := by
    have h (b : ℤ) : Commute (dilogFactor q x a) (dilogFactor q (c • x) b) :=
      ((Commute.one_left _).add_left ((Commute.one_right _).add_right
        ((((Commute.refl x).smul_right c).smul_right _)) |>.smul_left _))
    induction n with
    | zero => exact Commute.one_right _
    | succ n ih => exact ih.mul_right (h n)
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, add_comm r 1, dilogPoly_add, dilogPoly_succ, dilogPoly_zero, one_mul,
      dilogFactor_smul, smul_smul, ← Units.val_mul, ← zpow_add]
    have h1 : 2 * ((1 : ℕ) : ℤ) + 2 * -((1 + r : ℕ) : ℤ) = 2 * -(r : ℤ) := by push_cast; ring
    have h2 : 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * r + 1) • x =
        dilogFactor q x (-((1 + r : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) := by
      have h : 2 * (-((1 + r : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) + 1 = -((2 * r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [dilogFactor, h, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [h1, h2]
    exact (hcomm _ _ r).symm.eq

/-- The factor of `n` is the ratio `Ψ(x) / Ψ(q ^ (-2 n) x)` of quantum dilogarithms. -/
theorem mutationFactor_eq_dilogRatio (n : ℤ) : mutationFactor q x n = dilogRatio q x (-n) := by
  obtain ⟨r, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [mutationFactor_natCast, dilogRatio_neg_natCast, prod_range_inv]
  · rw [mutationFactor_neg, neg_neg, dilogRatio_natCast, dilogPoly_eq_prod_range]

/-- Values at `0`, `-1`, `-2` and `1`. -/
theorem mutationFactor_values : mutationFactor q x 0 = 1 ∧ mutationFactor q x (-1) = 1 + (q : R) • x ∧
    mutationFactor q x (-2) = (1 + (q : R) • x) * (1 + (q : R) ^ 3 • x) ∧
    mutationFactor q x 1 = (1 + ((q⁻¹ : Rˣ) : R) • x)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mutationFactor, List.range_succ]

/-- Values for the parameter `2` and the rational number `1`: `(1 + 2) (1 + 8) = 27` at `-2` and
`((1 + 1 / 2) (1 + 1 / 8))⁻¹ = 16 / 27` at `2`. -/
theorem mutationFactor_two : mutationFactor (Units.mk0 (2 : ℚ) two_ne_zero) (1 : ℚ) (-2) = 27 ∧
    mutationFactor (Units.mk0 (2 : ℚ) two_ne_zero) (1 : ℚ) 2 = 16 / 27 := by
  norm_num [mutationFactor, List.range_succ]

end DivisionRing

/-! ### Mutations -/

variable {R : Type*} [CommRing R] [IsDomain R] {v : Rˣ} {L : Type*} [AddCommGroup L] [UniqueSums L]
  {ω : L →+ L →+ ℤ}

/-- **The mutation automorphism** `ρ_{b, ε}` sends the generator of the vector `a` to its product
with the factor of the degree `ω b a / d` of `a`, where `d` is the least positive value of `ω b`. -/
theorem mutation_eq_mutationFactor_mul (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ)
    {d : ℤ} (hd : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} d) (a : L) :
    mutation v hω hb ε (toFractionField v ω (e v ω a)) =
      mutationFactor (v ^ ((ε : ℤ) * d)) (toFractionField v ω (e v ω ((ε : ℤ) • b))) (ω b a / d) *
        toFractionField v ω (e v ω a) := by
  rw [mutationFactor_eq_dilogRatio]
  exact MutationTest.mutation_apply hω hb ε hd a

/-- **The conjugation by the quantum dilogarithm** of the generator of `b` sends the generator of
the vector `a` to its product with the factor of `n`, where `ω a b = n m`. -/
theorem dilogConjugation_eq_mul_mutationFactor (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : b ≠ 0) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ a, (m : ℤ) ∣ ω b a) {a : L} {n : ℤ} (ha : ω a b = n * m) :
    dilogConjugation v hω b hm0 hm (toFractionField v ω (e v ω a)) =
      toFractionField v ω (e v ω a) *
        mutationFactor (v ^ m) (toFractionField v ω (e v ω b)) n := by
  obtain ⟨r, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [MutationTest.dilogConjugation_of_pos hω hb hm0 hm ha, mutationFactor_natCast]
    simp only [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul]
  · rw [MutationTest.dilogConjugation_of_neg hω b hm0 hm (by rw [ha, neg_mul]), mutationFactor_neg]
    simp only [Units.val_pow_eq_pow_val, ← pow_mul]

end Published2.QuantumTorus.MutationFactorSanity
