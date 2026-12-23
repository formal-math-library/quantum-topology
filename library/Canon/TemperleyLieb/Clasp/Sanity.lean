import Canon.TemperleyLieb.Clasp
import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Clasp
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.QuantumInteger
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Jones–Wenzl idempotents in the clasp form

The elements singled out by `IsJonesWenzlClasp` are the internal clasps and the Jones–Wenzl
idempotents of `Canon.TemperleyLieb.JonesWenzl`. Such an element differs from the unit by an
element of the ideal of the generators, kills every basis diagram other than the identity on
both sides, absorbs products, and is unique. Over a field the normalisation may be replaced by
`P ≠ 0`; over `ZMod 6` it may not. The unit on at most one strand, `1 - δ⁻¹ e` on two strands,
the element with five terms on three strands and the elements of Wenzl's recursion are examples;
on two strands there is such an element exactly when the loop value is invertible, whereas on
three strands at loop value `0` there is one.
-/

namespace TemperleyLiebB.ClaspSanity

universe u

section Properties

/-! ### Other forms of the definition and first properties -/

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The elements of `IsJonesWenzlClasp` are the internal clasps. -/
theorem isJonesWenzlClasp_iff_isInternalClasp (P : TL k δ n) :
    IsJonesWenzlClasp P ↔ IsInternalClasp P := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, fun D hD => TL.mul_basis_eq_zero_of_mul_gen h3 (TL.ne_id_of_basis_ne_one hD)⟩
  · intro hP
    refine ⟨hP.1, TL.clasp_idempotent hP.1 (fun _ hD => hP.mul_basis hD), fun i hi => ?_⟩
    rw [TL.gen_eq]
    exact hP.mul_basis (Diagram.cupCap_ne_id i hi)

/-- The elements of `IsJonesWenzlClasp` are the Jones–Wenzl idempotents given by the ideal of
the generators and annihilation on both sides. -/
theorem isJonesWenzlClasp_iff_isJonesWenzlIdempotent (P : TL k δ n) :
    IsJonesWenzlClasp P ↔ IsJonesWenzlIdempotent P :=
  (isJonesWenzlClasp_iff_isInternalClasp P).trans (isInternalClasp_iff_isJonesWenzlIdempotent P)

/-- The second form of the definition: `P - 1` lies in the two-sided ideal spanned by the
generators, `P` is an idempotent, and `P` times any basis diagram other than the identity is
zero. -/
theorem isJonesWenzlClasp_iff_sub_one_mem_span (P : TL k δ n) :
    IsJonesWenzlClasp P ↔
      P - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = TL.gen k δ i hi} ∧ P * P = P ∧
        ∀ D : Diagram n n, D ≠ Diagram.id n → P * TL.basis k δ n D = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨TL.clasp_sub_one_mem_span h1, h2, fun D hD => TL.mul_basis_eq_zero_of_mul_gen h3 hD⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, fun i hi => ?_⟩
    · have h := TL.eps_eq_zero_of_mem_span h1
      rwa [map_sub, TL.eps_one, sub_eq_zero] at h
    · rw [TL.gen_eq]
      exact h3 _ (Diagram.cupCap_ne_id i hi)

/-- A Jones–Wenzl idempotent times any element is a multiple of the idempotent, on either side:
the factor is the coefficient of the element at the identity diagram. -/
theorem absorbs {P : TL k δ n} (hP : IsJonesWenzlClasp P) (x : TL k δ n) :
    P * x = TL.eps k δ n x • P ∧ x * P = TL.eps k δ n x • P := by
  have hkill : ∀ D, D ≠ Diagram.id n → P * TL.basis k δ n D = 0 :=
    fun _ hD => TL.mul_basis_eq_zero_of_mul_gen hP.2.2 hD
  exact ⟨TL.clasp_mul hkill x, TL.mul_clasp (fun _ hD => TL.basis_mul_clasp hP.1 hkill hD) x⟩

/-- A Jones–Wenzl idempotent is killed on the left as well by every generator. -/
theorem gen_mul_eq_zero {P : TL k δ n} (hP : IsJonesWenzlClasp P) (i : ℕ) (hi : i + 1 < n) :
    TL.gen k δ i hi * P = 0 := by
  rw [(absorbs hP _).2, TL.eps_gen, zero_smul]

/-- A Jones–Wenzl idempotent is central. -/
theorem commute {P : TL k δ n} (hP : IsJonesWenzlClasp P) (x : TL k δ n) : P * x = x * P := by
  rw [(absorbs hP x).1, (absorbs hP x).2]

/-- There is at most one Jones–Wenzl idempotent of each size. -/
theorem unique {P Q : TL k δ n} (hP : IsJonesWenzlClasp P) (hQ : IsJonesWenzlClasp Q) :
    Q = P := by
  have h1 := (absorbs hP Q).1
  have h2 := (absorbs hQ P).2
  rw [hQ.1, one_smul] at h1
  rw [hP.1, one_smul] at h2
  rw [← h1, h2]

/-- A Jones–Wenzl idempotent is fixed by the reflection of diagrams. -/
theorem flip_eq {P : TL k δ n} (hP : IsJonesWenzlClasp P) : TL.flip P = P :=
  TL.flip_clasp hP.1 (fun _ hD => TL.mul_basis_eq_zero_of_mul_gen hP.2.2 hD)

/-- Over a nontrivial ring, zero is not a Jones–Wenzl idempotent. -/
theorem not_isJonesWenzlClasp_zero [Nontrivial k] : ¬IsJonesWenzlClasp (0 : TL k δ n) := by
  intro h
  have h1 := (isJonesWenzlClasp_iff_sub_one_mem_span _).1 h
  have h2 := TL.eps_eq_zero_of_mem_span h1.1
  rw [zero_sub, map_neg, TL.eps_one, neg_eq_zero] at h2
  exact one_ne_zero h2

/-- Over a nontrivial ring, a generator is not a Jones–Wenzl idempotent. -/
theorem not_isJonesWenzlClasp_gen [Nontrivial k] (i : ℕ) (hi : i + 1 < n) :
    ¬IsJonesWenzlClasp (TL.gen k δ i hi) := by
  intro h
  have h1 := TL.eps_eq_zero_of_mem_span ((isJonesWenzlClasp_iff_sub_one_mem_span _).1 h).1
  rw [map_sub, TL.eps_gen, TL.eps_one, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

/-- The source's form of the definition: over a field, the Jones–Wenzl idempotents are the
nonzero idempotents that every generator kills on the right. -/
theorem isJonesWenzlClasp_iff_ne_zero {K : Type u} [Field K] {δ : K} (P : TL K δ n) :
    IsJonesWenzlClasp P ↔ P ≠ 0 ∧ P * P = P ∧ ∀ i hi, P * TL.gen K δ i hi = 0 := by
  constructor
  · intro hP
    refine ⟨?_, hP.2.1, hP.2.2⟩
    rintro rfl
    exact not_isJonesWenzlClasp_zero hP
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    have h3 := TL.clasp_mul (fun _ hD => TL.mul_basis_eq_zero_of_mul_gen h2 hD) P
    rw [h1] at h3
    have h4 : (1 - TL.eps K δ n P) • P = 0 := by
      rw [sub_smul, one_smul, ← h3, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact (sub_eq_zero.1 h5).symm
    · exact (h0 h5).elim

end Properties

section Examples

/-! ### Examples on at most three strands -/

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- On at most one strand the Jones–Wenzl idempotent is the unit. -/
theorem isJonesWenzlClasp_iff_eq_one_of_le_one (hn : n ≤ 1) (P : TL k δ n) :
    IsJonesWenzlClasp P ↔ P = 1 := by
  have h1 : IsJonesWenzlClasp (1 : TL k δ n) :=
    (isJonesWenzlClasp_iff_sub_one_mem_span _).2 ⟨by simp, one_mul 1, fun D hD =>
      TL.mul_basis_eq_zero_of_mul_gen (fun i hi => absurd hi (by omega)) hD⟩
  exact ⟨fun h => unique h1 h, fun h => h ▸ h1⟩

/-- The unit on one strand is the Jones–Wenzl idempotent of size one. -/
theorem isJonesWenzlClasp_one : IsJonesWenzlClasp (1 : TL k δ 1) :=
  (isJonesWenzlClasp_iff_eq_one_of_le_one le_rfl 1).2 rfl

/-- On two strands, if `d` is an inverse of the loop value, `1 - d e` is the Jones–Wenzl
idempotent. -/
theorem isJonesWenzlClasp_two (d : k) (hd : d * δ = 1) :
    IsJonesWenzlClasp (1 - d • TL.gen k δ 0 (Nat.lt_succ_self 1)) := by
  rw [isJonesWenzlClasp_iff_isInternalClasp]
  refine ⟨?_, fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => ?_)
    (TL.ne_id_of_basis_ne_one hD)⟩
  · rw [map_sub, TL.eps_one, map_smul, TL.eps_gen, smul_zero, sub_zero]
  · obtain rfl : i = 0 := by omega
    rw [sub_mul, one_mul, smul_mul_assoc, TL.gen_mul_self, smul_smul, hd, one_smul, sub_self]

/-- On two strands there is a Jones–Wenzl idempotent exactly when the loop value is
invertible. -/
theorem exists_isJonesWenzlClasp_two_iff : (∃ P : TL k δ 2, IsJonesWenzlClasp P) ↔ IsUnit δ := by
  constructor
  · rintro ⟨P, hP⟩
    have h1 := gen_mul_eq_zero hP 0 (Nat.lt_succ_self 1)
    have h2 := TL.gen_mul_eq_smul_gen P
    have h3 := ((isJonesWenzlClasp_iff_isInternalClasp P).1 hP).1
    rw [h1, h3] at h2
    have h4 := (TL.smul_one_add_smul_gen_eq_zero (k := k) (δ := δ) (a := 0) 0
      (Nat.lt_succ_self 1) (by rw [zero_smul, zero_add]; exact h2.symm)).2
    exact IsUnit.of_mul_eq_one (-(TL.basis k δ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) P)
      (by linear_combination -h4)
  · rintro ⟨u, rfl⟩
    exact ⟨_, isJonesWenzlClasp_two (↑u⁻¹ : k) (Units.inv_mul u)⟩

/-- On three strands, if `d` is an inverse of `δ² - 1`, then
`1 - d δ (e₀ + e₁) + d (e₀ e₁ + e₁ e₀)` is the Jones–Wenzl idempotent. -/
theorem isJonesWenzlClasp_three (d : k) (hd : d * (δ ^ 2 - 1) = 1) :
    IsJonesWenzlClasp (1 -
      (d * δ) • (TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
        TL.gen k δ 1 (Nat.lt_succ_self 2)) +
      d • (TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) *
          TL.gen k δ 1 (Nat.lt_succ_self 2) +
        TL.gen k δ 1 (Nat.lt_succ_self 2) *
          TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))) := by
  have h010 := TL.gen_mul_gen_mul_gen (k := k) (δ := δ) 0 1
    (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.lt_succ_self 2) (Or.inl rfl)
  have h101 := TL.gen_mul_gen_mul_gen (k := k) (δ := δ) 1 0
    (Nat.lt_succ_self 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Or.inr rfl)
  have h00 := TL.gen_mul_self (k := k) (δ := δ) 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
  have h11 := TL.gen_mul_self (k := k) (δ := δ) 1 (Nat.lt_succ_self 2)
  have he0 := TL.eps_gen (k := k) (δ := δ) 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
  have he1 := TL.eps_gen (k := k) (δ := δ) 1 (Nat.lt_succ_self 2)
  rw [isJonesWenzlClasp_iff_isInternalClasp]
  refine ⟨?_, fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => ?_)
    (TL.ne_id_of_basis_ne_one hD)⟩
  · simp only [map_sub, map_add, map_smul, TL.eps_one, TL.eps_mul, he0, he1]
    simp
  · have hd' : d * δ ^ 2 = 1 + d := by linear_combination hd
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals
      generalize TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) = a at h010 h101 h00 ⊢
      generalize TL.gen k δ 1 (Nat.lt_succ_self 2) = b at h010 h101 h11 ⊢
    · have e : (1 - (d * δ) • (a + b) + d • (a * b + b * a)) * a =
          (1 - d * δ ^ 2 + d) • a := by
        simp only [sub_mul, add_mul, one_mul, smul_mul_assoc, h00, h010, mul_assoc, mul_smul_comm,
          smul_add, smul_smul, sub_smul, add_smul, one_smul]
        match_scalars <;> ring
      rw [e, hd']
      simp
    · have e : (1 - (d * δ) • (a + b) + d • (a * b + b * a)) * b =
          (1 - d * δ ^ 2 + d) • b := by
        simp only [sub_mul, add_mul, one_mul, smul_mul_assoc, h11, h101, mul_assoc, mul_smul_comm,
          smul_add, smul_smul, sub_smul, add_smul, one_smul]
        match_scalars <;> ring
      rw [e, hd']
      simp

/-- At loop value `0` there is no Jones–Wenzl idempotent on two strands, but on three strands
`1 - e₀ e₁ - e₁ e₀` is one. -/
theorem isJonesWenzlClasp_three_zero :
    (¬∃ P : TL ℚ 0 2, IsJonesWenzlClasp P) ∧
      IsJonesWenzlClasp (1 -
        TL.gen ℚ 0 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) * TL.gen ℚ 0 1 (Nat.lt_succ_self 2) -
        TL.gen ℚ 0 1 (Nat.lt_succ_self 2) *
          TL.gen ℚ 0 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) := by
  refine ⟨fun h => not_isUnit_zero (exists_isJonesWenzlClasp_two_iff.1 h), ?_⟩
  have h := isJonesWenzlClasp_three (k := ℚ) (δ := 0) (-1) (by norm_num)
  convert h using 1
  simp
  abel

/-- In the sign convention of the source, where the loop value is `-[2] = -(q + q⁻¹)`, the
Jones–Wenzl idempotent of size two is `1 + ([1] / [2]) e`. -/
theorem isJonesWenzlClasp_two_quantum {K : Type u} [Field K] (q : K) (hq : q + q⁻¹ ≠ 0) :
    IsJonesWenzlClasp (1 + (q + q⁻¹)⁻¹ • TL.gen K (-(q + q⁻¹)) 0 (Nat.lt_succ_self 1)) := by
  have h := isJonesWenzlClasp_two (k := K) (δ := -(q + q⁻¹)) (-(q + q⁻¹)⁻¹)
    (by rw [neg_mul_neg, inv_mul_cancel₀ hq])
  rwa [neg_smul, sub_neg_eq_add] at h

/-- In the sign convention of the source, the Jones–Wenzl idempotent of size three is
`1 + ([2] / [3]) (e₀ + e₁) + (1 / [3]) (e₀ e₁ + e₁ e₀)`, with `[2] = q + q⁻¹` and
`[3] = q² + 1 + q⁻²`. -/
theorem isJonesWenzlClasp_three_quantum {K : Type u} [Field K] (q : K) (hq0 : q ≠ 0)
    (hq : q ^ 2 + 1 + q⁻¹ ^ 2 ≠ 0) :
    IsJonesWenzlClasp (1 +
      ((q + q⁻¹) / (q ^ 2 + 1 + q⁻¹ ^ 2)) •
        (TL.gen K (-(q + q⁻¹)) 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
          TL.gen K (-(q + q⁻¹)) 1 (Nat.lt_succ_self 2)) +
      (q ^ 2 + 1 + q⁻¹ ^ 2)⁻¹ •
        (TL.gen K (-(q + q⁻¹)) 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) *
            TL.gen K (-(q + q⁻¹)) 1 (Nat.lt_succ_self 2) +
          TL.gen K (-(q + q⁻¹)) 1 (Nat.lt_succ_self 2) *
            TL.gen K (-(q + q⁻¹)) 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))) := by
  have h3 : (-(q + q⁻¹)) ^ 2 - 1 = q ^ 2 + 1 + q⁻¹ ^ 2 := by
    have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
    linear_combination 2 * h1
  have h := isJonesWenzlClasp_three (k := K) (δ := -(q + q⁻¹)) (q ^ 2 + 1 + q⁻¹ ^ 2)⁻¹
    (by rw [h3, inv_mul_cancel₀ hq])
  convert h using 3
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The unit on one strand over the rationals is the Jones–Wenzl idempotent of size one. -/
theorem isJonesWenzlClasp_one_rat : IsJonesWenzlClasp (1 : TL ℚ 2 1) :=
  isJonesWenzlClasp_one

/-- On two strands at loop value `2`, the Jones–Wenzl idempotent is `1 - (1/2) e`. -/
theorem isJonesWenzlClasp_two_rat :
    IsJonesWenzlClasp (1 - (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) :=
  isJonesWenzlClasp_two (1 / 2) (by norm_num)

/-- On three strands at loop value `2`, the Jones–Wenzl idempotent is
`1 - (2/3) (e₀ + e₁) + (1/3) (e₀ e₁ + e₁ e₀)`. -/
theorem isJonesWenzlClasp_three_rat :
    IsJonesWenzlClasp (1 -
      (2 / 3 : ℚ) • (TL.gen ℚ 2 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
        TL.gen ℚ 2 1 (Nat.lt_succ_self 2)) +
      (1 / 3 : ℚ) • (TL.gen ℚ 2 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) *
          TL.gen ℚ 2 1 (Nat.lt_succ_self 2) +
        TL.gen ℚ 2 1 (Nat.lt_succ_self 2) *
          TL.gen ℚ 2 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))) := by
  have h := isJonesWenzlClasp_three (k := ℚ) (δ := 2) (1 / 3) (by norm_num)
  rwa [show (1 / 3 : ℚ) * 2 = 2 / 3 by norm_num] at h

end Examples

section Recursion

/-! ### Wenzl's recursion -/

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The element of Wenzl's recursion on `n` strands is the Jones–Wenzl idempotent when the
Chebyshev values `Δ 0, …, Δ (n - 1)` at the loop value are invertible. -/
theorem isJonesWenzlClasp_jonesWenzl
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    IsJonesWenzlClasp (jonesWenzl k δ n) :=
  (isJonesWenzlClasp_iff_isJonesWenzlIdempotent _).2 (isJonesWenzlIdempotent_jonesWenzl hΔ)

/-- At loop value `2` over the rationals there is a Jones–Wenzl idempotent of every size: there
`Δ j = j + 1` does not vanish. -/
theorem exists_isJonesWenzlClasp_rat (n : ℕ) : ∃ P : TL ℚ 2 n, IsJonesWenzlClasp P := by
  refine ⟨_, isJonesWenzlClasp_jonesWenzl fun j _ => isUnit_iff_ne_zero.2 ?_⟩
  rw [Polynomial.Chebyshev.S_eval_two]
  have h : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  push_cast
  linarith

/-- Jones–Wenzl idempotents exist for most values of `q`: at the source's loop value
`-[2] = -(q + q⁻¹)`, for nonzero `q` in a field, if none of `q ^ 2, q ^ 4, …, q ^ (2 * n)` is
`1`, there is one of size `n`. -/
theorem exists_isJonesWenzlClasp_quantum {K : Type u} [Field K] (q : K) (hq0 : q ≠ 0) (n : ℕ)
    (hq : ∀ j : ℕ, 1 ≤ j → j ≤ n → q ^ (2 * j) ≠ 1) :
    ∃ P : TL K (-(q + q⁻¹)) n, IsJonesWenzlClasp P := by
  refine ⟨_, isJonesWenzlClasp_jonesWenzl fun j hj => ?_⟩
  have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  refine isUnit_iff_ne_zero.2 fun h0 => hq (j + 1) (Nat.le_add_left 1 j) hj ?_
  rw [QuantumInteger.eval_S_neg, mul_eq_zero] at h0
  have h2 : (Polynomial.Chebyshev.S K (j : ℤ)).eval (q + q⁻¹) = 0 :=
    h0.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have h3 := QuantumInteger.eval_S_mul_sub h1 j
  rw [h2, zero_mul] at h3
  have h4 : q ^ (j + 1) * q⁻¹ ^ (j + 1) = 1 := by rw [← mul_pow, h1, one_pow]
  have h5 : q ^ (j + 1) = q⁻¹ ^ (j + 1) := sub_eq_zero.1 h3.symm
  rw [pow_mul, pow_right_comm, pow_two]
  nth_rewrite 2 [h5]
  exact h4

end Recursion

section NonExamples

/-! ### Non-examples -/

/-- Zero on two strands is not a Jones–Wenzl idempotent, although it is an idempotent that the
generator kills. -/
theorem not_isJonesWenzlClasp_zero_rat : ¬IsJonesWenzlClasp (0 : TL ℚ 2 2) :=
  not_isJonesWenzlClasp_zero

/-- The unit on two strands is not a Jones–Wenzl idempotent: the generator does not kill it. -/
theorem not_isJonesWenzlClasp_one_two : ¬IsJonesWenzlClasp (1 : TL ℚ 2 2) := by
  intro h
  have h1 := gen_mul_eq_zero h 0 (Nat.lt_succ_self 1)
  rw [mul_one] at h1
  exact TL.gen_ne_zero 0 _ h1

/-- On two strands at loop value `2`, the multiple `(1/2) e` of the generator is an idempotent
and is not a Jones–Wenzl idempotent. -/
theorem not_isJonesWenzlClasp_half_gen :
    ((1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) *
        ((1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) =
        (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1) ∧
      ¬IsJonesWenzlClasp ((1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [smul_mul_smul_comm, TL.gen_mul_self, smul_smul]
    norm_num
  · have h1 := unique h (isJonesWenzlClasp_two (k := ℚ) (δ := 2) (1 / 2) (by norm_num))
    have h2 : (1 : ℚ) • (1 : TL ℚ 2 2) + (-1 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1) = 0 := by
      rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero]
      have h3 : (1 : TL ℚ 2 2) = (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1) +
          (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1) := by
        nth_rewrite 1 [← h1]
        abel
      rw [h3, ← add_smul]
      norm_num
    have h4 := (TL.smul_one_add_smul_gen_eq_zero 0 _ h2).1
    norm_num at h4

/-- The normalisation cannot be weakened to `P ≠ 0` over a ring that is not a field: over
`ZMod 6`, three times a Jones–Wenzl idempotent is again a nonzero idempotent killed by the
generators on the right, and it is not a Jones–Wenzl idempotent. -/
theorem three_smul_zmod_six {δ : ZMod 6} {n : ℕ} {P : TL (ZMod 6) δ n}
    (hP : IsJonesWenzlClasp P) :
    (3 : ZMod 6) • P ≠ 0 ∧ ((3 : ZMod 6) • P) * ((3 : ZMod 6) • P) = (3 : ZMod 6) • P ∧
      (∀ i hi, ((3 : ZMod 6) • P) * TL.gen (ZMod 6) δ i hi = 0) ∧
      ¬IsJonesWenzlClasp ((3 : ZMod 6) • P) := by
  have h1 := (absorbs hP (1 : TL (ZMod 6) δ n)).1
  have h2 : ((3 : ZMod 6) • P) * ((3 : ZMod 6) • P) = (3 : ZMod 6) • P := by
    have h3 := (absorbs hP P).1
    rw [smul_mul_smul_comm, h3, smul_smul]
    have h4 : TL.eps (ZMod 6) δ n P = 1 := by
      have h5 := TL.eps_eq_zero_of_mem_span ((isJonesWenzlClasp_iff_sub_one_mem_span P).1 hP).1
      rwa [map_sub, TL.eps_one, sub_eq_zero] at h5
    rw [h4]
    congr 1
  have h6 : TL.eps (ZMod 6) δ n ((3 : ZMod 6) • P) = 3 := by
    have h5 := TL.eps_eq_zero_of_mem_span ((isJonesWenzlClasp_iff_sub_one_mem_span P).1 hP).1
    rw [map_sub, TL.eps_one, sub_eq_zero] at h5
    rw [map_smul, h5, smul_eq_mul, mul_one]
  refine ⟨fun h0 => ?_, h2, fun i hi => ?_, fun h => ?_⟩
  · rw [h0, map_zero] at h6
    exact absurd h6 (by decide)
  · have h7 := (absorbs hP (TL.gen (ZMod 6) δ i hi)).1
    rw [smul_mul_assoc, h7, TL.eps_gen, zero_smul, smul_zero]
  · have h5 := TL.eps_eq_zero_of_mem_span ((isJonesWenzlClasp_iff_sub_one_mem_span _).1 h).1
    rw [map_sub, TL.eps_one, sub_eq_zero, h6] at h5
    exact absurd h5 (by decide)

/-- Over `ZMod 6` at loop value `1`, the element `3 - 3 e` on two strands is a nonzero idempotent
that the generator kills, but the Jones–Wenzl idempotent is `1 - e`. -/
theorem not_isJonesWenzlClasp_three_smul :
    IsJonesWenzlClasp (1 - TL.gen (ZMod 6) 1 0 (Nat.lt_succ_self 1)) ∧
      ¬IsJonesWenzlClasp ((3 : ZMod 6) • (1 - TL.gen (ZMod 6) 1 0 (Nat.lt_succ_self 1))) := by
  have h := isJonesWenzlClasp_two (k := ZMod 6) (δ := 1) 1 (one_mul 1)
  rw [one_smul] at h
  exact ⟨h, (three_smul_zmod_six h).2.2.2⟩

end NonExamples

end TemperleyLiebB.ClaspSanity
