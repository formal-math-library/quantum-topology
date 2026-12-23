import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Clasp
import Canon.Lemmas.TemperleyLieb.QuantumInteger
import Canon.Lemmas.TemperleyLieb.Turnback

/-!
# Tests for internal clasps, Wenzl's recursion and Jones–Wenzl idempotents

Values of Wenzl's recursion on at most three strands (over any ring, in the source's quantum
integer form, and over the rationals at loop value `2`), its properties when the denominators are
invertible and its value when they are not; examples and non-examples of internal clasps and of
Jones–Wenzl idempotents; the equivalence of the two notions with each other, with the source's
idempotent form of a clasp, and with the recursion. The element of the recursion is the identity
diagram plus diagrams that turn back on both edges, and it is a clasp on any number of strands
for generic `q` and at loop value `2` over the rationals.
-/

namespace TemperleyLiebB.JonesWenzlSanity

universe u

section Values

variable {k : Type u} [CommRing k] {δ : k}

/-! ### Wenzl's recursion: first values -/

/-- On zero strands the element is the unit. -/
theorem jonesWenzl_zero : jonesWenzl k δ 0 = 1 :=
  rfl

/-- On one strand the element is the unit. -/
theorem jonesWenzl_one : jonesWenzl k δ 1 = 1 :=
  rfl

/-- On two strands the element is `1 - δ⁻¹ e`, with `e` the generator. -/
theorem jonesWenzl_two :
    jonesWenzl k δ 2 = 1 - Ring.inverse δ • TL.gen k δ 0 (Nat.lt_succ_self 1) := by
  have h : jonesWenzl k δ 2 = TL.addStrand k δ 1 1 -
      ((Polynomial.Chebyshev.S k (0 : ℕ)).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k ((0 : ℕ) + 1)).eval δ)) •
        (TL.addStrand k δ 1 1 * TL.gen k δ 0 (Nat.lt_succ_self 1) * TL.addStrand k δ 1 1) := rfl
  rw [h, TL.addStrand_one]
  simp

/-- Adding a strand to the element on two strands gives `1 - δ⁻¹ e₀` on three strands: the new
strand is the last one, so the generator keeps its index. -/
theorem addStrand_jonesWenzl_two :
    TL.addStrand k δ 2 (jonesWenzl k δ 2) =
      1 - Ring.inverse δ • TL.gen k δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) := by
  rw [jonesWenzl_two, map_sub, TL.addStrand_one, map_smul, TL.addStrand_gen]

/-- On three strands, over a field in which `δ` and `δ ^ 2 - 1` do not vanish, the element is
`1 - (δ / (δ² - 1)) (e₀ + e₁) + (1 / (δ² - 1)) (e₀ e₁ + e₁ e₀)`. -/
theorem jonesWenzl_three {K : Type u} [Field K] (δ : K) (h0 : δ ≠ 0) (h1 : δ ^ 2 - 1 ≠ 0) :
    jonesWenzl K δ 3 = 1 -
      (δ / (δ ^ 2 - 1)) • (TL.gen K δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
        TL.gen K δ 1 (Nat.lt_succ_self 2)) +
      (1 / (δ ^ 2 - 1)) •
        (TL.gen K δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) * TL.gen K δ 1 (Nat.lt_succ_self 2) +
          TL.gen K δ 1 (Nat.lt_succ_self 2) *
            TL.gen K δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) := by
  have h : jonesWenzl K δ 3 = TL.addStrand K δ 2 (jonesWenzl K δ 2) -
      ((Polynomial.Chebyshev.S K (1 : ℕ)).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S K ((1 : ℕ) + 1)).eval δ)) •
        (TL.addStrand K δ 2 (jonesWenzl K δ 2) * TL.gen K δ 1 (Nat.lt_succ_self 2) *
          TL.addStrand K δ 2 (jonesWenzl K δ 2)) := rfl
  have hS1 : (Polynomial.Chebyshev.S K ((1 : ℕ) : ℤ)).eval δ = δ := by simp
  have hS2 : (Polynomial.Chebyshev.S K (((1 : ℕ) : ℤ) + 1)).eval δ = δ ^ 2 - 1 := by
    have e : (((1 : ℕ) : ℤ) + 1) = 2 := by norm_num
    rw [e, Polynomial.Chebyshev.S_two]
    simp
  have hJ : TL.addStrand K δ 2 (jonesWenzl K δ 2) =
      1 - δ⁻¹ • TL.gen K δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) := by
    rw [jonesWenzl_two, map_sub, TL.addStrand_one, map_smul, TL.addStrand_gen,
      Ring.inverse_eq_inv']
  have hbraid := TL.gen_mul_gen_mul_gen (k := K) (δ := δ) 0 1
    (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.lt_succ_self 2) (Or.inl rfl)
  rw [h, hS1, hS2, hJ, Ring.inverse_eq_inv']
  generalize TL.gen K δ 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) = a at hbraid ⊢
  generalize TL.gen K δ 1 (Nat.lt_succ_self 2) = b at hbraid ⊢
  have e : (1 - δ⁻¹ • a) * b * (1 - δ⁻¹ • a) =
      b - δ⁻¹ • (a * b + b * a) + (δ⁻¹ * δ⁻¹) • a := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hbraid,
      smul_sub, smul_add, smul_smul]
    abel
  rw [e]
  match_scalars <;> field_simp
  ring

/-- In the sign convention of the source, where the loop value is `-[2] = -(q + q⁻¹)`, the
element on two strands is `1 + ([1] / [2]) e`. -/
theorem jonesWenzl_two_quantum {K : Type u} [Field K] (q : K) :
    jonesWenzl K (-(q + q⁻¹)) 2 =
      1 + (q + q⁻¹)⁻¹ • TL.gen K (-(q + q⁻¹)) 0 (Nat.lt_succ_self 1) := by
  rw [jonesWenzl_two, Ring.inverse_eq_inv', inv_neg, neg_smul, sub_neg_eq_add]

/-- The recursion in the source's form: at loop value `-[2] = -(q + q⁻¹)`, with the quantum
integers `[j] = (q ^ j - q⁻¹ ^ j) / (q - q⁻¹)`, the element on `n + 2` strands is
`J + ([n + 1] / [n + 2]) • (J * e * J)`, where `J` is the element on `n + 1` strands with one
more strand and `e` is the last generator. -/
theorem jonesWenzl_add_two_quantum {K : Type u} [Field K] (q : K) (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    jonesWenzl K (-(q + q⁻¹)) (n + 2) =
      TL.addStrand K (-(q + q⁻¹)) (n + 1) (jonesWenzl K (-(q + q⁻¹)) (n + 1)) +
        (((q ^ (n + 1) - q⁻¹ ^ (n + 1)) / (q - q⁻¹)) /
            ((q ^ (n + 2) - q⁻¹ ^ (n + 2)) / (q - q⁻¹))) •
          (TL.addStrand K (-(q + q⁻¹)) (n + 1) (jonesWenzl K (-(q + q⁻¹)) (n + 1)) *
            TL.gen K (-(q + q⁻¹)) n (Nat.lt_succ_self (n + 1)) *
            TL.addStrand K (-(q + q⁻¹)) (n + 1) (jonesWenzl K (-(q + q⁻¹)) (n + 1))) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hS : ∀ j : ℕ, (Polynomial.Chebyshev.S K (j : ℤ)).eval (-(q + q⁻¹)) =
      (-1) ^ j * ((q ^ (j + 1) - q⁻¹ ^ (j + 1)) / (q - q⁻¹)) := by
    intro j
    rw [QuantumInteger.eval_S_neg, ← QuantumInteger.eval_S_mul_sub (mul_inv_cancel₀ hq0) j,
      mul_div_cancel_right₀ _ hq]
  have h : jonesWenzl K (-(q + q⁻¹)) (n + 2) =
      TL.addStrand K (-(q + q⁻¹)) (n + 1) (jonesWenzl K (-(q + q⁻¹)) (n + 1)) -
        ((Polynomial.Chebyshev.S K (n : ℤ)).eval (-(q + q⁻¹)) *
            Ring.inverse ((Polynomial.Chebyshev.S K ((n : ℤ) + 1)).eval (-(q + q⁻¹)))) •
          (TL.addStrand K (-(q + q⁻¹)) (n + 1) (jonesWenzl K (-(q + q⁻¹)) (n + 1)) *
            TL.gen K (-(q + q⁻¹)) n (Nat.lt_succ_self (n + 1)) *
            TL.addStrand K (-(q + q⁻¹)) (n + 1) (jonesWenzl K (-(q + q⁻¹)) (n + 1))) := rfl
  have e1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hs : ((-1 : K) ^ (n + 1))⁻¹ = (-1) ^ (n + 1) := by
    rw [← inv_pow]
    norm_num
  have hs2 : (-1 : K) ^ n * (-1) ^ (n + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  rw [h, e1, hS n, hS (n + 1), Ring.inverse_eq_inv', sub_eq_add_neg, ← neg_smul, mul_inv, hs]
  congr 2
  linear_combination (-((q ^ (n + 1) - q⁻¹ ^ (n + 1)) / (q - q⁻¹)) *
    ((q ^ (n + 1 + 1) - q⁻¹ ^ (n + 1 + 1)) / (q - q⁻¹))⁻¹) * hs2

/-- When the loop value is not invertible the quotient of the recursion is `0` by convention,
and the element on two strands is the unit. -/
theorem jonesWenzl_two_of_not_isUnit (h : ¬IsUnit δ) : jonesWenzl k δ 2 = 1 := by
  rw [jonesWenzl_two, Ring.inverse_non_unit _ h, zero_smul, sub_zero]

/-- The coefficient at the identity diagram is `1` for every loop value. -/
theorem eps_jonesWenzl (n : ℕ) : TL.eps k δ n (jonesWenzl k δ n) = 1 :=
  TL.wenzl_eps (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n

/-- Whatever the loop value, the element is the identity diagram plus a combination of diagrams
each of which has an arc between two bottom points and an arc between two top points: every
diagram other than the identity turns back on both edges. -/
theorem jonesWenzl_sub_one_mem_span_turnback (n : ℕ) :
    jonesWenzl k δ n - 1 ∈ Submodule.span k
      {x : TL k δ n | ∃ D : Diagram n n, (∃ a a', D.1 (Sum.inl a) = Sum.inl a') ∧
        (∃ b b', D.1 (Sum.inr b) = Sum.inr b') ∧ x = TL.basis k δ n D} := by
  have key : ∀ x : TL k δ n, x - TL.eps k δ n x • (1 : TL k δ n) ∈ Submodule.span k
      {x : TL k δ n | ∃ D : Diagram n n, (∃ a a', D.1 (Sum.inl a) = Sum.inl a') ∧
        (∃ b b', D.1 (Sum.inr b) = Sum.inr b') ∧ x = TL.basis k δ n D} := by
    intro x
    induction x using TL.induction_on with
    | zero => simp
    | basis D =>
      by_cases hD : D = Diagram.id n
      · rw [TL.eps_basis, if_pos hD, hD, TL.basis_id, one_smul, sub_self]
        exact Submodule.zero_mem _
      · rw [TL.eps_basis, if_neg hD, zero_smul, sub_zero]
        exact Submodule.subset_span ⟨D, Diagram.exists_inl_inl_of_ne_id D hD,
          Diagram.exists_inr_inr_of_ne_id D hD, rfl⟩
    | add x y hx hy =>
      have e : x + y - TL.eps k δ n (x + y) • (1 : TL k δ n) =
          (x - TL.eps k δ n x • (1 : TL k δ n)) + (y - TL.eps k δ n y • (1 : TL k δ n)) := by
        rw [map_add, add_smul]
        abel
      rw [e]
      exact Submodule.add_mem _ hx hy
    | smul r x hx =>
      have e : r • x - TL.eps k δ n (r • x) • (1 : TL k δ n) =
          r • (x - TL.eps k δ n x • (1 : TL k δ n)) := by
        rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
      rw [e]
      exact Submodule.smul_mem _ r hx
  have h := key (jonesWenzl k δ n)
  rwa [eps_jonesWenzl, one_smul] at h

end Values

section Rational

/-! ### Values over the rationals at loop value `2`, where `Δ j = j + 1` -/

/-- On two strands at loop value `2`: `1 - (1/2) e`. -/
theorem jonesWenzl_two_rat :
    jonesWenzl ℚ 2 2 = 1 - (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1) := by
  rw [jonesWenzl_two, Ring.inverse_eq_inv']
  norm_num

/-- On three strands at loop value `2`: `1 - (2/3) (e₀ + e₁) + (1/3) (e₀ e₁ + e₁ e₀)`. -/
theorem jonesWenzl_three_rat :
    jonesWenzl ℚ 2 3 = 1 -
      (2 / 3 : ℚ) • (TL.gen ℚ 2 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) +
        TL.gen ℚ 2 1 (Nat.lt_succ_self 2)) +
      (1 / 3 : ℚ) •
        (TL.gen ℚ 2 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) * TL.gen ℚ 2 1 (Nat.lt_succ_self 2) +
          TL.gen ℚ 2 1 (Nat.lt_succ_self 2) *
            TL.gen ℚ 2 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) := by
  rw [jonesWenzl_three 2 (by norm_num) (by norm_num)]
  norm_num

/-- At loop value `0` the element on two strands is the unit, which the generator does not
annihilate: without invertible denominators the recursion does not give a clasp. -/
theorem gen_mul_jonesWenzl_two_zero :
    TL.gen ℚ 0 0 (Nat.lt_succ_self 1) * jonesWenzl ℚ 0 2 ≠ 0 := by
  rw [jonesWenzl_two_of_not_isUnit (by simp), mul_one]
  exact TL.gen_ne_zero 0 _

end Rational

section Invertible

/-! ### Properties of the recursion when the denominators are invertible -/

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}
  (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))

include hΔ

/-- The element is an idempotent annihilated on both sides by every generator. -/
theorem jonesWenzl_idempotent_and_annihilated :
    jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n ∧
      ∀ i hi, jonesWenzl k δ n * TL.gen k δ i hi = 0 ∧ TL.gen k δ i hi * jonesWenzl k δ n = 0 :=
  TL.wenzl_idempotent_and_annihilated (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n
    (fun j hj => by
      have hu : IsUnit ((Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ) := hΔ (j + 1) hj
      refine ⟨hu, ?_⟩
      have e : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
      rw [e] at hu ⊢
      rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one])

/-- The element absorbs products on both sides, up to the coefficient of the identity
diagram. -/
theorem jonesWenzl_absorbs (x : TL k δ n) :
    jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n ∧
      x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n := by
  obtain ⟨-, h⟩ := jonesWenzl_idempotent_and_annihilated hΔ
  exact ⟨TL.clasp_mul (fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => (h i hi).1) hD) x,
    TL.mul_clasp (fun _ hD => TL.basis_mul_eq_zero_of_gen_mul (fun i hi => (h i hi).2) hD) x⟩

/-- The element is fixed by the reflection of diagrams. -/
theorem flip_jonesWenzl : TL.flip (jonesWenzl k δ n) = jonesWenzl k δ n := by
  obtain ⟨-, h⟩ := jonesWenzl_idempotent_and_annihilated hΔ
  exact TL.flip_clasp (eps_jonesWenzl n)
    (fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => (h i hi).1) hD)

/-- The element is an internal clasp. -/
theorem isInternalClasp_jonesWenzl : IsInternalClasp (jonesWenzl k δ n) := by
  obtain ⟨-, h⟩ := jonesWenzl_idempotent_and_annihilated hΔ
  exact ⟨eps_jonesWenzl n, fun _ hD =>
    TL.mul_basis_eq_zero_of_mul_gen (fun i hi => (h i hi).1) (TL.ne_id_of_basis_ne_one hD)⟩

/-- The element is a Jones–Wenzl idempotent. -/
theorem isJonesWenzlIdempotent_jonesWenzl : IsJonesWenzlIdempotent (jonesWenzl k δ n) :=
  (TL.clasp_iff _).1 (isInternalClasp_jonesWenzl hΔ)

/-- Every internal clasp is the element of the recursion. -/
theorem eq_jonesWenzl_of_isInternalClasp {P : TL k δ n} (hP : IsInternalClasp P) :
    P = jonesWenzl k δ n := by
  obtain ⟨h1, h2⟩ := isInternalClasp_jonesWenzl hΔ
  exact TL.clasp_unique h1 (fun _ hD => TL.mul_basis_eq_zero_of_ne_one h2 hD) hP.1
    (fun _ hD => TL.mul_basis_eq_zero_of_ne_one hP.2 hD)

end Invertible

section Generic

/-! ### Existence for most values of `q` -/

/-- Wenzl's recursion gives clasps for most values of `q`: at the source's loop value
`-[2] = -(q + q⁻¹)`, for nonzero `q` in a field, if none of `q ^ 2, q ^ 4, …, q ^ (2 * n)` is
`1`, so that `q - q⁻¹` and the quantum integers `[2], …, [n]` do not vanish, the element on `n`
strands is an internal clasp. -/
theorem isInternalClasp_jonesWenzl_quantum {K : Type u} [Field K] (q : K) (hq0 : q ≠ 0) (n : ℕ)
    (hq : ∀ j : ℕ, 1 ≤ j → j ≤ n → q ^ (2 * j) ≠ 1) :
    IsInternalClasp (jonesWenzl K (-(q + q⁻¹)) n) := by
  refine isInternalClasp_jonesWenzl fun j hj => ?_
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

end Generic

section Clasp

/-! ### Internal clasps -/

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- On at most one strand the unit is an internal clasp. -/
theorem isInternalClasp_one_of_le_one (hn : n ≤ 1) : IsInternalClasp (1 : TL k δ n) :=
  ⟨TL.eps_one, fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => absurd hi (by omega))
    (TL.ne_id_of_basis_ne_one hD)⟩

/-- On two strands, over a field with nonzero loop value, `1 - δ⁻¹ e` is an internal clasp. -/
theorem isInternalClasp_two {K : Type u} [Field K] (δ : K) (h0 : δ ≠ 0) :
    IsInternalClasp (1 - δ⁻¹ • TL.gen K δ 0 (Nat.lt_succ_self 1)) := by
  refine ⟨?_, fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => ?_)
    (TL.ne_id_of_basis_ne_one hD)⟩
  · rw [map_sub, TL.eps_one, map_smul, TL.eps_gen, smul_zero, sub_zero]
  · obtain rfl : i = 0 := by omega
    rw [sub_mul, one_mul, smul_mul_assoc, TL.gen_mul_self, smul_smul, inv_mul_cancel₀ h0, one_smul,
      sub_self]

/-- Over a nontrivial ring, zero is not an internal clasp: its coefficient at the identity
diagram is not `1`. -/
theorem not_isInternalClasp_zero [Nontrivial k] : ¬IsInternalClasp (0 : TL k δ n) := by
  rintro ⟨h, -⟩
  rw [map_zero] at h
  exact zero_ne_one h

/-- An internal clasp absorbs products on both sides. -/
theorem isInternalClasp_absorbs {P : TL k δ n} (hP : IsInternalClasp P) (x : TL k δ n) :
    P * x = TL.eps k δ n x • P ∧ x * P = TL.eps k δ n x • P := by
  have hkill : ∀ D, D ≠ Diagram.id n → P * TL.basis k δ n D = 0 :=
    fun _ hD => TL.mul_basis_eq_zero_of_ne_one hP.2 hD
  exact ⟨TL.clasp_mul hkill x, TL.mul_clasp (fun _ hD => TL.basis_mul_clasp hP.1 hkill hD) x⟩

/-- An internal clasp is annihilated from the left by the basis vectors other than the unit. -/
theorem isInternalClasp_basis_mul {P : TL k δ n} (hP : IsInternalClasp P) (D : Diagram n n)
    (hD : TL.basis k δ n D ≠ 1) : TL.basis k δ n D * P = 0 :=
  TL.basis_mul_clasp hP.1 (fun _ hD => TL.mul_basis_eq_zero_of_ne_one hP.2 hD)
    (TL.ne_id_of_basis_ne_one hD)

/-- An internal clasp is an idempotent. -/
theorem isInternalClasp_idempotent {P : TL k δ n} (hP : IsInternalClasp P) : P * P = P :=
  TL.clasp_idempotent hP.1 (fun _ hD => TL.mul_basis_eq_zero_of_ne_one hP.2 hD)

/-- Two internal clasps of the same size are equal. -/
theorem isInternalClasp_unique {P Q : TL k δ n} (hP : IsInternalClasp P)
    (hQ : IsInternalClasp Q) : Q = P :=
  TL.clasp_unique hP.1 (fun _ hD => TL.mul_basis_eq_zero_of_ne_one hP.2 hD) hQ.1
    (fun _ hD => TL.mul_basis_eq_zero_of_ne_one hQ.2 hD)

/-- The source's form of the definition: over a field, the internal clasps are the nonzero
idempotents annihilated on the right by the basis vectors other than the unit. -/
theorem isInternalClasp_iff_idempotent {K : Type u} [Field K] {δ : K} (P : TL K δ n) :
    IsInternalClasp P ↔ P ≠ 0 ∧ P * P = P ∧
      ∀ D : Diagram n n, TL.basis K δ n D ≠ 1 → P * TL.basis K δ n D = 0 := by
  constructor
  · intro hP
    refine ⟨fun h0 => ?_, isInternalClasp_idempotent hP, hP.2⟩
    have h1 := hP.1
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h2⟩
    have h3 := TL.clasp_mul (fun _ hD => TL.mul_basis_eq_zero_of_ne_one h2 hD) P
    rw [h1] at h3
    have h4 : (1 - TL.eps K δ n P) • P = 0 := by
      rw [sub_smul, one_smul, ← h3, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact (sub_eq_zero.1 h5).symm
    · exact (h0 h5).elim

/-- Internal clasps and Jones–Wenzl idempotents are the same elements. -/
theorem isInternalClasp_iff_isJonesWenzlIdempotent (P : TL k δ n) :
    IsInternalClasp P ↔ IsJonesWenzlIdempotent P :=
  TL.clasp_iff P

end Clasp

section Idempotent

/-! ### Jones–Wenzl idempotents -/

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- On at most one strand the unit is a Jones–Wenzl idempotent. -/
theorem isJonesWenzlIdempotent_one_of_le_one (hn : n ≤ 1) :
    IsJonesWenzlIdempotent (1 : TL k δ n) :=
  (TL.clasp_iff _).1 (isInternalClasp_one_of_le_one hn)

/-- Two Jones–Wenzl idempotents of the same algebra are equal. -/
theorem isJonesWenzlIdempotent_unique {f g : TL k δ n} (hf : IsJonesWenzlIdempotent f)
    (hg : IsJonesWenzlIdempotent g) : g = f :=
  isInternalClasp_unique ((TL.clasp_iff f).2 hf) ((TL.clasp_iff g).2 hg)

/-- A Jones–Wenzl idempotent has coefficient `1` at the identity diagram. -/
theorem eps_eq_one_of_isJonesWenzlIdempotent {f : TL k δ n} (hf : IsJonesWenzlIdempotent f) :
    TL.eps k δ n f = 1 :=
  ((TL.clasp_iff f).2 hf).1

/-- The standard form of the definition: over a field, the Jones–Wenzl idempotents are the
nonzero idempotents whose products with every generator, on either side, are zero. -/
theorem isJonesWenzlIdempotent_iff_ne_zero {K : Type u} [Field K] {δ : K} (f : TL K δ n) :
    IsJonesWenzlIdempotent f ↔ f ≠ 0 ∧ f * f = f ∧
      ∀ i hi, TL.gen K δ i hi * f = 0 ∧ f * TL.gen K δ i hi = 0 := by
  constructor
  · intro hf
    refine ⟨fun h0 => ?_, hf.1, hf.2.2⟩
    have h1 := eps_eq_one_of_isJonesWenzlIdempotent hf
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨h0, h1, h2⟩
    have hk : ∀ D : Diagram n n, TL.basis K δ n D ≠ 1 → f * TL.basis K δ n D = 0 :=
      fun _ hD => TL.mul_basis_eq_zero_of_mul_gen (fun i hi => (h2 i hi).2)
        (TL.ne_id_of_basis_ne_one hD)
    exact (isInternalClasp_iff_isJonesWenzlIdempotent f).1
      ((isInternalClasp_iff_idempotent f).2 ⟨h0, h1, hk⟩)

end Idempotent

section Examples

/-! ### Examples and non-examples over the rationals -/

/-- The unit on one strand is an internal clasp. -/
theorem isInternalClasp_one_rat : IsInternalClasp (1 : TL ℚ 2 1) :=
  isInternalClasp_one_of_le_one le_rfl

/-- On two strands at loop value `2`, the element `1 - (1/2) e` is an internal clasp. -/
theorem isInternalClasp_two_rat :
    IsInternalClasp (1 - (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) := by
  have h := isInternalClasp_two (2 : ℚ) (by norm_num)
  rwa [show (2 : ℚ)⁻¹ = 1 / 2 by norm_num] at h

/-- At loop value `2` the element of Wenzl's recursion is an internal clasp on any number of
strands: there `Δ j = j + 1` does not vanish. -/
theorem isInternalClasp_jonesWenzl_rat (n : ℕ) : IsInternalClasp (jonesWenzl ℚ 2 n) := by
  refine isInternalClasp_jonesWenzl fun j _ => isUnit_iff_ne_zero.2 ?_
  rw [Polynomial.Chebyshev.S_eval_two]
  have h : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  push_cast
  linarith

/-- Zero is not an internal clasp. -/
theorem not_isInternalClasp_zero_rat : ¬IsInternalClasp (0 : TL ℚ 2 2) :=
  not_isInternalClasp_zero

/-- The unit on two strands is not an internal clasp: the generator is not annihilated. -/
theorem not_isInternalClasp_one_rat : ¬IsInternalClasp (1 : TL ℚ 2 2) := by
  rintro ⟨-, h⟩
  have h1 := h (Diagram.cupCap 0 (Nat.lt_succ_self 1)) (TL.gen_ne_one 0 _)
  rw [one_mul] at h1
  exact TL.gen_ne_zero 0 _ h1

/-- At loop value `0` there is no internal clasp on two strands. -/
theorem not_exists_isInternalClasp_zero : ¬∃ P : TL ℚ 0 2, IsInternalClasp P := by
  rintro ⟨P, hP⟩
  have h1 := isInternalClasp_basis_mul hP (Diagram.cupCap 0 (Nat.lt_succ_self 1))
    (TL.gen_ne_one 0 _)
  have h2 := TL.gen_mul_eq_smul_gen P
  rw [TL.gen_eq, h1, hP.1, zero_mul, add_zero, one_smul] at h2
  exact (TL.basis ℚ 0 2).ne_zero _ h2.symm

/-- The unit on one strand is a Jones–Wenzl idempotent. -/
theorem isJonesWenzlIdempotent_one_rat : IsJonesWenzlIdempotent (1 : TL ℚ 2 1) :=
  isJonesWenzlIdempotent_one_of_le_one le_rfl

/-- On two strands at loop value `2`, the element `1 - (1/2) e` is a Jones–Wenzl idempotent. -/
theorem isJonesWenzlIdempotent_two_rat :
    IsJonesWenzlIdempotent (1 - (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) :=
  (TL.clasp_iff _).1 isInternalClasp_two_rat

/-- Zero is not a Jones–Wenzl idempotent, although it is an idempotent annihilated by the
generators: it does not differ from `1` by an element of the ideal of the generators. -/
theorem not_isJonesWenzlIdempotent_zero_rat : ¬IsJonesWenzlIdempotent (0 : TL ℚ 2 2) := by
  intro h
  have h1 := eps_eq_one_of_isJonesWenzlIdempotent h
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- The unit on two strands is not a Jones–Wenzl idempotent, although it is an idempotent that
differs from `1` by an element of the ideal: the generator does not annihilate it. -/
theorem not_isJonesWenzlIdempotent_one_rat : ¬IsJonesWenzlIdempotent (1 : TL ℚ 2 2) := by
  rintro ⟨-, -, h⟩
  have h1 := (h 0 (Nat.lt_succ_self 1)).1
  rw [mul_one] at h1
  exact TL.gen_ne_zero 0 _ h1

/-- The examples and non-examples above, gathered over the algebras `TL ℚ 2 1` and `TL ℚ 2 2`:
the unit on one strand is an internal clasp and a Jones–Wenzl idempotent; on two strands neither
zero nor the unit is one, and `1 - (1/2) e` is both. -/
theorem isInternalClasp_and_isJonesWenzlIdempotent_examples_rat :
    (∀ P : TL ℚ 2 1, P = 1 → IsInternalClasp P ∧ IsJonesWenzlIdempotent P) ∧
      ∀ P : TL ℚ 2 2,
        (P = 0 → ¬IsInternalClasp P ∧ ¬IsJonesWenzlIdempotent P) ∧
        (P = 1 → ¬IsInternalClasp P ∧ ¬IsJonesWenzlIdempotent P) ∧
        (P = 1 - (1 / 2 : ℚ) • TL.gen ℚ 2 0 (Nat.lt_succ_self 1) →
          IsInternalClasp P ∧ IsJonesWenzlIdempotent P) :=
  ⟨fun _ h => h ▸ ⟨isInternalClasp_one_rat, isJonesWenzlIdempotent_one_rat⟩, fun _ =>
    ⟨fun h => h ▸ ⟨not_isInternalClasp_zero_rat, not_isJonesWenzlIdempotent_zero_rat⟩,
      fun h => h ▸ ⟨not_isInternalClasp_one_rat, not_isJonesWenzlIdempotent_one_rat⟩,
      fun h => h ▸ ⟨isInternalClasp_two_rat, isJonesWenzlIdempotent_two_rat⟩⟩⟩

end Examples

end TemperleyLiebB.JonesWenzlSanity
