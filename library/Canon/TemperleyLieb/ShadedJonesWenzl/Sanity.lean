/-
Tests for the two-coloured Jones–Wenzl projectors.
-/
import Canon.TemperleyLieb.ShadedJonesWenzl
import Canon.Lemmas.TemperleyLieb.ShadedJonesWenzl

namespace TemperleyLiebB.ShadedJonesWenzlSanity

open TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ₁ δ₂ : k} {n : ℕ}

/-! ### Uniqueness and first properties -/

/-- The projector on `n` strands is unique, over any commutative ring and for any loop values. -/
theorem isJonesWenzl_unique {p q : ShadedTL k δ₁ δ₂ n} (hp : ShadedTL.IsJonesWenzl p)
    (hq : ShadedTL.IsJonesWenzl q) : p = q :=
  hp.eq hq

/-- A projector is an idempotent. -/
theorem isJonesWenzl_mul_self {p : ShadedTL k δ₁ δ₂ n} (hp : ShadedTL.IsJonesWenzl p) :
    p * p = p :=
  hp.mul_self

/-- A projector absorbs every element: its product with `x`, on either side, is the projector
times the coefficient of the identity diagram in `x`. -/
theorem isJonesWenzl_absorbs {p : ShadedTL k δ₁ δ₂ n} (hp : ShadedTL.IsJonesWenzl p)
    (x : ShadedTL k δ₁ δ₂ n) :
    p * x = (ShadedTL.basis k δ₁ δ₂ n).repr x (Diagram.id n) • p ∧
      x * p = (ShadedTL.basis k δ₁ δ₂ n).repr x (Diagram.id n) • p :=
  ⟨hp.mul_eq x, hp.eq_mul x⟩

/-- A projector is annihilated by every diagram other than the identity, on either side. -/
theorem isJonesWenzl_mul_basis {p : ShadedTL k δ₁ δ₂ n} (hp : ShadedTL.IsJonesWenzl p)
    {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    ShadedTL.basis k δ₁ δ₂ n D * p = 0 ∧ p * ShadedTL.basis k δ₁ δ₂ n D = 0 :=
  ⟨hp.basis_mul hD, hp.mul_basis hD⟩

/-! ### The projectors on one, two and three strands -/

/-- `JW₁` is the single identity strand. -/
theorem isJonesWenzl_one_strand : ShadedTL.IsJonesWenzl (1 : ShadedTL k δ₁ δ₂ 1) :=
  ShadedTL.isJonesWenzl_one le_rfl

/-- On two strands, when the first loop value has the inverse `u`, the projector is the unit
minus `u` times the generator. -/
theorem isJonesWenzl_two_strands (u : k) (hu : u * δ₁ = 1) :
    ShadedTL.IsJonesWenzl
      (1 - u • ShadedTL.gen k δ₁ δ₂ 0 (Nat.lt_succ_self 1) : ShadedTL k δ₁ δ₂ 2) :=
  ShadedTL.isJonesWenzl_two u hu

/-- The source's `JW₂ = id + (1/x) e₁`, in the flavour where the circle closed off by `e₁` is
`-x`; here `v` is the inverse of `x`. -/
theorem isJonesWenzl_two_strands_source (x y v : k) (hv : v * x = 1) :
    ShadedTL.IsJonesWenzl
      (1 + v • ShadedTL.gen k (-x) (-y) 0 (Nat.lt_succ_self 1) : ShadedTL k (-x) (-y) 2) := by
  have h := ShadedTL.isJonesWenzl_two (k := k) (δ₁ := -x) (δ₂ := -y) (-v) (by rw [neg_mul_neg, hv])
  rwa [neg_smul, sub_neg_eq_add] at h

/-- On two strands a projector exists only if the first loop value is a unit. -/
theorem isUnit_of_isJonesWenzl_two_strands {p : ShadedTL k δ₁ δ₂ 2}
    (hp : ShadedTL.IsJonesWenzl p) : IsUnit δ₁ :=
  ShadedTL.isUnit_of_isJonesWenzl_two hp

/-- On three strands, when `δ₁ δ₂ - 1` has the inverse `u`, the projector is
`1 - δ₂ u e₁ - δ₁ u e₂ + u (e₁ e₂ + e₂ e₁)`. -/
theorem isJonesWenzl_three_strands (u : k) (hu : u * (δ₁ * δ₂ - 1) = 1) :
    ShadedTL.IsJonesWenzl
      (1 - (δ₂ * u) • ShadedTL.gen k δ₁ δ₂ 0 (by decide : 0 + 1 < 3) -
        (δ₁ * u) • ShadedTL.gen k δ₁ δ₂ 1 (Nat.lt_succ_self 2) +
        u • (ShadedTL.gen k δ₁ δ₂ 0 (by decide : 0 + 1 < 3) *
            ShadedTL.gen k δ₁ δ₂ 1 (Nat.lt_succ_self 2) +
          ShadedTL.gen k δ₁ δ₂ 1 (Nat.lt_succ_self 2) *
            ShadedTL.gen k δ₁ δ₂ 0 (by decide : 0 + 1 < 3)) : ShadedTL k δ₁ δ₂ 3) :=
  ShadedTL.isJonesWenzl_three u hu

/-- The source's `JW₃ = id + y/(xy - 1) e₁ + x/(xy - 1) e₂ + 1/(xy - 1) (e₁ e₂ + e₂ e₁)`, in
the flavour where the circle closed off by `e₁` is `-x`; here `v` is the inverse of `xy - 1`. -/
theorem isJonesWenzl_three_strands_source (x y v : k) (hv : v * (x * y - 1) = 1) :
    ShadedTL.IsJonesWenzl
      (1 + (y * v) • ShadedTL.gen k (-x) (-y) 0 (by decide : 0 + 1 < 3) +
        (x * v) • ShadedTL.gen k (-x) (-y) 1 (Nat.lt_succ_self 2) +
        v • (ShadedTL.gen k (-x) (-y) 0 (by decide : 0 + 1 < 3) *
            ShadedTL.gen k (-x) (-y) 1 (Nat.lt_succ_self 2) +
          ShadedTL.gen k (-x) (-y) 1 (Nat.lt_succ_self 2) *
            ShadedTL.gen k (-x) (-y) 0 (by decide : 0 + 1 < 3)) : ShadedTL k (-x) (-y) 3) := by
  have h := ShadedTL.isJonesWenzl_three (k := k) (δ₁ := -x) (δ₂ := -y) v
    (by rw [neg_mul_neg, hv])
  rwa [neg_mul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add] at h

/-- When `xy = 2`, the case `m = 4` of the source, the projector on three strands needs no
denominators: it is `id + y e₁ + x e₂ + e₁ e₂ + e₂ e₁`. -/
theorem isJonesWenzl_three_strands_of_mul_eq_two (x y : k) (h : x * y = 2) :
    ShadedTL.IsJonesWenzl
      (1 + y • ShadedTL.gen k (-x) (-y) 0 (by decide : 0 + 1 < 3) +
        x • ShadedTL.gen k (-x) (-y) 1 (Nat.lt_succ_self 2) +
        (ShadedTL.gen k (-x) (-y) 0 (by decide : 0 + 1 < 3) *
            ShadedTL.gen k (-x) (-y) 1 (Nat.lt_succ_self 2) +
          ShadedTL.gen k (-x) (-y) 1 (Nat.lt_succ_self 2) *
            ShadedTL.gen k (-x) (-y) 0 (by decide : 0 + 1 < 3)) : ShadedTL k (-x) (-y) 3) := by
  have h1 := isJonesWenzl_three_strands_source x y 1 (by rw [h]; ring)
  rwa [mul_one, mul_one, one_smul] at h1

/-- When `x = y = 1`, a case `m = 3` of the source, the projector on two strands is
`id + e₁`. -/
theorem isJonesWenzl_two_strands_of_eq_one :
    ShadedTL.IsJonesWenzl
      (1 + ShadedTL.gen k (-1) (-1) 0 (Nat.lt_succ_self 1) : ShadedTL k (-1) (-1) 2) := by
  have h := isJonesWenzl_two_strands_source (k := k) 1 1 1 (mul_one 1)
  rwa [one_smul] at h

/-- When `x = y = -1`, the other case `m = 3` of the source, the projector on two strands is
`id - e₁`. -/
theorem isJonesWenzl_two_strands_of_eq_neg_one :
    ShadedTL.IsJonesWenzl
      (1 - ShadedTL.gen k 1 1 0 (Nat.lt_succ_self 1) : ShadedTL k 1 1 2) := by
  have h := ShadedTL.isJonesWenzl_two (k := k) (δ₁ := 1) (δ₂ := 1) 1 (mul_one 1)
  rwa [one_smul] at h

/-! ### Values over `ℚ` with `δ₁ = 2` and `δ₂ = 3`, and non-examples -/

/-- On two strands the projector is `1 - e₁ / 2`: the first loop value is inverted. -/
theorem isJonesWenzl_two_strands_rat :
    ShadedTL.IsJonesWenzl
      (1 - (1 / 2 : ℚ) • ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) : ShadedTL ℚ 2 3 2) :=
  ShadedTL.isJonesWenzl_two (1 / 2) (by norm_num)

/-- With the second loop value inverted in place of the first, the element is not the
projector: the two flavours differ. -/
theorem not_isJonesWenzl_two_strands_rat :
    ¬ ShadedTL.IsJonesWenzl
      (1 - (1 / 3 : ℚ) • ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) : ShadedTL ℚ 2 3 2) := by
  intro h
  have h2 := h.eq isJonesWenzl_two_strands_rat
  have h3 : ((1 / 2 : ℚ) - 1 / 3) • ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) = 0 := by
    rw [sub_smul, ← sub_eq_zero.mpr h2]
    abel
  rw [smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · exact (ShadedTL.basis ℚ 2 3 2).ne_zero _ h3

/-- The unit is not a projector on two strands. -/
theorem not_isJonesWenzl_one_two_strands : ¬ ShadedTL.IsJonesWenzl (1 : ShadedTL ℚ 2 3 2) :=
  ShadedTL.not_isJonesWenzl_one le_rfl

/-- Zero is not a projector. -/
theorem not_isJonesWenzl_zero_two_strands : ¬ ShadedTL.IsJonesWenzl (0 : ShadedTL ℚ 2 3 2) :=
  ShadedTL.not_isJonesWenzl_zero

/-- When the first loop value is zero, there is no projector on two strands. -/
theorem not_exists_isJonesWenzl_two_strands :
    ¬ ∃ p : ShadedTL ℚ 0 3 2, ShadedTL.IsJonesWenzl p := by
  rintro ⟨p, hp⟩
  exact not_isUnit_zero (ShadedTL.isUnit_of_isJonesWenzl_two hp)

/-- On three strands over `ℚ` the projector is
`1 - (3/5) e₁ - (2/5) e₂ + (1/5) (e₁ e₂ + e₂ e₁)`. -/
theorem isJonesWenzl_three_strands_rat :
    ShadedTL.IsJonesWenzl
      (1 - (3 / 5 : ℚ) • ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3) -
        (2 / 5 : ℚ) • ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) +
        (1 / 5 : ℚ) • (ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3) *
            ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) +
          ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) *
            ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3)) : ShadedTL ℚ 2 3 3) := by
  have h := ShadedTL.isJonesWenzl_three (k := ℚ) (δ₁ := 2) (δ₂ := 3) (1 / 5) (by norm_num)
  have e1 : (3 * (1 / 5) : ℚ) = 3 / 5 := by norm_num
  have e2 : (2 * (1 / 5) : ℚ) = 2 / 5 := by norm_num
  rwa [e1, e2] at h

/-! ### One loop value -/

/-- For one loop value the projectors are the Jones–Wenzl idempotents of the Temperley–Lieb
algebra, under the identification of the two algebras. -/
theorem isJonesWenzl_iff_isJonesWenzlIdempotent {δ : k} (p : ShadedTL k δ δ n) :
    ShadedTL.IsJonesWenzl p ↔ IsJonesWenzlIdempotent (ShadedTL.equivTL k n δ p) :=
  ShadedTL.isJonesWenzl_iff_isJonesWenzlIdempotent p

/-- For one loop value `δ` at which the Chebyshev polynomials `S_j`, `j < n`, take invertible
values, the projector on `n` strands exists: it is the element given by Wenzl's recursion. -/
theorem isJonesWenzl_jonesWenzl {δ : k}
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    ShadedTL.IsJonesWenzl ((ShadedTL.equivTL k n δ).symm (jonesWenzl k δ n)) :=
  ShadedTL.isJonesWenzl_symm_jonesWenzl hΔ

end TemperleyLiebB.ShadedJonesWenzlSanity
