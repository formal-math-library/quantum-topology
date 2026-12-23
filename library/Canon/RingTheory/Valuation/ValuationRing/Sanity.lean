/-
Tests for valuation rings.
-/
import Canon.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tests for `IsValuationRing`

* The condition may be read in any field of fractions of `R`; it is Mathlib's `ValuationRing`,
  it says that divisibility is total on `R`, and that the ideals of `R` form a chain.  A valuation
  ring is local.
* Examples: every field, and the ring `ℤ_[p]` of `p`-adic integers, which is not a field.  The ring
  `ℤ` is not a valuation ring.
* Construction (a): for a valuation `v` on a field `K`, the subring `{x : v x ≤ 1}` of `K` is a
  valuation ring with field of fractions `K`.  A subring `A` of a field `K` is one with field of
  fractions `K` exactly when every nonzero `x` of `K` has `x ∈ A` or `x⁻¹ ∈ A`.
* Construction (b): a valuation ring `R` with field of fractions `K` carries a surjective valuation
  on `K` whose values are the classes of `K` modulo the units of `R`, ordered by divisibility in
  `R`.
* The two constructions are mutually inverse up to equivalence of valuations.
-/

namespace IsValuationRing

open scoped Padic

universe u v

/-! ### Other forms of the condition -/

/-- In any field of fractions `K` of `R`, the condition that every nonzero `x` of `K` lies in `R`
or has its inverse in `R` is Mathlib's `ValuationRing R`. -/
theorem forall_mem_range_or_inv_mem_range_iff (R : Type*) [CommRing R] [IsDomain R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ x : K, x ≠ 0 → x ∈ (algebraMap R K).range ∨ x⁻¹ ∈ (algebraMap R K).range) ↔
      ValuationRing R := by
  rw [ValuationRing.iff_isInteger_or_isInteger R K]
  constructor
  · intro h x
    by_cases hx : x = 0
    · subst hx
      exact Or.inl ⟨0, map_zero _⟩
    · exact (h x hx).imp (fun ⟨r, hr⟩ => ⟨r, hr⟩) (fun ⟨r, hr⟩ => ⟨r, hr⟩)
  · intro h x _
    exact (h x).imp (fun ⟨r, hr⟩ => ⟨r, hr⟩) (fun ⟨r, hr⟩ => ⟨r, hr⟩)

/-- The notion agrees with Mathlib's `ValuationRing`. -/
theorem iff_valuationRing (R : Type*) [CommRing R] [IsDomain R] :
    IsValuationRing R ↔ ValuationRing R :=
  forall_mem_range_or_inv_mem_range_iff R (FractionRing R)

/-- The field of fractions may be any one: `R` is a valuation ring exactly when every nonzero
element `x` of a field of fractions `K` of `R` satisfies `x ∈ R` or `x⁻¹ ∈ R`. -/
theorem iff_of_isFractionRing (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsValuationRing R ↔
      ∀ x : K, x ≠ 0 → x ∈ (algebraMap R K).range ∨ x⁻¹ ∈ (algebraMap R K).range := by
  rw [iff_valuationRing, forall_mem_range_or_inv_mem_range_iff]

/-- A domain is a valuation ring exactly when, of any two of its elements, one divides the
other. -/
theorem iff_dvd_total (R : Type*) [CommRing R] [IsDomain R] :
    IsValuationRing R ↔ ∀ a b : R, a ∣ b ∨ b ∣ a := by
  rw [iff_valuationRing, ValuationRing.iff_dvd_total]
  exact ⟨fun h a b => h.total a b, fun h => ⟨h⟩⟩

/-- A domain is a valuation ring exactly when its ideals form a chain. -/
theorem iff_ideal_total (R : Type*) [CommRing R] [IsDomain R] :
    IsValuationRing R ↔ ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := by
  rw [iff_valuationRing, ValuationRing.iff_ideal_total]
  exact ⟨fun h I J => h.total I J, fun h => ⟨h⟩⟩

/-- A valuation ring is a local ring. -/
theorem isLocalRing {R : Type*} [CommRing R] [IsDomain R] (h : IsValuationRing R) :
    IsLocalRing R :=
  haveI : ValuationRing R := (iff_valuationRing R).mp h
  inferInstance

/-! ### Examples -/

/-- Every field is a valuation ring. -/
theorem of_field (K : Type*) [Field K] : IsValuationRing K :=
  (iff_valuationRing K).mpr inferInstance

/-- The field of rational numbers is a valuation ring. -/
theorem rat : IsValuationRing ℚ :=
  of_field ℚ

/-- The ring of `p`-adic integers is a valuation ring. -/
theorem padicInt (p : ℕ) [Fact p.Prime] : IsValuationRing ℤ_[p] :=
  (iff_valuationRing _).mpr inferInstance

/-- The ring of `p`-adic integers is not a field: a valuation ring need not contain the inverses
of all its nonzero elements. -/
theorem not_isField_padicInt (p : ℕ) [Fact p.Prime] : ¬ IsField ℤ_[p] :=
  IsDiscreteValuationRing.not_isField ℤ_[p]

/-- The ring of integers is not a valuation ring: neither `2 / 3` nor `3 / 2` is an integer. -/
theorem not_int : ¬ IsValuationRing ℤ := by
  rw [iff_dvd_total]
  intro h
  rcases h 2 3 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! ### Construction (a): the valuation subring of a valuation -/

/-- For a valuation `v` on a field `K`, the subring `{x : v x ≤ 1}` of `K` is a valuation ring. -/
theorem integer {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : IsValuationRing v.integer :=
  (iff_valuationRing _).mpr inferInstance

/-- A subring `A` of a field `K` is a valuation ring with field of fractions `K` exactly when
every nonzero `x` of `K` has `x ∈ A` or `x⁻¹ ∈ A`. -/
theorem subring_iff {K : Type*} [Field K] (A : Subring K) :
    IsValuationRing A ∧ IsFractionRing A K ↔ ∀ x : K, x ≠ 0 → x ∈ A ∨ x⁻¹ ∈ A := by
  have hr : ∀ x : K, x ∈ (algebraMap A K).range ↔ x ∈ A := fun x =>
    ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  constructor
  · rintro ⟨h, hK⟩ x hx
    have h' := (iff_of_isFractionRing A K).mp h x hx
    rwa [hr, hr] at h'
  · intro h
    have hK : IsFractionRing A K := by
      apply isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective
      · intro x
        by_cases hx : x = 0
        · exact ⟨0, Or.inl (by rw [hx, map_zero])⟩
        · rcases h x hx with h1 | h1
          · exact ⟨⟨x, h1⟩, Or.inl rfl⟩
          · exact ⟨⟨x⁻¹, h1⟩, Or.inr rfl⟩
      · exact Subtype.val_injective
    refine ⟨(iff_of_isFractionRing A K).mpr fun x hx => ?_, hK⟩
    rw [hr, hr]
    exact h x hx

/-- For a valuation `v` on a field `K`, every nonzero `x` of `K` has `v x ≤ 1` or `v x⁻¹ ≤ 1`,
and the field of fractions of the subring `{x : v x ≤ 1}` is `K`. -/
theorem integer_isFractionRing {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    IsValuationRing v.integer ∧ IsFractionRing v.integer K ∧
      ∀ x : K, x ∈ v.integer ↔ v x ≤ 1 :=
  ⟨integer v, inferInstance, fun x => v.mem_integer_iff x⟩

/-! ### Construction (b): the valuation of a valuation ring -/

/-- A valuation ring `R` with field of fractions `K` carries a surjective valuation `v` on `K`
such that `v x ≤ v y` exactly when `x = y z` for some `z` in `R`, and `v x = v y` exactly when
`x = y u` for a unit `u` of `R`: the values are the classes of `K` modulo the units of `R`,
ordered by divisibility in `R`. -/
theorem exists_valuation {R : Type u} [CommRing R] [IsDomain R] (h : IsValuationRing R)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ (Γ : Type v) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ),
      Function.Surjective v ∧ (∀ x y : K, v x ≤ v y ↔ ∃ z : R, x = y * algebraMap R K z) ∧
        ∀ x y : K, v x = v y ↔ ∃ u : Rˣ, x = y * algebraMap R K u := by
  have : ValuationRing R := (iff_valuationRing R).mp h
  refine ⟨ValuationRing.ValueGroup R K, inferInstance, ValuationRing.valuation R K, ?_, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn' with
    | h x => exact ⟨x, rfl⟩
  · intro x y
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [← hz, Algebra.smul_def, mul_comm]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [hz, Algebra.smul_def, mul_comm]⟩
  · intro x y
    constructor
    · intro hxy
      obtain ⟨u, hu⟩ := Quotient.exact' hxy
      have hu' : u • y = x := hu
      exact ⟨u, by rw [← hu', Units.smul_def, Algebra.smul_def, mul_comm]⟩
    · rintro ⟨u, hu⟩
      have hu' : u • y = x := by rw [hu, Units.smul_def, Algebra.smul_def, mul_comm]
      exact Quotient.sound' ⟨u, hu'⟩

/-- The valuation of construction (b) has valuation subring `R`: in the situation of
`exists_valuation`, the elements of `K` of value at most `1` are those of `R`. -/
theorem valuation_le_one_iff {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hv : ∀ x y : K, v x ≤ v y ↔ ∃ z : R, x = y * algebraMap R K z) (x : K) :
    v x ≤ 1 ↔ x ∈ (algebraMap R K).range := by
  rw [← v.map_one, hv]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, by rw [hz, one_mul]⟩, fun ⟨z, hz⟩ => ⟨z, by rw [hz, one_mul]⟩⟩

/-! ### The bijection between valuation subrings and valuations up to equivalence -/

/-- Every subring `A` of a field `K` such that each nonzero `x` of `K` has `x ∈ A` or `x⁻¹ ∈ A`
is the valuation subring `{x : v x ≤ 1}` of a valuation `v` on `K`. -/
theorem exists_valuation_integer_eq {K : Type v} [Field K] (A : Subring K)
    (hA : ∀ x : K, x ≠ 0 → x ∈ A ∨ x⁻¹ ∈ A) :
    ∃ (Γ : Type v) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ), v.integer = A := by
  obtain ⟨h, hK⟩ := (subring_iff A).mpr hA
  have : ValuationRing A := (iff_valuationRing A).mp h
  refine ⟨ValuationRing.ValueGroup A K, inferInstance, ValuationRing.valuation A K, ?_⟩
  rw [ValuationRing.range_algebraMap_eq]
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Two valuations on a field have the same valuation subring exactly when they are
equivalent. -/
theorem integer_eq_iff_isEquiv {K : Type*} [Field K] {Γ₀ Γ'₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ'₀]
    (v : Valuation K Γ₀) (v' : Valuation K Γ'₀) : v.integer = v'.integer ↔ v.IsEquiv v' := by
  rw [Valuation.isEquiv_iff_val_le_one, SetLike.ext_iff]
  simp only [Valuation.mem_integer_iff]

end IsValuationRing
