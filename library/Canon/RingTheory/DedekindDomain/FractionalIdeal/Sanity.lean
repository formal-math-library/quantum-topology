import Canon.RingTheory.DedekindDomain.FractionalIdeal
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

noncomputable section

open scoped nonZeroDivisors

/-- The unit `1/2` of `ℚ`. -/
def halfUnitRat : ℚˣ :=
  Units.mk0 (1 / 2) (by norm_num)

/-- The unit `2` of `ℚ`. -/
def twoUnitRat : ℚˣ :=
  Units.mk0 2 (by norm_num)

/-- Degenerate case: the zero submodule is not a fractional ideal of `ℤ` (fractional ideals are
nonzero).
Catalogue: nt-def-fractional-ideal. -/
theorem NonzeroFractionalIdeal.not_exists_coe_eq_zero :
    ¬ ∃ I : NonzeroFractionalIdeal ℤ⁰ ℚ, (I : FractionalIdeal ℤ⁰ ℚ) = 0 :=
  fun ⟨I, h⟩ => I.2 h

/-- `R` itself is a fractional ideal of `R`, for every ring `R` with field of fractions `K`.
Catalogue: nt-def-fractional-ideal. -/
theorem NonzeroFractionalIdeal.exists_coe_eq_one (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] : ∃ I : NonzeroFractionalIdeal R⁰ K, (I : FractionalIdeal R⁰ K) = 1 :=
  ⟨⟨1, one_ne_zero⟩, rfl⟩

/-- `(1/2)ℤ` is a fractional ideal of `ℤ` containing `1/2`, and it is not contained in `ℤ`
(a fractional ideal need not be an integral ideal).
Catalogue: nt-def-fractional-ideal. -/
theorem NonzeroFractionalIdeal.exists_half_mem_not_le_one :
    ∃ I : NonzeroFractionalIdeal ℤ⁰ ℚ,
      (1 / 2 : ℚ) ∈ (I : FractionalIdeal ℤ⁰ ℚ) ∧ ¬ (I : FractionalIdeal ℤ⁰ ℚ) ≤ 1 := by
  refine ⟨⟨FractionalIdeal.spanSingleton ℤ⁰ (1 / 2 : ℚ), by
    simp only [one_div, ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff, inv_eq_zero,
      OfNat.ofNat_ne_zero, not_false_eq_true]⟩, ?_, ?_⟩
  · exact FractionalIdeal.mem_spanSingleton_self ℤ⁰ _
  · intro h
    obtain ⟨n, hn⟩ := (FractionalIdeal.mem_one_iff ℤ⁰).mp
      (h (FractionalIdeal.mem_spanSingleton_self ℤ⁰ (1 / 2 : ℚ)))
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one] at hn
      rw [hn]; norm_num
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- Degenerate case (dimension zero): a field has exactly one fractional ideal, itself; here `ℚ`
over `ℚ`. Every nonzero `ℚ`-submodule of `ℚ` is `ℚ = 1`. False if `0` were admitted (then `0` and
`1` would be two fractional ideals).
Catalogue: nt-def-fractional-ideal. -/
theorem NonzeroFractionalIdeal.subsingleton_rat : Subsingleton (NonzeroFractionalIdeal ℚ⁰ ℚ) := by
  have key : ∀ I : NonzeroFractionalIdeal ℚ⁰ ℚ, (I : FractionalIdeal ℚ⁰ ℚ) = 1 := by
    intro I
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => I.2 (FractionalIdeal.coeToSubmodule_injective
        (by simpa only [ne_eq, FractionalIdeal.coe_zero] using h)))
    refine le_antisymm ?_ ?_
    · intro y _
      exact (FractionalIdeal.mem_one_iff ℚ⁰).mpr ⟨y, rfl⟩
    · intro y _
      have : y = (y / x) • x := by rw [smul_eq_mul, div_mul_cancel₀ y hx0]
      rw [this]
      exact Submodule.smul_mem _ _ hx
  exact ⟨fun I J => Subtype.ext ((key I).trans (key J).symm)⟩

/-- `(1) = R` is a principal fractional ideal.
Catalogue: nt-def-principal-fractional-ideal. -/
theorem NonzeroFractionalIdeal.isPrincipal_one (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] :
    NonzeroFractionalIdeal.IsPrincipal (⟨1, one_ne_zero⟩ : NonzeroFractionalIdeal R⁰ K) :=
  ⟨1, Subtype.ext (by
    simp only [ne_eq, NonzeroFractionalIdeal.spanSingleton, Units.val_one,
      FractionalIdeal.spanSingleton_one])⟩

/-- Agreement with Mathlib: a fractional ideal is principal iff its underlying `R`-submodule of `K`
is principal (`Submodule.IsPrincipal`).
Catalogue: nt-def-principal-fractional-ideal. -/
theorem NonzeroFractionalIdeal.isPrincipal_iff_submodule {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (I : NonzeroFractionalIdeal R⁰ K) :
    I.IsPrincipal ↔ ((I : FractionalIdeal R⁰ K) : Submodule R K).IsPrincipal := by
  rw [FractionalIdeal.isPrincipal_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact I.2 (by rw [hx, FractionalIdeal.spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, Subtype.ext (by
      simpa only [ne_eq, NonzeroFractionalIdeal.spanSingleton, Units.val_mk0] using hx)⟩

/-- Characterisation in the easiest instance: every fractional ideal of the principal ideal domain
`ℤ` is principal.
Catalogue: nt-def-principal-fractional-ideal. -/
theorem NonzeroFractionalIdeal.isPrincipal_int (I : NonzeroFractionalIdeal ℤ⁰ ℚ) :
    I.IsPrincipal :=
  (NonzeroFractionalIdeal.isPrincipal_iff_submodule I).mpr inferInstance

/-- The principal fractional ideal `(2)` of `ℤ` is the integral ideal `2ℤ`; the principal
fractional ideal `(1/2)` is not contained in `ℤ`.
Catalogue: nt-def-principal-fractional-ideal. -/
theorem NonzeroFractionalIdeal.spanSingleton_two_int :
    ((NonzeroFractionalIdeal.spanSingleton ℤ twoUnitRat : NonzeroFractionalIdeal ℤ⁰ ℚ) :
        FractionalIdeal ℤ⁰ ℚ) = ((Ideal.span {(2 : ℤ)} : Ideal ℤ) : FractionalIdeal ℤ⁰ ℚ) ∧
      ¬ ((NonzeroFractionalIdeal.spanSingleton ℤ halfUnitRat : NonzeroFractionalIdeal ℤ⁰ ℚ) :
        FractionalIdeal ℤ⁰ ℚ) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [FractionalIdeal.coeIdeal_span_singleton]
    simp only [ne_eq, NonzeroFractionalIdeal.spanSingleton, twoUnitRat, Units.val_mk0,
      algebraMap_int_eq, eq_intCast, Int.cast_ofNat]
  · intro h
    have hmem : (1 / 2 : ℚ) ∈ ((NonzeroFractionalIdeal.spanSingleton ℤ halfUnitRat :
        NonzeroFractionalIdeal ℤ⁰ ℚ) : FractionalIdeal ℤ⁰ ℚ) := by
      simp only [ne_eq, NonzeroFractionalIdeal.spanSingleton, halfUnitRat, one_div,
        Units.val_mk0, FractionalIdeal.mem_spanSingleton, zsmul_eq_mul, inv_eq_zero,
        OfNat.ofNat_ne_zero, not_false_eq_true, mul_eq_right₀, Rat.intCast_eq_one_iff, exists_eq]
    obtain ⟨n, hn⟩ := (FractionalIdeal.mem_one_iff ℤ⁰).mp (h hmem)
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one] at hn
      rw [hn]; norm_num
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega

end
