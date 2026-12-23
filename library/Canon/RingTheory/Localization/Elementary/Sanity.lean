import Canon.RingTheory.Localization.Elementary
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped nonZeroDivisors

namespace MultiplicativeSubset.Sanity

/-- The multiplicative subset `{1}` of an integral domain. -/
def one (A : Type*) [CommRing A] [IsDomain A] : MultiplicativeSubset A where
  toSubmonoid := ⊥
  zero_notMem' h := zero_ne_one (Submonoid.mem_bot.1 h)

/-- The multiplicative subset `A ∖ {0}` of an integral domain. -/
def nonzero (A : Type*) [CommRing A] [IsDomain A] : MultiplicativeSubset A where
  toSubmonoid := A⁰
  zero_notMem' h := mem_nonZeroDivisors_iff_ne_zero.1 h rfl

/-- The multiplicative subset `{2ⁿ | n ∈ ℕ}` of `ℤ`: the powers of a non-zero element `2` of the
integral domain `ℤ`, a genuine multiplicative subset (it contains `1`, is closed under products,
omits `0`, and is neither `{1}` nor `ℤ ∖ {0}`).

Catalogue: nt-def-multiplicative-subset. -/
def powersTwo : MultiplicativeSubset ℤ where
  toSubmonoid := Submonoid.powers 2
  zero_notMem' h := by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff 0 2).1 h
    exact pow_ne_zero n two_ne_zero hn

/-- The zero ring has no multiplicative subset: there `1 = 0`, so `1 ∈ S` and `0 ∉ S` clash.

Catalogue: nt-def-multiplicative-subset. -/
theorem isEmpty_of_subsingleton (A : Type*) [CommRing A] [Subsingleton A] :
    IsEmpty (MultiplicativeSubset A) := by
  refine ⟨fun S => S.zero_notMem' ?_⟩
  have h := S.one_mem'
  rwa [Subsingleton.elim (1 : A) 0] at h

/-- The powers `{1, 2, 4, 8, …}` of `2` form a multiplicative subset of `ℤ` (although `-1 ∉ S`
while `(-1)(-2) = 2 ∈ S`, and `2` is not a unit).

Catalogue: nt-def-multiplicative-subset. -/
theorem exists_powers_two :
    ∃ S : MultiplicativeSubset ℤ, ∀ x : ℤ, x ∈ S ↔ ∃ n : ℕ, 2 ^ n = x :=
  ⟨{ toSubmonoid := Submonoid.powers 2
     zero_notMem' := fun h => by
       obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff 0 2).1 h
       exact pow_ne_zero n two_ne_zero hn },
   fun x => Submonoid.mem_powers_iff x 2⟩

/-- In an integral domain `A` the non-zero elements form a multiplicative subset.

Catalogue: nt-def-multiplicative-subset. -/
theorem exists_eq_ne_zero (A : Type*) [CommRing A] [IsDomain A] :
    ∃ S : MultiplicativeSubset A, ∀ x : A, x ∈ S ↔ x ≠ 0 :=
  ⟨{ toSubmonoid := A⁰
     zero_notMem' := fun h => mem_nonZeroDivisors_iff_ne_zero.1 h rfl },
   fun _ => mem_nonZeroDivisors_iff_ne_zero⟩

variable (A : Type*) [CommRing A] [IsDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- Localizing at `S = {1}` gives back `A`: `{1}⁻¹A` is the image of `A` in `K`.

Catalogue: nt-con-localization-of-a-ring. -/
theorem ringOfFractions_one : (one A).ringOfFractions K = ⊥ := by
  have key : ∀ x : K, x ∈ (one A).ringOfFractions K ↔
      ∃ (a s : A) (_ : s ∈ (⊥ : Submonoid A)), x = algebraMap A K a * (algebraMap A K s)⁻¹ :=
    fun _ => Iff.rfl
  ext x
  rw [key, Algebra.mem_bot]
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    rw [Submonoid.mem_bot.1 hs, map_one, inv_one, mul_one]
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, 1, Submonoid.one_mem _, by rw [map_one, inv_one, mul_one]⟩

/-- Localizing at `S = A ∖ {0}` gives the whole field of fractions: `(A ∖ {0})⁻¹A = K`.

Catalogue: nt-con-localization-of-a-ring. -/
theorem ringOfFractions_nonzero : (nonzero A).ringOfFractions K = ⊤ := by
  have key : ∀ x : K, x ∈ (nonzero A).ringOfFractions K ↔
      ∃ (a s : A) (_ : s ∈ A⁰), x = algebraMap A K a * (algebraMap A K s)⁻¹ :=
    fun _ => Iff.rfl
  ext x
  simp only [Algebra.mem_top, iff_true]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
  exact (key _).2 ⟨a, b, hb, div_eq_mul_inv _ _⟩

/-- For `S = {2ⁿ}` in `ℤ` with field of fractions `ℚ`: `1/2 ∈ S⁻¹ℤ` but `1/3 ∉ S⁻¹ℤ`.

Catalogue: nt-con-localization-of-a-ring. -/
theorem half_mem_third_not_mem_ringOfFractions_powersTwo :
    (1 / 2 : ℚ) ∈ powersTwo.ringOfFractions ℚ ∧ (1 / 3 : ℚ) ∉ powersTwo.ringOfFractions ℚ := by
  have key : ∀ x : ℚ, x ∈ powersTwo.ringOfFractions ℚ ↔
      ∃ (a s : ℤ) (_ : s ∈ Submonoid.powers (2 : ℤ)),
        x = algebraMap ℤ ℚ a * (algebraMap ℤ ℚ s)⁻¹ :=
    fun _ => Iff.rfl
  refine ⟨(key _).2 ⟨1, 2, Submonoid.mem_powers 2, by norm_num⟩, fun h => ?_⟩
  obtain ⟨a, s, hs, h⟩ := (key _).1 h
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff s 2).1 hs
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_ofNat] at h
  have hq : ((2 : ℤ) ^ n : ℚ) = ((3 * a : ℤ) : ℚ) := by
    push_cast
    field_simp at h
    linarith
  have hz : (2 : ℤ) ^ n = 3 * a := by exact_mod_cast hq
  have h3 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow ⟨a, hz⟩
  omega

end MultiplicativeSubset.Sanity

namespace IsDedekindDomain.Sanity

open NumberField

/-- Milne's `O_K(∅) = O_K`: for a number field `K`, an element of `K` is an `∅`-integer
(`ord_𝔭(x) ≥ 0` at every prime `𝔭` of `𝓞 K`) exactly when it is an algebraic integer.

Catalogue: nt-def-ring-of-s-integers-2. -/
theorem mem_integer_empty_iff_isIntegral (K : Type*) [Field K] [NumberField K] (x : K) :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K ↔ IsIntegral ℤ x := by
  rw [IsDedekindDomain.integer_empty, Algebra.mem_bot, Set.mem_range,
    IsIntegralClosure.isIntegral_iff (A := 𝓞 K)]

/-- The ring of `∅`-integers of `ℚ` excludes `1/2`: `O_ℚ(∅) = ℤ`, and `1/2` has
`ord_2(1/2) = -1 < 0` at the prime `2 ∉ ∅`.

Catalogue: nt-def-ring-of-s-integers-2. -/
theorem half_not_mem_integer_empty_rat :
    (1 / 2 : ℚ) ∉ (∅ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ := by
  rw [mem_integer_empty_iff_isIntegral, IsIntegrallyClosed.isIntegral_iff (R := ℤ)]
  rintro ⟨n, hn⟩
  simp only [algebraMap_int_eq, eq_intCast] at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast; rw [hn]; norm_num
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

end IsDedekindDomain.Sanity
