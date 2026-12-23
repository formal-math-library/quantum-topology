import Canon.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace IntegrallyClosedSanity

open Polynomial

/-- `ℤ[√-5]`, the ring of the irreducible-but-not-prime example. -/
abbrev ZSqrtNegFive : Type := ℤ√(-5)

/-- `5` is not a perfect square, so `ℤ[√5]` is an integral domain. -/
instance : Zsqrtd.Nonsquare 5 :=
  ⟨fun n h => by
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;> omega
    · nlinarith⟩

/-- `ℤ[√5]`, a ring that is not integrally closed. -/
abbrev ZSqrtFive : Type := ℤ√((5 : ℕ) : ℤ)

/-- No element of `ℤ[√-5]` has norm `2`: `a² + 5b² = 2` has no integer solution. -/
lemma norm_ne_two (z : ZSqrtNegFive) : z.norm ≠ 2 := by
  rw [Zsqrtd.norm_def]
  intro h
  have hb : z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have hre : z.re * z.re = 2 := by nlinarith
  have h1 : -2 ≤ z.re := by nlinarith
  have h2 : z.re ≤ 2 := by nlinarith
  interval_cases z.re <;> omega

/-- Test of `nt-def-irreducible-element` (Milne's own example): `2` is irreducible in
`ℤ[√-5]` but not prime there, since `2 ∣ (1 + √-5)(1 - √-5) = 6` and `2` divides neither factor.
Original citation: Milne, Algebraic Number Theory (course notes), p.8.
See more: Stacks Project, Tag 034P; Sharifi, Abstract Algebra, Lemma 5.1.22.
See more: shoup-computational-intro, §16.9, unnumbered, prose.
Catalogue: nt-def-irreducible-element. -/
theorem irreducible_two_not_prime_zsqrtd_neg_five :
    Irreducible (2 : ZSqrtNegFive) ∧ ¬ Prime (2 : ZSqrtNegFive) := by
  have hn2 : (2 : ZSqrtNegFive).norm = 4 := by
    rw [Zsqrtd.norm_def]; norm_num
  refine ⟨⟨fun hu => ?_, fun a b hab => ?_⟩, fun hp => ?_⟩
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, hn2, Int.isUnit_iff] at hu
    omega
  · have hn := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, hn2] at hn
    have ha0 := Zsqrtd.norm_nonneg (by norm_num) a
    have hb0 := Zsqrtd.norm_nonneg (by norm_num) b
    have ha2 := norm_ne_two a
    have hb2 := norm_ne_two b
    have hb1 : 1 ≤ b.norm := by
      rcases hb0.lt_or_eq with hb | hb
      · omega
      · rw [← hb, mul_zero] at hn
        omega
    have ha4 : a.norm ≤ 4 := by nlinarith
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num) a, ← Zsqrtd.norm_eq_one_iff' (by norm_num) b]
    interval_cases h : a.norm <;> omega
  · have hdvd : (2 : ZSqrtNegFive) ∣ ⟨1, 1⟩ * ⟨1, -1⟩ :=
      ⟨⟨3, 0⟩, by
        ext
        · simp only [Int.reduceNeg, Zsqrtd.re_mul, mul_one, mul_neg, neg_neg, Int.reduceAdd,
            Zsqrtd.re_ofNat, Nat.cast_ofNat, Int.reduceMul, Zsqrtd.im_ofNat, mul_zero, add_zero]
        · simp only [Int.reduceNeg, Zsqrtd.im_mul, mul_neg, mul_one, neg_add_cancel,
            Zsqrtd.re_ofNat, Nat.cast_ofNat, mul_zero, Zsqrtd.im_ofNat, zero_mul, add_zero]⟩
    rcases hp.2.2 _ _ hdvd with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
    · have := congrArg Zsqrtd.re hc
      simp only [Int.reduceNeg, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Nat.cast_ofNat, Zsqrtd.im_ofNat,
        mul_zero, zero_mul, add_zero] at this
      omega

/-- In `ℤ`, `2` is irreducible and `4 = 2 · 2` is not.
Original citation: Milne, Algebraic Number Theory (course notes), p.8.
See more: Stacks Project, Tag 034P; Sharifi, Abstract Algebra.
See more: shoup-computational-intro, §16.9, unnumbered, prose.
Catalogue: nt-def-irreducible-element. -/
theorem irreducible_two_not_irreducible_four :
    Irreducible (2 : ℤ) ∧ ¬ Irreducible (4 : ℤ) := by
  refine ⟨Int.prime_two.irreducible, fun h => ?_⟩
  rcases h.isUnit_or_isUnit (show (4 : ℤ) = 2 * 2 by norm_num) with h2 | h2 <;>
  · rw [Int.isUnit_iff] at h2
    omega

/-- Degenerate case of `nt-def-irreducible-element`: `0` and the units `±1` of `ℤ` are not
irreducible. Mathlib's `Irreducible` omits the sources' clause `π ≠ 0` (it is stated for monoids);
in a domain `0 = 0 · 0` is a product of non-units, so the clause is automatic.
Original citation: Milne, Algebraic Number Theory (course notes), p.8.
See more: Stacks Project, Tag 034P; Sharifi, Abstract Algebra, Lemma 5.1.22.
See more: shoup-computational-intro, §16.9, unnumbered, prose.
Catalogue: nt-def-irreducible-element. -/
theorem not_irreducible_int_zero_one_neg_one :
    ¬ Irreducible (0 : ℤ) ∧ ¬ Irreducible (1 : ℤ) ∧ ¬ Irreducible (-1 : ℤ) :=
  ⟨not_irreducible_zero, not_irreducible_one, fun h => h.not_isUnit isUnit_one.neg⟩

/-- For a non-zero `π` in a commutative ring, `π` is prime
exactly when `(π)` is a prime ideal (Milne's definition), and, when `π` is moreover a non-unit,
exactly when `π ∣ ab` implies `π ∣ a` or `π ∣ b`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 15.
See more: Stacks Project, Tag 034P.
Catalogue: nt-def-prime-element. -/
theorem prime_iff_span_isPrime_and_dvd (R : Type*) [CommRing R] (π : R) (h0 : π ≠ 0) :
    (Prime π ↔ (Ideal.span {π}).IsPrime) ∧
      (¬ IsUnit π → (Prime π ↔ ∀ a b : R, π ∣ a * b → π ∣ a ∨ π ∣ b)) :=
  ⟨(Ideal.span_singleton_prime h0).symm,
    fun hu => ⟨fun hp => hp.2.2, fun hd => ⟨h0, hu, hd⟩⟩⟩

/-- Non-instance for `nt-def-prime-element`: in `ℤ`, `2` is prime and `4` is not; `0` is not
prime although `(0)` is a prime ideal, and `1` is not prime although it satisfies the
divisibility clause. These are the two hypotheses (`π ≠ 0`, `(π)` proper) in Milne's definition.
Original citation: Milne, Algebraic Number Theory (course notes), p. 15.
See more: Stacks Project, Tag 034P.
Catalogue: nt-def-prime-element. -/
theorem prime_int_degenerate :
    Prime (2 : ℤ) ∧ ¬ Prime (4 : ℤ) ∧
      (¬ Prime (0 : ℤ) ∧ (Ideal.span {(0 : ℤ)}).IsPrime) ∧
      (¬ Prime (1 : ℤ) ∧ ∀ a b : ℤ, (1 : ℤ) ∣ a * b → (1 : ℤ) ∣ a ∨ (1 : ℤ) ∣ b) := by
  refine ⟨Int.prime_two, fun h => ?_, ⟨not_prime_zero, ?_⟩, ⟨not_prime_one, fun a _ _ => ?_⟩⟩
  · exact (irreducible_two_not_irreducible_four.2) h.irreducible
  · rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact Ideal.isPrime_bot
  · exact Or.inl (one_dvd a)

/-- `ℤ` is integrally closed, but `ℤ[√5]` is not,
because `(1 + √5)/2` in its fraction field is a root of the monic `X² - X - 1` and is not in
`ℤ[√5]`.
Original citation: Milne, Algebraic Number Theory (course notes), Definition 2.8.
See more: Stein, Algebraic Number Theory, a Computational Approach (2012), Definition 3.1.2; Sharifi,
Abstract Algebra, Definition 11.4.18.
Catalogue: nt-def-integrally-closed-domain. -/
theorem isIntegrallyClosed_int_not_zsqrtd_five :
    IsIntegrallyClosed ℤ ∧ ¬ IsIntegrallyClosed ZSqrtFive := by
  refine ⟨inferInstance, fun h => ?_⟩
  have hinj : Function.Injective (algebraMap ZSqrtFive (FractionRing ZSqrtFive)) :=
    IsFractionRing.injective ZSqrtFive (FractionRing ZSqrtFive)
  have h2 : (2 : FractionRing ZSqrtFive) ≠ 0 := by
    rw [← map_ofNat (algebraMap ZSqrtFive (FractionRing ZSqrtFive)) 2]
    refine (map_ne_zero_iff _ hinj).mpr fun h2 => ?_
    have := congrArg Zsqrtd.re h2
    simp only [Nat.cast_ofNat, Zsqrtd.re_ofNat, Zsqrtd.re_zero, OfNat.ofNat_ne_zero] at this
  have hi : (2 : FractionRing ZSqrtFive) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  obtain ⟨s, hsdef⟩ : ∃ s : FractionRing ZSqrtFive,
      algebraMap ZSqrtFive (FractionRing ZSqrtFive) Zsqrtd.sqrtd = s := ⟨_, rfl⟩
  have hs : s * s = 5 := by
    rw [← hsdef, ← map_mul, Zsqrtd.dmuld, map_intCast]
    norm_num
  have hx : IsIntegral ZSqrtFive ((1 + s) * 2⁻¹) := by
    refine ⟨X ^ 2 - (X + C 1), monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X_add_C]
      exact_mod_cast (by norm_num : (1 : ℕ) < 2)
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_add, eval₂_X, eval₂_one, map_one]
      linear_combination (2⁻¹ * 2⁻¹ : FractionRing ZSqrtFive) * hs + ((3 + s) * 2⁻¹ + 1) * hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have hy2 : algebraMap ZSqrtFive (FractionRing ZSqrtFive) (2 * y) =
      algebraMap ZSqrtFive (FractionRing ZSqrtFive) (1 + Zsqrtd.sqrtd) := by
    rw [map_mul, hy, map_add, map_one, map_ofNat, hsdef]
    linear_combination (1 + s) * hi
  have := congrArg Zsqrtd.re (hinj hy2)
  simp only [Nat.cast_ofNat, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul,
    add_zero, Zsqrtd.re_add, Zsqrtd.re_one, Zsqrtd.re_sqrtd] at this
  omega

/-- Degenerate cases of `nt-def-integrally-closed-domain`: a field (`ℚ`) is integrally closed;
`ℤ` is integrally closed in `ℚ`, Milne's own `K`; and Mathlib's predicate holds vacuously for the
zero ring `PUnit`, which is not a domain and so lies outside Milne's definition.
Original citation: Milne, Algebraic Number Theory (course notes), Definition 2.8.
See more: Stein, Algebraic Number Theory, a Computational Approach (2012), Definition 3.1.2; Sharifi,
Abstract Algebra, Definition 11.4.18; Sharifi, Algebraic Number Theory, Definition 1.2.16.
Catalogue: nt-def-integrally-closed-domain. -/
theorem isIntegrallyClosed_rat_int_in_rat_punit :
    IsIntegrallyClosed ℚ ∧ IsIntegrallyClosedIn ℤ ℚ ∧ IsIntegrallyClosed PUnit := by
  refine ⟨inferInstance, (isIntegrallyClosed_iff_isIntegrallyClosedIn ℚ).mp inferInstance, ?_⟩
  have := (algebraMap PUnit (FractionRing PUnit)).codomain_trivial
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,
    ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun ⟨_, hy⟩ => hy ▸ isIntegral_algebraMap⟩⟩

end IntegrallyClosedSanity
