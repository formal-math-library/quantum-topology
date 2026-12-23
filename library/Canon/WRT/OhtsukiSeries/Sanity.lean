/-
Tests for the Ohtsuki series of an oriented 3-manifold.
-/
import Canon.WRT.OhtsukiSeries
import Canon.Lemmas.ComparisonTheorems.OhtsukiSeries.Evaluation
import Canon.Lemmas.HabiroRing.AdicValue
import Canon.Lemmas.HabiroRing.TaylorValue
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.WRT.FourthRoot
import Canon.Lemmas.WRT.LinkValue
import Canon.Manifold3.HomologySphere.Sanity
import Canon.WRT.Unified.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `WRT.IsOhtsukiSeries`

Values of power series at roots of unity (`WRT.IsOhtsukiSeries.HasAdicValue`):

* the constant series `1`, the series `1 + (q - 1)` of `q`, every polynomial, the series
  `∑ (-1)ᵏ (q - 1)ᵏ` of `q⁻¹`; the geometric series `∑ (q - 1)ᵏ` has no value;
* at `ζ = 1` the value is the constant coefficient; at a root of unity of prime power order the
  value is unique and lies in `ℤ[ζ]`; at a root of unity of order `6` every element of `ℤ[ζ]` is
  a value of every series;
* the `(ζ - 1)`-adic condition is `p`-adic convergence of the partial sums;
* Lemma 12.7 of Habiro's paper: a series is determined by its values at `exp (2πi/p)`;
* at a root of unity of order `5` a value gives the first two coefficients modulo `5`.

Interpolation of a family of values (`WRT.IsOhtsukiSeries.Interpolates`):

* the constant value `1` by the series `1`, the values of a polynomial by its Taylor expansion,
  the evaluations of an element of the Habiro ring by its Taylor series at `1`;
* a family with at most one value at each root is interpolated by at most one series, and for
  such a family to be interpolated is to have exactly one value at each root, to which the
  series converges; the family with the two values `1` and `ζ` is interpolated by two series;
* non-examples: no value, a series without a limit; the roles of the odd primes, of the prime
  powers, of the level `1` and of the fourth roots.

Ohtsuki series of an oriented 3-manifold (`WRT.IsOhtsukiSeries`):

* the 3-sphere has the Ohtsuki series `1`, and no other one if the surgery formula gives `1` on
  every framed link on which surgery gives the sphere;
* the defining condition in `p`-adic words, at every root of unity of odd prime power order, and
  with the fourth root `-A` of the source; on a manifold on which `τ` has at most one value at
  each of these roots, the condition says that `τ` has exactly one value there and that the
  series converges to it, as in the source, which is formula (12.4) of Habiro's paper for the
  homomorphism `ev_ζ`, and the Ohtsuki series is unique (Lemma 12.7 there);
* Theorem 12.6 of Habiro's paper: the Taylor series at `1` of a unified invariant of an integral
  homology sphere is an Ohtsuki series of it; when `τ` has at most one value it is the only
  one, and its constant coefficient is `1`;
* an Ohtsuki series is carried along orientation-preserving diffeomorphisms; its manifold is
  compact and connected with perfect fundamental groups, and `τ` has values in `ℤ[ζ]` at the
  roots of unity of odd prime power order;
* non-examples: the geometric series is never an Ohtsuki series; real projective 3-space and
  manifolds that are not compact have none;
* the Poincaré homology sphere, given by surgery on the left-handed trefoil with framing `-1`:
  at a root of unity `ζ` of order `5` at which `τ` has only one value, an Ohtsuki series
  converges to `1 + ζ (1 + ζ) (1 - ζ³)`, so it is `1 - 6 (q - 1) + ⋯` modulo `5`; for the mirror
  image, surgery on the right-handed trefoil with framing `1`, it is `1 + 6 (q - 1) + ⋯` modulo
  `5`, so the two series differ;
* the Poincaré homology sphere is built: an integral homology sphere with that surgery diagram
  exists, and `1 + ζ (1 + ζ) (1 - ζ³)` is a value of `τ` on it; with nothing assumed, an Ohtsuki
  series of it converges to this value at `ζ` and begins with `1 - 6 (q - 1)` modulo `5`, or
  else `τ` has a second value of level `5` on it; the surgery with framing `0` on the same knot
  is a built closed manifold without an Ohtsuki series;
* the Taylor series `1 - 6 (q - 1) + ⋯` of the series (16.1) of Habiro's paper has a limit at
  every root of unity of odd prime power order and interpolates `τ` of the built Poincaré
  homology sphere at the level `5`, with nothing assumed.
-/

namespace WRT

open scoped Manifold ContDiff

namespace IsOhtsukiSeries

open Polynomial

/-! ### Values of power series at roots of unity -/

/-- The Taylor expansion at `1` of an integer polynomial `P` has the value `P(ζ)` at every
complex number `ζ`. -/
theorem hasAdicValue_polynomial (P : ℤ[X]) (ζ : ℂ) :
    HasAdicValue ((taylor 1 P : ℤ[X]) : PowerSeries ℤ) ζ (aeval ζ P) := by
  intro n
  obtain ⟨c, hc, h⟩ := CyclotomicAdic.aeval_sub_sum_taylor_one P ζ n
  exact ⟨c, hc, by simpa [Polynomial.coeff_coe] using h⟩

/-- The constant series `1` has the value `1` at every `ζ`. -/
theorem hasAdicValue_one (ζ : ℂ) : HasAdicValue 1 ζ 1 := by
  simpa using hasAdicValue_polynomial 1 ζ

/-- The series `1 + (q - 1)` of `q` has the value `ζ` at `q = ζ`. -/
theorem hasAdicValue_one_add_X (ζ : ℂ) : HasAdicValue (1 + PowerSeries.X) ζ ζ := by
  have h := hasAdicValue_polynomial X ζ
  rw [taylor_X, aeval_X] at h
  simpa [add_comm] using h

/-- The series `∑ (-1)ᵏ (q - 1)ᵏ` of `q⁻¹` has the value `ζ⁻¹` at every root of unity `ζ`;
it is not a polynomial in `q`. -/
theorem hasAdicValue_inv {ζ : ℂ} {N : ℕ} (hN : 0 < N) (hζ : ζ ^ N = 1) :
    HasAdicValue (PowerSeries.mk fun k => (-1 : ℤ) ^ k) ζ ζ⁻¹ := by
  intro n
  have hζ0 : ζ ≠ 0 := fun h => by
    rw [h, zero_pow hN.ne'] at hζ
    exact zero_ne_one hζ
  have hinv : ζ⁻¹ = ζ ^ (N - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hζ0, ← pow_succ, Nat.sub_add_cancel hN, hζ]
  have hmem : ζ⁻¹ ∈ Algebra.adjoin ℤ {ζ} := by
    rw [hinv]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) _
  refine ⟨(-1) ^ n * ζ⁻¹, Subalgebra.mul_mem _ (Subalgebra.pow_mem _
    (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) hmem, ?_⟩
  have hsum : ∑ k ∈ Finset.range n, (((PowerSeries.coeff k
      (PowerSeries.mk fun k => (-1 : ℤ) ^ k) : ℤ) : ℂ)) * (ζ - 1) ^ k =
      ∑ k ∈ Finset.range n, (1 - ζ) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mk]
    push_cast
    rw [← mul_pow]
    ring_nf
  have hgeom := mul_geom_sum (1 - ζ) n
  rw [hsum]
  have h2 : (ζ - 1) ^ n * ((-1) ^ n * ζ⁻¹) = (1 - ζ) ^ n * ζ⁻¹ := by
    rw [← mul_assoc, ← mul_pow]
    ring_nf
  rw [h2]
  field_simp
  linear_combination hgeom

/-- A value lies in `ℤ[ζ]`. -/
theorem hasAdicValue_mem_adjoin {x : PowerSeries ℤ} {ζ t : ℂ} (h : HasAdicValue x ζ t) :
    t ∈ Algebra.adjoin ℤ {ζ} := by
  obtain ⟨c, hc, h0⟩ := h 0
  have : t = c := by simpa using h0
  rwa [this]

/-- At `ζ = 1` the only value of a series is its constant coefficient. -/
theorem hasAdicValue_at_one_iff (x : PowerSeries ℤ) (t : ℂ) :
    HasAdicValue x 1 t ↔ t = ((PowerSeries.constantCoeff x : ℤ) : ℂ) := by
  constructor
  · intro h
    obtain ⟨c, -, h1⟩ := h 1
    simpa [sub_eq_zero] using h1
  · rintro rfl n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨((PowerSeries.constantCoeff x : ℤ) : ℂ), Subalgebra.intCast_mem _ _, by simp⟩
    · refine ⟨0, Subalgebra.zero_mem _, ?_⟩
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h0
        exact absurd (Finset.mem_range.mpr hn) h0

/-- At a root of unity of prime power order a series has at most one value. -/
theorem hasAdicValue_unique {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) {x : PowerSeries ℤ} {t t' : ℂ} (h : HasAdicValue x ζ t)
    (h' : HasAdicValue x ζ t') : t = t' :=
  CyclotomicAdic.eq_of_forall_sub_one_pow hp he hζ (fun k => PowerSeries.coeff k x) h h'

/-- At a root of unity of prime power order the series `0` does not have the value `1`. -/
theorem not_hasAdicValue_zero_one {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) : ¬ HasAdicValue 0 ζ 1 := by
  intro h
  obtain ⟨c, hc, h1⟩ := h 1
  have h2 : ((1 : ℤ) : ℂ) = (ζ - 1) * c := by simpa using h1
  have h3 := CyclotomicAdic.natCast_dvd_of_eq_sub_one_mul hp he hζ hc h2
  have h4 : (p : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h3) with h | h
    · exact h
    · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
      omega
  exact hp.one_lt.ne' (by exact_mod_cast h4)

/-- A value is congruent to the constant coefficient of the series modulo `ζ - 1` in `ℤ[ζ]`. -/
theorem hasAdicValue_sub_constantCoeff {x : PowerSeries ℤ} {ζ t : ℂ} (h : HasAdicValue x ζ t) :
    ∃ c ∈ Algebra.adjoin ℤ {ζ}, t - ((PowerSeries.constantCoeff x : ℤ) : ℂ) = (ζ - 1) * c := by
  obtain ⟨c, hc, h1⟩ := h 1
  exact ⟨c, hc, by simpa using h1⟩

/-- The geometric series `∑ (q - 1)ᵏ` of `(2 - q)⁻¹` has no value at a root of unity `ζ` of prime
power order: its limit modulo the powers of `ζ - 1` is an inverse of `2 - ζ`, which does not
exist in `ℤ[ζ]`. -/
theorem not_hasAdicValue_geometric {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) (t : ℂ) :
    ¬ HasAdicValue (PowerSeries.mk fun _ => (1 : ℤ)) ζ t := fun h =>
  CyclotomicAdic.not_forall_sub_sum_sub_one_pow hp he hζ t fun n => by
    obtain ⟨c, hc, hn⟩ := h n
    exact ⟨c, hc, by simpa using hn⟩

/-- At a primitive `6`-th root of unity `ζ` the number `ζ - 1` is a unit of `ℤ[ζ]`, and every
element of `ℤ[ζ]` is a value of every series: the notion carries information only at roots of
unity of prime power order. -/
theorem hasAdicValue_of_isPrimitiveRoot_six {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6)
    (x : PowerSeries ℤ) {t : ℂ} (ht : t ∈ Algebra.adjoin ℤ {ζ}) : HasAdicValue x ζ t := by
  have h6 : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 6 := by
    intro p hp k hk
    have h2 : 2 ∣ p ^ k := by rw [hk]; norm_num
    have h3 : 3 ∣ p ^ k := by rw [hk]; norm_num
    have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
    have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  obtain ⟨v, hv, h1⟩ := CyclotomicAdic.exists_sub_one_mul_eq_one h6
    (CyclotomicAdic.aeval_cyclotomic_eq_zero (by norm_num) hζ)
  have hz : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) (Subalgebra.one_mem _)
  intro n
  refine ⟨v ^ n * (t - ∑ k ∈ Finset.range n, ((PowerSeries.coeff k x : ℤ) : ℂ) * (ζ - 1) ^ k),
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hv _) (Subalgebra.sub_mem _ ht
      (Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
        (Subalgebra.pow_mem _ hz _))), ?_⟩
  rw [← mul_assoc, ← mul_pow, h1, one_pow, one_mul]

/-- At a root of unity `ζ` of order `p ^ e`, `e ≠ 0`, having the value `t` means that the partial
sums of the series at `q = ζ` converge to `t` in the `p`-adic topology of `ℤ[ζ]`. -/
theorem hasAdicValue_iff_padic {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) (x : PowerSeries ℤ) (t : ℂ) :
    HasAdicValue x ζ t ↔ ∀ n : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ c ∈ Algebra.adjoin ℤ {ζ},
      t - ∑ k ∈ Finset.range N, ((PowerSeries.coeff k x : ℤ) : ℂ) * (ζ - 1) ^ k =
        (p : ℂ) ^ n * c :=
  CyclotomicAdic.forall_sub_one_pow_iff_forall_natCast_pow hp he hζ
    (fun k => PowerSeries.coeff k x) t

/-- Lemma 12.7 of Habiro's paper: a power series in `ℤ[[q - 1]]` is determined by its values at
the roots of unity `exp (2πi/p)`, `p` an odd prime. -/
theorem eq_of_hasAdicValue_exp {x y : PowerSeries ℤ}
    (h : ∀ p : ℕ, p.Prime → Odd p → ∃ t : ℂ,
      HasAdicValue x (Complex.exp (2 * Real.pi * Complex.I / p)) t ∧
      HasAdicValue y (Complex.exp (2 * Real.pi * Complex.I / p)) t) : x = y := by
  refine CyclotomicAdic.powerSeries_ext fun N => ?_
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 3)
  obtain ⟨t, hx, hy⟩ := h p hp (hp.odd_of_ne_two (by omega))
  exact ⟨p, 1, by omega, hp, one_ne_zero, _, t,
    by simpa using Complex.isPrimitiveRoot_exp p hp.ne_zero, hx, hy⟩

/-- In the ring `ℤ[ζ]` of a root of unity `ζ` of order `5`, the prime `5` is a multiple of
`(ζ - 1) ^ 2`. -/
theorem exists_five_eq_sub_one_sq_mul {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    ∃ w ∈ Algebra.adjoin ℤ {ζ}, (5 : ℂ) = (ζ - 1) ^ 2 * w := by
  have hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (hζ.ne_one (by norm_num)))
    linear_combination hζ.pow_eq_one
  refine ⟨aeval ζ (10 + 15 * (X - 1) + 9 * (X - 1) ^ 2 + 2 * (X - 1) ^ 3 : ℤ[X]),
    aeval_mem_adjoin_singleton ℤ ζ, ?_⟩
  simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one, map_ofNat]
  linear_combination (3 - 2 * ζ) * hΦ

/-- At a root of unity `ζ` of order `5`, a value of a series gives its first two coefficients
modulo `5`: if the series has the value `a + b (ζ - 1) + (ζ - 1)² c` with integers `a`, `b` and
an element `c` of `ℤ[ζ]`, then its constant coefficient is congruent to `a` and its coefficient
of `q - 1` is congruent to `b` modulo `5`. -/
theorem hasAdicValue_coeff_modEq_of_isPrimitiveRoot_five {x : PowerSeries ℤ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 5) {a b : ℤ} {c : ℂ} (hc : c ∈ Algebra.adjoin ℤ {ζ})
    (h : HasAdicValue x ζ (a + b * (ζ - 1) + (ζ - 1) ^ 2 * c)) :
    PowerSeries.coeff 0 x ≡ a [ZMOD 5] ∧ PowerSeries.coeff 1 x ≡ b [ZMOD 5] := by
  obtain ⟨d, hd, h2⟩ := h 2
  obtain ⟨w, hw, h5⟩ := exists_five_eq_sub_one_sq_mul hζ
  have hζ' : IsPrimitiveRoot ζ (5 ^ 1) := by simpa using hζ
  have hz : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) (Subalgebra.one_mem _)
  have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by norm_num))
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h2
  have hα : ((a - PowerSeries.coeff 0 x : ℤ) : ℂ) =
      (ζ - 1) * (((PowerSeries.coeff 1 x - b : ℤ) : ℂ) + (ζ - 1) * (d - c)) := by
    push_cast
    linear_combination h2
  have h5a : (5 : ℤ) ∣ a - PowerSeries.coeff 0 x :=
    CyclotomicAdic.natCast_dvd_of_eq_sub_one_mul Nat.prime_five one_ne_zero hζ'
      (Subalgebra.add_mem _ (Subalgebra.intCast_mem _ _)
        (Subalgebra.mul_mem _ hz (Subalgebra.sub_mem _ hd hc))) hα
  obtain ⟨a', ha'⟩ := h5a
  have ha'' : ((a : ℂ) - (PowerSeries.coeff 0 x : ℤ)) = 5 * a' := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) ha'
  have hβ : ((b - PowerSeries.coeff 1 x : ℤ) : ℂ) = (ζ - 1) * (d - c - a' * w) := by
    refine mul_left_cancel₀ hne ?_
    push_cast
    linear_combination h2 - ha'' - (a' : ℂ) * h5
  have h5b : (5 : ℤ) ∣ b - PowerSeries.coeff 1 x :=
    CyclotomicAdic.natCast_dvd_of_eq_sub_one_mul Nat.prime_five one_ne_zero hζ'
      (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hd hc)
        (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hw)) hβ
  exact ⟨Int.modEq_iff_dvd.2 ⟨a', ha'⟩, Int.modEq_iff_dvd.2 h5b⟩

/-! ### The generic interpolation property -/

/-- For a primitive `4 p ^ e`-th root of unity `A`, the fourth power `A ^ 4` is a primitive
`p ^ e`-th root of unity. -/
theorem isPrimitiveRoot_pow_four {A : ℂˣ} {n : ℕ} (hn : n ≠ 0)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * n)) : IsPrimitiveRoot ((A : ℂ) ^ 4) n :=
  hA.pow (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hn)) rfl

/-- The unit `exp (2πi/n)` of `ℂ`. -/
noncomputable def expUnitB (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

/-- `exp (2πi/(4 n))` is a primitive `4 n`-th root of unity. -/
theorem isPrimitiveRoot_expUnit {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot ((expUnitB (4 * n) : ℂˣ) : ℂ) (4 * n) :=
  Complex.isPrimitiveRoot_exp (4 * n) (Nat.mul_ne_zero (by norm_num) hn)

/-- The constant value `1` is interpolated by the series `1`. -/
theorem interpolates_one : Interpolates (fun _ _ t => t = 1) 1 :=
  fun _ _ _ _ _ _ _ => ⟨1, rfl, hasAdicValue_one _⟩

/-- The values `P(ζ)` of an integer polynomial `P` at `ζ = A ^ 4` are interpolated by the Taylor
expansion of `P` at `1`. -/
theorem interpolates_polynomial (P : ℤ[X]) :
    Interpolates (fun _ A t => t = aeval ((A : ℂ) ^ 4) P)
      ((taylor 1 P : ℤ[X]) : PowerSeries ℤ) :=
  fun _ _ _ _ _ _ _ => ⟨_, rfl, hasAdicValue_polynomial P _⟩

/-- The values `ζ⁻¹` at `ζ = A ^ 4` are interpolated by the series `∑ (-1)ᵏ (q - 1)ᵏ`. -/
theorem interpolates_inv :
    Interpolates (fun _ A t => t = ((A : ℂ) ^ 4)⁻¹) (PowerSeries.mk fun k => (-1 : ℤ) ^ k) :=
  fun p e _ hp _ _ hA => ⟨_, rfl, hasAdicValue_inv (N := p ^ e) (pow_pos hp.pos e)
    (isPrimitiveRoot_pow_four (pow_ne_zero e hp.ne_zero) hA).pow_eq_one⟩

/-- The evaluations `ev_ζ(J)`, `ζ = A ^ 4`, of an element `J` of the Habiro ring are interpolated
by the Taylor series `ι_1(J)`. -/
theorem interpolates_habiro (J : HabiroRingB) :
    Interpolates (fun _ A t => ∃ hζ : IsOfFinOrder ((A : ℂ) ^ 4), t = HabiroRingB.eval _ hζ J)
      (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) := by
  intro p e A hp _ he hA
  have hζ := isPrimitiveRoot_pow_four (pow_ne_zero e hp.ne_zero) hA
  have hfin : IsOfFinOrder ((A : ℂ) ^ 4) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ e, pow_pos hp.pos e, hζ.pow_eq_one⟩
  exact ⟨_, ⟨hfin, rfl⟩, fun n => HabiroRingB.eval_sub_sum_taylor_one hfin J n⟩

/-- Lemma 12.7 of Habiro's paper: values that are single-valued at the roots of unity of odd
prime power order are interpolated by at most one series. -/
theorem interpolates_unique {V : ℕ → ℂˣ → ℂ → Prop}
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', V (p ^ e) A t → V (p ^ e) A t' → t = t')
    {x y : PowerSeries ℤ} (hx : Interpolates V x) (hy : Interpolates V y) : x = y := by
  refine CyclotomicAdic.powerSeries_ext fun N => ?_
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 3)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA := isPrimitiveRoot_expUnit (pow_ne_zero 1 hp.ne_zero)
  obtain ⟨t, ht, hxt⟩ := hx p 1 _ hp hodd one_ne_zero hA
  obtain ⟨t', ht', hyt⟩ := hy p 1 _ hp hodd one_ne_zero hA
  obtain rfl := hV p 1 _ hp hodd one_ne_zero hA t t' ht ht'
  exact ⟨p, 1, by omega, hp, one_ne_zero, _, t,
    isPrimitiveRoot_pow_four (pow_ne_zero 1 hp.ne_zero) hA, hxt, hyt⟩

/-- For a family with at most one value at each root, to be interpolated by a series is to have
exactly one value at every root of unity `ζ = A ^ 4` of odd prime power order, to which the
series converges: the form `ev_ζ(x) = τ_ζ` of the source. -/
theorem interpolates_iff_forall_unique {V : ℕ → ℂˣ → ℂ → Prop}
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', V (p ^ e) A t → V (p ^ e) A t' → t = t') (x : PowerSeries ℤ) :
    Interpolates V x ↔ ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ HasAdicValue x ((A : ℂ) ^ 4) t := by
  refine forall_congr' fun p => forall_congr' fun e => forall_congr' fun A =>
    forall_congr' fun hp => forall_congr' fun hodd => forall_congr' fun he =>
    forall_congr' fun hA => exists_congr fun t => and_congr_left fun _ => ?_
  exact ⟨fun ht s => ⟨fun hs => hV p e A hp hodd he hA s t hs ht, fun hs => hs ▸ ht⟩,
    fun ht => (ht t).2 rfl⟩

/-- A family with two values may be interpolated by two series: the family with the values `1`
and `ζ` at every root of unity `ζ = A ^ 4` is interpolated by the series `1` and by the series
`1 + (q - 1)` of `q`. -/
theorem interpolates_one_and_one_add_X :
    Interpolates (fun _ A t => t = 1 ∨ t = (A : ℂ) ^ 4) 1 ∧
      Interpolates (fun _ A t => t = 1 ∨ t = (A : ℂ) ^ 4) (1 + PowerSeries.X) ∧
      (1 : PowerSeries ℤ) ≠ 1 + PowerSeries.X := by
  refine ⟨fun _ _ _ _ _ _ _ => ⟨1, Or.inl rfl, hasAdicValue_one _⟩,
    fun _ _ _ _ _ _ _ => ⟨_, Or.inr rfl, hasAdicValue_one_add_X _⟩, fun h => ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp at h1

/-- Among the values at a root of unity of odd prime power order `ζ = A ^ 4`, one lies in
`ℤ[ζ]`. -/
theorem interpolates_exists_mem_adjoin {V : ℕ → ℂˣ → ℂ → Prop} {x : PowerSeries ℤ}
    (h : Interpolates V x) {p e : ℕ} {A : ℂˣ} (hp : p.Prime) (hodd : Odd p) (he : e ≠ 0)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * p ^ e)) :
    ∃ t ∈ Algebra.adjoin ℤ {(A : ℂ) ^ 4}, V (p ^ e) A t := by
  obtain ⟨t, ht, hx⟩ := h p e A hp hodd he hA
  exact ⟨t, hasAdicValue_mem_adjoin hx, ht⟩

/-- The interpolation property in `p`-adic words: at every root of unity `ζ = A ^ 4` of odd
prime power order `p ^ e` some value is the limit of the partial sums of the series at `q = ζ`
in the `p`-adic topology of `ℤ[ζ]`. -/
theorem interpolates_iff_padic (V : ℕ → ℂˣ → ℂ → Prop) (x : PowerSeries ℤ) :
    Interpolates V x ↔ ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) → ∃ t, V (p ^ e) A t ∧ ∀ n : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ,
        N₀ ≤ N → ∃ c ∈ Algebra.adjoin ℤ {(A : ℂ) ^ 4},
          t - ∑ k ∈ Finset.range N, ((PowerSeries.coeff k x : ℤ) : ℂ) * ((A : ℂ) ^ 4 - 1) ^ k =
            (p : ℂ) ^ n * c := by
  refine forall_congr' fun p => forall_congr' fun e => forall_congr' fun A =>
    forall_congr' fun hp => forall_congr' fun _ => forall_congr' fun he =>
    forall_congr' fun hA => exists_congr fun t => and_congr_right fun _ =>
    hasAdicValue_iff_padic hp he (isPrimitiveRoot_pow_four (pow_ne_zero e hp.ne_zero) hA) x t

/-- The series `0` does not interpolate the constant value `1`. -/
theorem not_interpolates_one_zero : ¬ Interpolates (fun _ _ t => t = 1) 0 := fun h => by
  have hA := isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero)
  obtain ⟨t, rfl, ht⟩ := h 3 1 _ Nat.prime_three (by decide) one_ne_zero hA
  exact not_hasAdicValue_zero_one Nat.prime_three one_ne_zero
    (isPrimitiveRoot_pow_four (pow_ne_zero 1 Nat.prime_three.ne_zero) hA) ht

/-- The series `1 + (q - 1)` does not interpolate the constant value `1`. -/
theorem not_interpolates_one_one_add_X :
    ¬ Interpolates (fun _ _ t => t = 1) (1 + PowerSeries.X) := fun h => by
  have h1 := congrArg (PowerSeries.coeff 1)
    (interpolates_unique (fun _ _ _ _ _ _ _ _ _ ht ht' => ht.trans ht'.symm) h interpolates_one)
  simp at h1

/-- Without values nothing is interpolated. -/
theorem not_interpolates_false (x : PowerSeries ℤ) : ¬ Interpolates (fun _ _ _ => False) x :=
  fun h => by
    obtain ⟨_, ht, -⟩ := h 3 1 _ Nat.prime_three (by decide) one_ne_zero
      (isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero))
    exact ht

/-- The geometric series `∑ (q - 1)ᵏ` interpolates no values at all: at a primitive cube root of
unity it does not converge in `ℤ[ζ]`. -/
theorem not_interpolates_geometric (V : ℕ → ℂˣ → ℂ → Prop) :
    ¬ Interpolates V (PowerSeries.mk fun _ => (1 : ℤ)) := fun h => by
  have hA := isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero)
  obtain ⟨t, -, ht⟩ := h 3 1 _ Nat.prime_three (by decide) one_ne_zero hA
  exact not_hasAdicValue_geometric Nat.prime_three one_ne_zero
    (isPrimitiveRoot_pow_four (pow_ne_zero 1 Nat.prime_three.ne_zero) hA) t ht

/-- Prime powers count, not only primes: values that are missing at the order `9` are not
interpolated. -/
theorem not_interpolates_of_no_value_at_nine (x : PowerSeries ℤ) :
    ¬ Interpolates (fun r _ t => r ≠ 9 ∧ t = 1) x := fun h => by
  obtain ⟨_, ⟨hn, -⟩, -⟩ := h 3 2 _ Nat.prime_three (by decide) two_ne_zero
    (isPrimitiveRoot_expUnit (pow_ne_zero 2 Nat.prime_three.ne_zero))
  exact hn (by norm_num)

/-- The prime `2` plays no role: values that are missing at the orders `2 ^ k` can be
interpolated. -/
theorem interpolates_of_no_value_at_two_power :
    Interpolates (fun r _ t => (∀ k : ℕ, r ≠ 2 ^ k) ∧ t = 1) 1 := by
  intro p e A hp hodd he _
  refine ⟨1, ⟨fun k hk => ?_, rfl⟩, hasAdicValue_one _⟩
  have h2 : p ∣ 2 ^ k := by
    rw [← hk]
    exact dvd_pow_self p he
  have h3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
  rw [h3] at hodd
  exact absurd hodd (by decide)

/-- The root of unity `1` plays no role: values that are missing at the level `1` can be
interpolated. -/
theorem interpolates_of_no_value_at_one :
    Interpolates (fun r _ t => r ≠ 1 ∧ t = 1) 1 := by
  intro p e A hp _ he _
  exact ⟨1, ⟨(Nat.one_lt_pow he hp.one_lt).ne', rfl⟩, hasAdicValue_one _⟩

/-- Only the fourth roots of four times the order count, and the level is the order of the root
of unity: a family that has the value `1` at the pairs `(r, A)` with `A` a primitive `4r`-th
root of unity whose fourth power has order `r`, and no value at any other pair, is interpolated
by the series `1`. -/
theorem interpolates_of_value_at_admissible :
    Interpolates
      (fun r A t => IsPrimitiveRoot (A : ℂ) (4 * r) ∧ orderOf ((A : ℂ) ^ 4) = r ∧ t = 1) 1 :=
  fun _ e _ hp _ _ hA => ⟨1, ⟨hA,
    (isPrimitiveRoot_pow_four (pow_ne_zero e hp.ne_zero) hA).eq_orderOf.symm, rfl⟩,
    hasAdicValue_one _⟩

/-- Every fourth root of four times the order counts: a family that has the value `1` except at
the fourth root `exp (2πi/12)` of a primitive cube root of unity, where it has none, is
interpolated by no series. -/
theorem not_interpolates_of_no_value_at_expUnit (x : PowerSeries ℤ) :
    ¬ Interpolates (fun _ A t => A ≠ expUnitB (4 * 3 ^ 1) ∧ t = 1) x := fun h => by
  obtain ⟨_, ⟨hne, -⟩, -⟩ := h 3 1 _ Nat.prime_three (by decide) one_ne_zero
    (isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero))
  exact hne rfl

end IsOhtsukiSeries

/-! ### The Ohtsuki series of an oriented 3-manifold -/

section Manifold

open IsOhtsukiSeries

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The defining condition in the words of the source: the manifold is an integral homology
sphere, and at every root of unity `ζ = A ^ 4` of odd prime power order `p ^ e` it has an
invariant which is the limit of the partial sums of the series at `q = ζ` in the `p`-adic
topology of `ℤ[ζ]`. -/
theorem isOhtsukiSeries_iff_padic (x : PowerSeries ℤ) :
    IsOhtsukiSeries M o x ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, IsValue (p ^ e) A M o t ∧ ∀ n : ℕ, ∃ N₀ : ℕ,
          ∀ N : ℕ, N₀ ≤ N → ∃ c ∈ Algebra.adjoin ℤ {(A : ℂ) ^ 4},
            t - ∑ k ∈ Finset.range N, ((PowerSeries.coeff k x : ℤ) : ℂ) * ((A : ℂ) ^ 4 - 1) ^ k =
              (p : ℂ) ^ n * c :=
  and_congr_right fun _ => interpolates_iff_padic _ x

/-- The form of the source.  On a manifold on which `τ` has at most one value at each root of
unity of odd prime power order, a series is an Ohtsuki series exactly when the manifold is an
integral homology sphere and at each of these roots `τ` has exactly one value, to which the
series converges: `ev_ζ(x) = τ_ζ(M)`. -/
theorem isOhtsukiSeries_iff_forall_unique
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t') (x : PowerSeries ℤ) :
    IsOhtsukiSeries M o x ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, IsValue (p ^ e) A M o s ↔ s = t) ∧ HasAdicValue x ((A : ℂ) ^ 4) t :=
  and_congr_right fun _ => interpolates_iff_forall_unique hV x

/-- Formula (12.4) of the source.  On a manifold on which `τ` has at most one value at each root of
unity of odd prime power order, a series is an Ohtsuki series exactly when the manifold is an
integral homology sphere and at each of these roots `τ` has exactly one value `t`, which lies in
`ℤ[ζ]`, and `ev_ζ(x) = t` in `lim ℤ[ζ]/((ζ - 1)ⁿ)`, for the ring homomorphism `ev_ζ` on `ℤ[[q - 1]]`
that `q ↦ ζ` induces.  With nothing assumed this is
`ComparisonTheorems.OhtsukiSeries.isOhtsukiSeries_iff_evalOhtsuki_eq`. -/
theorem isOhtsukiSeries_iff_forall_evalAdic_eq
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t') (x : PowerSeries ℤ) :
    IsOhtsukiSeries M o x ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t : Algebra.adjoin ℤ {(A : ℂ) ^ 4}, (∀ s, IsValue (p ^ e) A M o s ↔ s = t) ∧
          HabiroRing.evalAdic ((⟨(A : ℂ) ^ 4, Algebra.self_mem_adjoin_singleton ℤ _⟩ :
            Algebra.adjoin ℤ {(A : ℂ) ^ 4}) - 1) x = AdicCompletion.of _ _ t := by
  rw [isOhtsukiSeries_iff_forall_unique hV]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun e =>
    forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨⟨t, hasAdicValue_mem_adjoin hx⟩, ht,
      (ComparisonTheorems.OhtsukiSeries.evalAdic_eq_of_iff x _).2 hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨t, ht, (ComparisonTheorems.OhtsukiSeries.evalAdic_eq_of_iff x t).1 hx⟩

/-- The condition at every root of unity of odd prime power order: each root of unity `ζ` of
order `p ^ e` has a fourth root `A` that is a primitive `4 p ^ e`-th root of unity, and for each
such `A` an Ohtsuki series takes at `q = ζ` a value which is an invariant of the manifold for
the Kauffman variable `A`. -/
theorem isOhtsukiSeries_exists_of_isPrimitiveRoot {x : PowerSeries ℤ} (h : IsOhtsukiSeries M o x)
    {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : e ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) :
    (∃ A : ℂˣ, (A : ℂ) ^ 4 = ζ ∧ IsPrimitiveRoot (A : ℂ) (4 * p ^ e)) ∧
      ∀ A : ℂˣ, (A : ℂ) ^ 4 = ζ → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, IsValue (p ^ e) A M o t ∧ HasAdicValue x ζ t := by
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ e, pow_pos hp.pos e, hζ.pow_eq_one⟩
  refine ⟨?_, fun A hA hprim => ?_⟩
  · obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hfin
    exact ⟨A, hA, by rwa [← hζ.eq_orderOf] at hprim⟩
  · obtain ⟨t, ht, hx⟩ := h.2 p e A hp hodd he hprim
    exact ⟨t, ht, hA ▸ hx⟩

/-- The condition may be stated with the fourth root `a = -A` of the source in place of the
Kauffman variable `A`: the negative of a primitive `4 p ^ e`-th root of unity is one, with the
same fourth power. -/
theorem isOhtsukiSeries_iff_forall_neg (x : PowerSeries ℤ) :
    IsOhtsukiSeries M o x ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (p e : ℕ) (a : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (a : ℂ) (4 * p ^ e) →
        ∃ t, IsValue (p ^ e) (-a) M o t ∧ HasAdicValue x ((a : ℂ) ^ 4) t := by
  have key : ∀ (p e : ℕ) (a : ℂˣ), p.Prime → IsPrimitiveRoot (a : ℂ) (4 * p ^ e) →
      ((-a : ℂˣ) : ℂ) ^ 4 = (a : ℂ) ^ 4 ∧ IsPrimitiveRoot ((-a : ℂˣ) : ℂ) (4 * p ^ e) :=
    fun p e a hp ha => ⟨by rw [Units.val_neg, neg_pow]; norm_num, by
      rw [Units.val_neg]
      exact isPrimitiveRoot_neg_of_four_mul (pow_ne_zero e hp.ne_zero) ha⟩
  refine and_congr_right fun _ => ⟨fun h p e a hp hodd he ha => ?_, fun h p e A hp hodd he hA => ?_⟩
  · obtain ⟨h1, h2⟩ := key p e a hp ha
    obtain ⟨t, ht, hx⟩ := h p e (-a) hp hodd he h2
    exact ⟨t, ht, h1 ▸ hx⟩
  · obtain ⟨h1, h2⟩ := key p e A hp hA
    obtain ⟨t, ht, hx⟩ := h p e (-A) hp hodd he h2
    exact ⟨t, by rwa [neg_neg] at ht, h1 ▸ hx⟩

/-- A manifold with an Ohtsuki series is compact and connected, and its fundamental groups are
perfect. -/
theorem isOhtsukiSeries_commutator_eq_top {x : PowerSeries ℤ} (h : IsOhtsukiSeries M o x) :
    CompactSpace M ∧ ConnectedSpace M ∧ ∀ m : M, commutator (FundamentalGroup M m) = ⊤ :=
  ⟨h.1.2.2.1, h.1.2.2.2.2.1, h.1.commutator_eq_top⟩

/-- Theorem 12.6 of Habiro's paper in elementary form: if the evaluations of an element `J` of
the Habiro ring at the roots of unity of odd prime power order are invariants of the integral
homology sphere `M`, then the Taylor series `ι_1(J)` is an Ohtsuki series of `M`. -/
theorem isOhtsukiSeries_taylor (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {J : HabiroRingB}
    (hJ : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ hζ : IsOfFinOrder ((A : ℂ) ^ 4), IsValue (p ^ e) A M o (HabiroRingB.eval _ hζ J)) :
    IsOhtsukiSeries M o (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) := by
  refine ⟨hM, fun p e A hp hodd he hA => ?_⟩
  have hζ := isPrimitiveRoot_pow_four (pow_ne_zero e hp.ne_zero) hA
  have hfin : IsOfFinOrder ((A : ℂ) ^ 4) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ e, pow_pos hp.pos e, hζ.pow_eq_one⟩
  exact ⟨_, hJ p e A hp hodd he hA hfin, fun n => HabiroRingB.eval_sub_sum_taylor_one hfin J n⟩

/-- Theorem 12.6 of Habiro's paper: the Taylor series `ι_1(J)` of a unified invariant `J` of an
integral homology sphere is an Ohtsuki series of it. -/
theorem isOhtsukiSeries_taylor_of_isUnifiedInvariant
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {J : HabiroRingB}
    (hJ : IsUnifiedInvariant M o J) :
    IsOhtsukiSeries M o (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) :=
  isOhtsukiSeries_taylor hM fun p e A hp _ _ hA hζ => by
    have hord : orderOf ((A : ℂ) ^ 4) = p ^ e :=
      (isPrimitiveRoot_pow_four (pow_ne_zero e hp.ne_zero) hA).eq_orderOf.symm
    have h := hJ.2 _ hζ A rfl (by rw [hord]; exact hA)
    rwa [hord] at h

/-- The Ohtsuki series is unique as soon as the invariants at the roots of unity of odd prime
power order are single-valued (Lemma 12.7 of Habiro's paper). -/
theorem isOhtsukiSeries_unique
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {x y : PowerSeries ℤ} (hx : IsOhtsukiSeries M o x) (hy : IsOhtsukiSeries M o y) : x = y :=
  interpolates_unique hV hx.2 hy.2

/-- Theorem 12.6 of Habiro's paper, the converse direction: when the invariants at the roots of
unity of odd prime power order are single-valued, an Ohtsuki series of a manifold with the
unified invariant `J` is the Taylor series `ι_1(J)`. -/
theorem isOhtsukiSeries_eq_taylor_of_isUnifiedInvariant
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedInvariant M o J) {x : PowerSeries ℤ}
    (hx : IsOhtsukiSeries M o x) : x = HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J :=
  isOhtsukiSeries_unique hV hx (isOhtsukiSeries_taylor_of_isUnifiedInvariant hx.1 hJ)

/-- When the invariants at the roots of unity of odd prime power order are single-valued, the
Ohtsuki series of a manifold with a unified invariant has the constant coefficient `1`: it is
of the form `1 + ∑_{n ≥ 1} λₙ (q - 1)ⁿ`. -/
theorem isOhtsukiSeries_constantCoeff_of_isUnifiedInvariant
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedInvariant M o J) {x : PowerSeries ℤ}
    (hx : IsOhtsukiSeries M o x) : PowerSeries.constantCoeff x = 1 := by
  rw [isOhtsukiSeries_eq_taylor_of_isUnifiedInvariant hV hJ hx, HabiroRingB.constantCoeff_taylor]
  have h := HabiroRingB.map_eval (Int.castRingHom ℂ) (IsOfFinOrder.one (G := ℤ))
    ((Int.castRingHom ℂ).toMonoidHom.isOfFinOrder IsOfFinOrder.one) J
  simp only [map_one] at h
  rw [hJ.eval_one, eq_intCast] at h
  exact_mod_cast h

/-- An invariant at a root of unity `ζ = A ^ 4` of odd prime power order lies in `ℤ[ζ]`, if the
manifold has an Ohtsuki series. -/
theorem isOhtsukiSeries_exists_mem_adjoin {x : PowerSeries ℤ} (h : IsOhtsukiSeries M o x)
    {p e : ℕ} {A : ℂˣ} (hp : p.Prime) (hodd : Odd p) (he : e ≠ 0)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * p ^ e)) :
    ∃ t ∈ Algebra.adjoin ℤ {(A : ℂ) ^ 4}, IsValue (p ^ e) A M o t :=
  interpolates_exists_mem_adjoin h.2 hp hodd he hA

/-- The geometric series `∑ (q - 1)ᵏ` is not an Ohtsuki series of any manifold. -/
theorem not_isOhtsukiSeries_geometric :
    ¬ IsOhtsukiSeries M o (PowerSeries.mk fun _ => (1 : ℤ)) := fun h =>
  not_interpolates_geometric _ h.2

/-- A manifold that is not compact, such as `ℝ³`, has no Ohtsuki series: it is not the result of
surgery on a framed link, so it has no invariants. -/
theorem not_isOhtsukiSeries_of_noncompactSpace [NoncompactSpace M] (x : PowerSeries ℤ) :
    ¬ IsOhtsukiSeries M o x := fun h => by
  obtain ⟨_, ht, -⟩ := h.2 3 1 _ Nat.prime_three (by decide) one_ne_zero
    (isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero))
  exact not_isValue_of_noncompactSpace ht

/-- Euclidean space `ℝ³`, with any orientation, has no Ohtsuki series. -/
theorem not_isOhtsukiSeries_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (x : PowerSeries ℤ) :
    ¬ IsOhtsukiSeries (EuclideanSpace ℝ (Fin 3)) o x :=
  not_isOhtsukiSeries_of_noncompactSpace x

/-- Real projective 3-space, with any orientation, has no Ohtsuki series in the sense of
`WRT.IsOhtsukiSeries`: it is not an integral homology sphere, since its first homology group has
order two. -/
theorem not_isOhtsukiSeries_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (x : PowerSeries ℤ) :
    ¬ IsOhtsukiSeries (Manifold3.SphereQuotient Quaternion.signSubgroup) o x := fun h =>
  Manifold3.not_isIntegralHomologySphere_projectiveSpace h.1

/-- An Ohtsuki series of an oriented 3-manifold is an Ohtsuki series of every oriented
3-manifold related to it by an orientation-preserving diffeomorphism. -/
theorem isOhtsukiSeries_of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (hd : o.Diffeomorphic o') {x : PowerSeries ℤ}
    (h : IsOhtsukiSeries M o x) : IsOhtsukiSeries M' o' x := by
  obtain ⟨f, -⟩ := id hd
  refine ⟨h.1.of_homeomorph f.toHomeomorph (by simp), fun p e A hp hodd he hA => ?_⟩
  obtain ⟨t, ht, hx⟩ := h.2 p e A hp hodd he hA
  exact ⟨t, ht.of_diffeomorphic hd, hx⟩

end Manifold

/-! ### The 3-sphere -/

section Sphere

open IsOhtsukiSeries

/-- The constant series `1` is an Ohtsuki series of the 3-sphere with its standard
orientation. -/
theorem isOhtsukiSeries_sphere_one :
    IsOhtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨Manifold3.isIntegralHomologySphere_sphere, fun p e A hp _ _ _ =>
    ⟨1, isValue_sphere_one (p ^ e) A (pow_pos hp.pos e), hasAdicValue_one _⟩⟩

/-- Theorem 12.6 of Habiro's paper for the 3-sphere: the element `1` of the Habiro ring is a
unified invariant of the 3-sphere, and its Taylor series at `1`, which is the constant series
`1`, is an Ohtsuki series of the 3-sphere. -/
theorem isOhtsukiSeries_sphere_taylor_one :
    IsUnifiedInvariant (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 ∧
      IsOhtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one 1) ∧
      HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one 1 = 1 := by
  have hJ : IsUnifiedInvariant (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
    ⟨Manifold3.isIntegralHomologySphere_sphere, fun ζ hζ A _ _ => by
      rw [map_one]
      exact isValue_sphere_one _ A (orderOf_pos_iff.mpr hζ)⟩
  exact ⟨hJ, isOhtsukiSeries_taylor_of_isUnifiedInvariant
    Manifold3.isIntegralHomologySphere_sphere hJ, map_one _⟩

/-- The constant series `1` is an Ohtsuki series of every oriented 3-manifold related to the
3-sphere by an orientation-preserving diffeomorphism. -/
theorem isOhtsukiSeries_one_of_diffeomorphic_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hd : (Manifold.sphereOrientation 3).Diffeomorphic o) :
    IsOhtsukiSeries M o 1 :=
  isOhtsukiSeries_of_diffeomorphic hd isOhtsukiSeries_sphere_one

/-- If the invariants of the 3-sphere at the roots of unity of odd prime power order are all
equal to `1`, as the invariance of the surgery formula under the moves of Kirby says, then `1`
is its only Ohtsuki series. -/
theorem isOhtsukiSeries_sphere_iff
    (h1 : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t, IsValue (p ^ e) A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) t → t = 1) (x : PowerSeries ℤ) :
    IsOhtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) x ↔ x = 1 :=
  ⟨fun hx => isOhtsukiSeries_unique (fun p e A hp hodd he hA t t' ht ht' =>
    (h1 p e A hp hodd he hA t ht).trans (h1 p e A hp hodd he hA t' ht').symm) hx
      isOhtsukiSeries_sphere_one, fun hx => hx ▸ isOhtsukiSeries_sphere_one⟩

end Sphere

/-! ### The Poincaré homology sphere -/

section Poincare

open IsOhtsukiSeries Diagram Polynomial

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {x : PowerSeries ℤ}

/-- A root of unity `ζ` of order `5` is the fourth power of a primitive twentieth root of
unity. -/
theorem exists_isPrimitiveRoot_twenty_pow_four_eq {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    ∃ A : ℂˣ, (A : ℂ) ^ 4 = ζ ∧ IsPrimitiveRoot (A : ℂ) (4 * 5 ^ 1) := by
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, hζ.pow_eq_one⟩
  obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hfin
  exact ⟨A, hA, by rwa [← hζ.eq_orderOf] at hprim⟩

/-- Value.  Let `(M, o)` be obtained by surgery on the left-handed trefoil with framing `-1`,
as the Poincaré homology sphere is, and let `A` be a primitive twentieth root of unity and
`ζ = A⁴`.  If `τ` has only one value on `(M, o)` at the level `5` for `A`, then an Ohtsuki
series of `(M, o)` converges at `q = ζ` to `1 + ζ (1 + ζ) (1 - ζ³)`, the value at `ζ` of the
series (16.1) of Habiro's paper. -/
theorem isOhtsukiSeries_hasAdicValue_of_isSurgeryDiagram_trefoilLeft
    (hx : IsOhtsukiSeries M o x) (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t) :
    HasAdicValue x ((A : ℂ) ^ 4)
      (1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)) := by
  obtain ⟨t, ht, h⟩ := hx.2 5 1 A Nat.prime_five (by decide) one_ne_zero (by simpa using hA)
  rw [pow_one] at ht
  rwa [huniq _ _ ht (isValue_five_of_isSurgeryDiagram_trefoilLeft oD hD hA)] at h

/-- Value.  Under the same hypotheses, the Ohtsuki series of a manifold obtained by surgery on
the left-handed trefoil with framing `-1`, as the Poincaré homology sphere is, begins with
`1 - 6 (q - 1)` modulo `5`: its constant coefficient is congruent to `1` and its coefficient of
`q - 1` to `-6`. -/
theorem isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilLeft (hx : IsOhtsukiSeries M o x)
    (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t) :
    PowerSeries.coeff 0 x ≡ 1 [ZMOD 5] ∧ PowerSeries.coeff 1 x ≡ -6 [ZMOD 5] := by
  have hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) 5 := hA.pow (by norm_num) (by norm_num)
  have h := isOhtsukiSeries_hasAdicValue_of_isSurgeryDiagram_trefoilLeft hx oD hD hA huniq
  set ζ : ℂ := (A : ℂ) ^ 4
  have hc : aeval ζ (-(15 + 14 * (X - 1) + 6 * (X - 1) ^ 2 + (X - 1) ^ 3) : ℤ[X]) ∈
      Algebra.adjoin ℤ {ζ} := aeval_mem_adjoin_singleton ℤ ζ
  refine hasAdicValue_coeff_modEq_of_isPrimitiveRoot_five hζ hc ?_
  convert h using 1
  simp only [map_neg, map_add, map_mul, map_sub, map_pow, aeval_X, map_one, map_ofNat]
  push_cast
  ring

/-- Value: the opposite orientation.  Let `(M, o)` be obtained by surgery on the right-handed
trefoil with framing `1`, as the Poincaré homology sphere with the opposite orientation is, and
let `A` and `ζ = A⁴` be as before.  If `τ` has only one value on `(M, o)` at the level `5` for
`A`, then an Ohtsuki series of `(M, o)` converges at `q = ζ` to `1 + ζ⁴ (1 + ζ⁴) (1 - ζ²)`, the
value of the series (16.1) of Habiro's paper at `q = ζ⁻¹`. -/
theorem isOhtsukiSeries_hasAdicValue_of_isSurgeryDiagram_trefoilRight
    (hx : IsOhtsukiSeries M o x) (oD : Example.trefoilRight.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilRight oD (fun _ => 1) M o) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t) :
    HasAdicValue x ((A : ℂ) ^ 4)
      (1 + ((A : ℂ) ^ 4) ^ 4 * (1 + ((A : ℂ) ^ 4) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 2)) := by
  obtain ⟨t, ht, h⟩ := hx.2 5 1 A Nat.prime_five (by decide) one_ne_zero (by simpa using hA)
  rw [pow_one] at ht
  rwa [huniq _ _ ht (isValue_five_of_isSurgeryDiagram_trefoilRight oD hD hA)] at h

/-- Value: the opposite orientation.  Under the same hypotheses, the Ohtsuki series of a
manifold obtained by surgery on the right-handed trefoil with framing `1` begins with
`1 + 6 (q - 1)` modulo `5`: the sign of the coefficient of `q - 1` is that of the mirror
image. -/
theorem isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilRight (hx : IsOhtsukiSeries M o x)
    (oD : Example.trefoilRight.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilRight oD (fun _ => 1) M o) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t) :
    PowerSeries.coeff 0 x ≡ 1 [ZMOD 5] ∧ PowerSeries.coeff 1 x ≡ 6 [ZMOD 5] := by
  have hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) 5 := hA.pow (by norm_num) (by norm_num)
  have h := isOhtsukiSeries_hasAdicValue_of_isSurgeryDiagram_trefoilRight hx oD hD hA huniq
  set ζ : ℂ := (A : ℂ) ^ 4
  have hc : aeval ζ (-(26 + 80 * (X - 1) + 154 * (X - 1) ^ 2 + 202 * (X - 1) ^ 3 +
      183 * (X - 1) ^ 4 + 112 * (X - 1) ^ 5 + 44 * (X - 1) ^ 6 + 10 * (X - 1) ^ 7 +
      (X - 1) ^ 8) : ℤ[X]) ∈ Algebra.adjoin ℤ {ζ} := aeval_mem_adjoin_singleton ℤ ζ
  have h4 := hasAdicValue_coeff_modEq_of_isPrimitiveRoot_five (a := 1) (b := -4) hζ hc (by
    convert h using 1
    simp only [map_neg, map_add, map_mul, map_sub, map_pow, aeval_X, map_one, map_ofNat]
    push_cast
    ring)
  exact ⟨h4.1, h4.2.trans (by decide)⟩

/-- The Ohtsuki series tells the Poincaré homology sphere from its mirror image.  Let `(M, o)`
be obtained by surgery on the left-handed trefoil with framing `-1` and `(M', o')` by surgery on
the right-handed trefoil with framing `1`.  If `τ` has only one value on each of them at the
level `5` for some primitive twentieth root of unity `A`, then no power series is an Ohtsuki
series of both. -/
theorem isOhtsukiSeries_ne_of_isSurgeryDiagram_trefoil {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {x' : PowerSeries ℤ} (hx : IsOhtsukiSeries M o x)
    (hx' : IsOhtsukiSeries M' o' x') (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o)
    (oD' : Example.trefoilRight.Orientation)
    (hD' : IsSurgeryDiagram Example.trefoilRight oD' (fun _ => 1) M' o') {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t)
    (huniq' : ∀ s t : ℂ, IsValue 5 A M' o' s → IsValue 5 A M' o' t → s = t) : x ≠ x' := by
  rintro rfl
  have h1 := (isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilLeft hx oD hD hA huniq).2
  have h2 := (isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilRight hx' oD' hD' hA huniq').2
  exact absurd (h1.symm.trans h2) (by decide)

/-- Example: the Poincaré homology sphere, built, with nothing assumed.  There is an oriented
integral homology sphere `(M, o)` of which the standard diagram of the left-handed trefoil,
framed by `-1`, is a surgery diagram.  For a primitive twentieth root of unity `A` and
`ζ = A⁴`, the value `1 + ζ (1 + ζ) (1 - ζ³)` of the series (16.1) of Habiro's paper is a value
of `τ` of level `5` on `(M, o)`; and every Ohtsuki series of `(M, o)` converges to it at
`q = ζ` and begins with `1 - 6 (q - 1)` modulo `5`, unless `τ` has a second value of level `5`
for `A` on `(M, o)`.  That it has none is the invariance theorem of Reshetikhin and Turaev,
which is not proved here. -/
theorem exists_isIntegralHomologySphere_forall_isOhtsukiSeries_coeff :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        ∀ (A : ℂˣ) (ζ : ℂ), IsPrimitiveRoot (A : ℂ) 20 → (A : ℂ) ^ 4 = ζ →
          IsValue 5 A M o (1 + ζ * (1 + ζ) * (1 - ζ ^ 3)) ∧
            ∀ x : PowerSeries ℤ, IsOhtsukiSeries M o x →
              HasAdicValue x ζ (1 + ζ * (1 + ζ) * (1 - ζ ^ 3)) ∧
                  PowerSeries.coeff 0 x ≡ 1 [ZMOD 5] ∧ PowerSeries.coeff 1 x ≡ -6 [ZMOD 5] ∨
                ∃ t : ℂ, IsValue 5 A M o t ∧ t ≠ 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hD, hM⟩ := PoincareSphere.exists_isSurgeryDiagram_trefoilLeft
  refine ⟨M, i₁, i₂, i₃, o, hM, hD, ?_⟩
  rintro A _ hA rfl
  refine ⟨isValue_five_of_isSurgeryDiagram_trefoilLeft _ hD hA, fun x hx => ?_⟩
  by_cases h : ∀ t : ℂ, IsValue 5 A M o t →
      t = 1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)
  · have huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t :=
      fun s t hs ht => (h s hs).trans (h t ht).symm
    exact Or.inl ⟨isOhtsukiSeries_hasAdicValue_of_isSurgeryDiagram_trefoilLeft hx _ hD hA huniq,
      isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilLeft hx _ hD hA huniq⟩
  · obtain ⟨t, ht⟩ := not_forall.1 h
    exact Or.inr ⟨t, Classical.not_imp.1 ht⟩

/-- Example: the Taylor series of the series (16.1) of Habiro's paper on the built Poincaré
homology sphere, with nothing assumed.  There are an oriented integral homology sphere `(M, o)`,
with the standard diagram of the left-handed trefoil framed by `-1` as a surgery diagram, and a
power series `x = 1 - 6 (q - 1) + ⋯` with integer coefficients that has a limit at every root of
unity of odd prime power order and interpolates `τ` of `(M, o)` at the level `5`: for a
primitive twentieth root of unity `A` and `ζ = A⁴` it converges at `q = ζ` to
`1 + ζ (1 + ζ) (1 - ζ³)`, a value of `τ` of level `5` on `(M, o)` for `A`.  The series is the
Taylor series at `1` of the element `∑ₖ qᵏ (1 - qᵏ⁺¹) ⋯ (1 - q²ᵏ⁺¹) / (1 - q)` of the Habiro
ring. -/
theorem exists_isIntegralHomologySphere_interpolates_taylor :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (x : PowerSeries ℤ),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        PowerSeries.coeff 0 x = 1 ∧ PowerSeries.coeff 1 x = -6 ∧
        Interpolates (fun r A t => r = 5 → IsValue r A M o t) x ∧
        ∀ (A : ℂˣ) (ζ : ℂ), IsPrimitiveRoot (A : ℂ) 20 → (A : ℂ) ^ 4 = ζ →
          HasAdicValue x ζ (1 + ζ * (1 + ζ) * (1 - ζ ^ 3)) := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hD, hM⟩ := PoincareSphere.exists_isSurgeryDiagram_trefoilLeft
  have key : ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 20 → ∀ hζ : IsOfFinOrder ((A : ℂ) ^ 4),
      HabiroRingB.eval ((A : ℂ) ^ 4) hζ HabiroRingB.poincareSphereSeries =
        1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3) := fun A hA hζ =>
    HabiroRingB.eval_poincareSphereSeries_of_orderOf_eq_five hζ
      (hA.pow (by norm_num) (by norm_num) : IsPrimitiveRoot ((A : ℂ) ^ 4) 5).eq_orderOf.symm
  refine ⟨M, i₁, i₂, i₃, o,
    HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one HabiroRingB.poincareSphereSeries, hM, hD,
    HabiroRingB.coeff_zero_taylor_poincareSphereSeries,
    HabiroRingB.coeff_one_taylor_poincareSphereSeries, fun p e A hp hodd he hA => ?_, ?_⟩
  · obtain ⟨t, ⟨hζ, rfl⟩, ht⟩ :=
      interpolates_habiro HabiroRingB.poincareSphereSeries p e A hp hodd he hA
    refine ⟨_, fun h5 => ?_, ht⟩
    rw [h5] at hA ⊢
    rw [key A hA hζ]
    exact isValue_five_of_isSurgeryDiagram_trefoilLeft _ hD hA
  · rintro A _ hA rfl
    have hζ : IsOfFinOrder ((A : ℂ) ^ 4) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨5, by norm_num, (hA.pow (by norm_num) (by norm_num) :
        IsPrimitiveRoot ((A : ℂ) ^ 4) 5).pow_eq_one⟩
    rw [← key A hA hζ]
    exact fun n => HabiroRingB.eval_sub_sum_taylor_one hζ _ n

/-- Non-example, built.  Surgery on the left-handed trefoil with framing `0` gives a closed
oriented 3-manifold that is not an integral homology sphere: it has no Ohtsuki series. -/
theorem exists_isSurgery_forall_not_isOhtsukiSeries :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery (⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        ∀ x : PowerSeries ℤ, ¬IsOhtsukiSeries M o x := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hs, hiff⟩ :=
    Kirby.exists_isSurgery_isIntegralHomologySphere_iff ⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩
  refine ⟨M, i₁, i₂, i₃, o, hs, fun x hx => ?_⟩
  have h := hiff.1 hx.1
  simp at h

end Poincare

end WRT
