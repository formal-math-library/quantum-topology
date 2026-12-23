import Canon.RingTheory.MvPowerSeries.MultiIndex
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic

open Finset

/-- `(1,0) <_l (2,0)` and `(0,5) <_l (1,0)`
(the second fails for the colexicographic order). -/
theorem Finsupp.lex_test :
    toLex (Finsupp.single 0 1 : Fin 2 →₀ ℕ) < toLex (Finsupp.single 0 2) ∧
      toLex (Finsupp.single 1 5 : Fin 2 →₀ ℕ) < toLex (Finsupp.single 0 1) := by
  refine ⟨?_, ?_⟩ <;>
  · show Finsupp.Lex (· < ·) (· < ·) _ _
    rw [Finsupp.lex_def]
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simp⟩

/-- Test (corrected): the degree-`0` part of `A[[X_i | i ∈ K]]` is `A`, and for `A` local the
maximal ideal consists of the series whose constant term lies in the maximal ideal of `A`. -/
theorem MvPowerSeries.constantCoeff_C_and_maximalIdeal (K A : Type*) [CommRing A]
    [IsLocalRing A] :
    (∀ a : A, constantCoeff (C a : MvPowerSeries K A) = a) ∧
      IsLocalRing.maximalIdeal (MvPowerSeries K A) =
        (IsLocalRing.maximalIdeal A).comap constantCoeff := by
  refine ⟨fun a => constantCoeff_C a, ?_⟩
  ext φ
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_comap,
    isUnit_iff_constantCoeff]

/-- For a finite index set, `(n choose k)` is the product of `(nᵢ choose kᵢ)` over all indices. -/
theorem Finsupp.choose_eq_prod_univ {K : Type*} [Fintype K] (n k : K →₀ ℕ) :
    n.choose k = ∏ i, (n i).choose (k i) := by
  unfold Finsupp.choose
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    simp [Finsupp.notMem_support_iff.1 hi]

/-- `((2,3) choose (1,1)) = 2 · 3 = 6`. -/
theorem Finsupp.choose_two_three :
    (Finsupp.single 0 2 + Finsupp.single 1 3 : Fin 2 →₀ ℕ).choose
      (Finsupp.single 0 1 + Finsupp.single 1 1) = 6 := by
  rw [Finsupp.choose_eq_prod_univ, Fin.prod_univ_two]
  simp

/-- `(0 choose e(i)) = 0`: the coefficient vanishes when `k ≰ n`, even off the support of `n`. -/
theorem Finsupp.choose_zero_single {K : Type*} (i : K) :
    (0 : K →₀ ℕ).choose (Finsupp.single i 1) = 0 := by
  simp [Finsupp.choose]

/-- Degenerate case: any two power series are congruent modulo degree `0`. -/
theorem MvPowerSeries.modEqDegree_zero {σ R : Type*} [CommSemiring R]
    (f g : MvPowerSeries σ R) : MvPowerSeries.ModEqDegree 0 f g :=
  fun _ hn => absurd hn (Nat.not_lt_zero _)

/-- In finitely many indeterminates, `f ≡ g mod (degree m)` iff their truncations below total
degree `m` agree. -/
theorem MvPowerSeries.modEqDegree_iff_truncTotal {σ R : Type*} [Finite σ] [CommSemiring R]
    {m : ℕ} {f g : MvPowerSeries σ R} :
    MvPowerSeries.ModEqDegree m f g ↔ truncTotal m f = truncTotal m g := by
  constructor
  · intro h
    ext n
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with hn
    exacts [h n hn, rfl]
  · intro h n hn
    have := congrArg (MvPolynomial.coeff n) h
    rwa [coeff_truncTotal _ hn, coeff_truncTotal _ hn] at this

/-- `X₀ ≡ 0 mod (degree 1)` but not `mod (degree 2)`. -/
theorem MvPowerSeries.X_modEqDegree :
    MvPowerSeries.ModEqDegree 1 (X 0 : MvPowerSeries (Fin 2) ℤ) 0 ∧
      ¬ MvPowerSeries.ModEqDegree 2 (X 0 : MvPowerSeries (Fin 2) ℤ) 0 := by
  refine ⟨fun n hn => ?_, fun h => ?_⟩
  · rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hn
    subst hn
    simp
  · have := h (Finsupp.single 0 1) (by simp)
    simp [coeff_X] at this

/-- `v(p^r) = p` for a prime `p` and `r ≥ 1`. -/
theorem Nat.primePowerBase_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    Nat.primePowerBase (p ^ r) = p := by
  rw [Nat.primePowerBase, if_pos (hp.isPrimePow.pow hr), hp.pow_minFac hr]

/-- `v(4) = 2` and `v(6) = 1`. -/
theorem Nat.primePowerBase_four_six :
    Nat.primePowerBase 4 = 2 ∧ Nat.primePowerBase 6 = 1 := by
  refine ⟨by simpa using Nat.primePowerBase_prime_pow Nat.prime_two two_ne_zero, ?_⟩
  rw [Nat.primePowerBase, if_neg]
  rw [isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, -, hu⟩
  have h2 := hu 2 ⟨Nat.prime_two, by norm_num⟩
  have h3 := hu 3 ⟨Nat.prime_three, by norm_num⟩
  omega

/-- Degenerate case: `v(1) = 1`. -/
theorem Nat.primePowerBase_one : Nat.primePowerBase 1 = 1 := by
  rw [Nat.primePowerBase, if_neg not_isPrimePow_one]

/-- On an axis, `v(a e(i)) = v(a)`. -/
theorem Finsupp.primePowerBase_single {K : Type*} (i : K) {a : ℕ} (ha : a ≠ 0) :
    Finsupp.primePowerBase (Finsupp.single i a) = Nat.primePowerBase a := by
  rw [Finsupp.primePowerBase, Finsupp.support_single i ha, card_singleton, if_pos rfl,
    Finsupp.degree_single]

/-- The support of `(1,1)` is `{0, 1}`. -/
theorem Finsupp.support_one_one :
    (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ).support = {0, 1} := by
  ext i
  fin_cases i <;> simp

/-- `v((1,1)) = 1`, although `|(1,1)| = 2` is prime. -/
theorem Finsupp.primePowerBase_one_one :
    Finsupp.primePowerBase (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) = 1 := by
  rw [Finsupp.primePowerBase, Finsupp.support_one_one, if_neg]
  decide

/-- Degenerate case: `v(0) = 1`. -/
theorem Finsupp.primePowerBase_zero {K : Type*} :
    Finsupp.primePowerBase (0 : K →₀ ℕ) = 1 := by
  simp [Finsupp.primePowerBase]

/-- Every choice has `A_{2,1} = 1`, since `2 A_{2,1} = v(2) = 2`. -/
theorem Nat.BinomialBezout.coeff_two_one (A : Nat.BinomialBezout) : A.coeff 2 1 = 1 := by
  have h := A.sum_eq 2 le_rfl
  have h2 : Nat.primePowerBase 2 = 2 := by
    simpa using Nat.primePowerBase_prime_pow Nat.prime_two one_ne_zero
  have hI : Ioo 0 2 = {1} := by
    ext x
    simp only [mem_Ioo, mem_singleton]
    omega
  rw [hI, sum_singleton, h2, Nat.choose_one_right] at h
  push_cast at h
  omega

/-- Every choice has `A_{3,1} + A_{3,2} = 1`, since `3 A_{3,1} + 3 A_{3,2} = v(3) = 3`. -/
theorem Nat.BinomialBezout.coeff_three (A : Nat.BinomialBezout) :
    A.coeff 3 1 + A.coeff 3 2 = 1 := by
  have h := A.sum_eq 3 (by norm_num)
  have h3 : Nat.primePowerBase 3 = 3 := by
    simpa using Nat.primePowerBase_prime_pow Nat.prime_three one_ne_zero
  have hI : Ioo 0 3 = {1, 2} := by
    ext x
    simp only [mem_Ioo, mem_insert, mem_singleton]
    omega
  rw [hI, sum_pair (by norm_num), h3] at h
  simp only [Nat.choose_one_right, show Nat.choose 3 2 = 3 by decide] at h
  push_cast at h
  omega

/-- An admissible choice of the `A_{n,k}` exists: by Bézout, since the greatest common divisor of
the `(n choose k)`, `0 < k < n`, is `v(n)` for `n ≥ 2`. -/
theorem Nat.BinomialBezout.nonempty : Nonempty Nat.BinomialBezout := by
  have key : ∀ n, 2 ≤ n → ∃ g : ℕ → ℤ,
      ∑ k ∈ Ioo 0 n, g k * (n.choose k : ℤ) = (Nat.primePowerBase n : ℤ) := by
    intro n hn
    have cast_gcd : ∀ s : Finset ℕ,
        s.gcd (fun k => (n.choose k : ℤ)) = ((s.gcd n.choose : ℕ) : ℤ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.gcd_insert, ih, ← Int.coe_gcd, Int.gcd_natCast_natCast, gcd_eq_nat_gcd]
    have hI : Ioo 0 n = Icc 1 (n - 1) := by
      ext k
      simp only [mem_Ioo, mem_Icc]
      omega
    have hv : (Icc 1 (n - 1)).gcd n.choose = Nat.primePowerBase n := by
      unfold Nat.primePowerBase
      split_ifs with h
      · exact Choose.gcd_choose_eq_minFac_of_isPrimePow h
      · exact Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) h
    obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (Ioo 0 n) (fun k => (n.choose k : ℤ))
    refine ⟨g, ?_⟩
    rw [← hv, ← cast_gcd, ← hI, hg]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  choose g hg using key
  exact ⟨⟨fun n => if h : 2 ≤ n then g n h else 0, fun n hn => by
    simp only [dif_pos hn]
    exact hg n hn⟩⟩

/-- Off the axes, the least index governs: `A((1,1), e(0)) = 1` and `A((1,1), e(1)) = 0`. -/
theorem Finsupp.binomialBezoutCoeff_one_one (A : Nat.BinomialBezout) :
    Finsupp.binomialBezoutCoeff A (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ)
        (Finsupp.single 0 1) = 1 ∧
      Finsupp.binomialBezoutCoeff A (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ)
        (Finsupp.single 1 1) = 0 := by
  have h0 : (0 : Fin 2) ∈ (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ).support := by
    rw [Finsupp.support_one_one]; simp
  have hmin : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ).support.min' ⟨0, h0⟩ = 0 :=
    le_antisymm (Finset.min'_le _ _ h0) (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  rw [Finsupp.binomialBezoutCoeff, Finsupp.binomialBezoutCoeff, dif_pos ⟨0, h0⟩]
  simp [hmin, Finsupp.single_eq_single_iff]

/-- On an axis, `A(a e(j), b e(j)) = A_{a,b}`. -/
theorem Finsupp.binomialBezoutCoeff_single (A : Nat.BinomialBezout) {K : Type*} [LinearOrder K]
    (j : K) {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    Finsupp.binomialBezoutCoeff A (Finsupp.single j a) (Finsupp.single j b) = A.coeff a b := by
  have hj : j ∈ (Finsupp.single j a).support := by simp [ha]
  have hmin : (Finsupp.single j a).support.min' ⟨j, hj⟩ = j :=
    le_antisymm (Finset.min'_le _ _ hj) (Finset.le_min' _ _ _ fun y hy => by
      rw [Finsupp.support_single j ha, mem_singleton] at hy
      exact hy ▸ le_rfl)
  rw [Finsupp.binomialBezoutCoeff, dif_pos ⟨j, hj⟩]
  simp [hmin]

/-- (11.3.6) for `n = (1,1)`: `∑_{0<k<n} A(n,k) (n choose k) = v(n)`, the sum running over
`k = e(0), e(1)`. -/
theorem Finsupp.binomialBezoutCoeff_sum_one_one (A : Nat.BinomialBezout) :
    Finsupp.binomialBezoutCoeff A (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ)
          (Finsupp.single 0 1) *
        ((Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ).choose (Finsupp.single 0 1) : ℤ) +
      Finsupp.binomialBezoutCoeff A (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ)
          (Finsupp.single 1 1) *
        ((Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ).choose (Finsupp.single 1 1) : ℤ) =
      (Finsupp.primePowerBase (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) : ℤ) := by
  obtain ⟨h0, h1⟩ := Finsupp.binomialBezoutCoeff_one_one A
  rw [h0, h1, Finsupp.primePowerBase_one_one, Finsupp.choose_eq_prod_univ, Fin.prod_univ_two]
  simp

/-- A closed inhabitant of `Nat.BinomialBezout`: a choice of Hazewinkel's integers `A_{n,k}` with
`∑_{0<k<n} A_{n,k} (n choose k) = v(n)` for every `n ≥ 2`, obtained from the Bézout existence
theorem `Nat.BinomialBezout.nonempty`. It is a genuine choice, not a degenerate one: every
inhabitant has `A_{2,1} = 1` and `A_{3,1} + A_{3,2} = 1` (`Nat.binomialBezout_prepWitness_coeff`).
Catalogue: ht-con-the-coefficients-a-n-k-with-sum-k-a-n-k-n-choose-k-v-n. -/
noncomputable def Nat.binomialBezout_prepWitness : Nat.BinomialBezout :=
  Classical.choice Nat.BinomialBezout.nonempty

/-- The witness satisfies the source's identities for `n = 2, 3`: `A_{2,1} = 1` and
`A_{3,1} + A_{3,2} = 1`, and its Bézout sum at `n = 4` is `v(4) = 2`. -/
theorem Nat.binomialBezout_prepWitness_coeff :
    Nat.binomialBezout_prepWitness.coeff 2 1 = 1 ∧
      Nat.binomialBezout_prepWitness.coeff 3 1 + Nat.binomialBezout_prepWitness.coeff 3 2 = 1 ∧
      ∑ k ∈ Ioo 0 4, Nat.binomialBezout_prepWitness.coeff 4 k * ((Nat.choose 4 k : ℕ) : ℤ) =
        2 := by
  refine ⟨Nat.BinomialBezout.coeff_two_one _, Nat.BinomialBezout.coeff_three _, ?_⟩
  rw [Nat.binomialBezout_prepWitness.sum_eq 4 (by norm_num)]
  have h4 : Nat.primePowerBase 4 = 2 := Nat.primePowerBase_four_six.1
  rw [h4]
  norm_num

/-- `v(4 e(0)) = 2` in `I_2`: `4 e(0) = 2^2 e(0)` is a prime power with exponent `r = 2` on an
axis. Catches a `v(n)` that only recognises `n = p e(i)` (exponent `1`), which gives `1` here
while agreeing on `0`, on `(1,1)` and on `p e(i)`.
Catalogue: ht-def-v-n-for-a-multi-index-n. -/
theorem Finsupp.primePowerBase_four_e0 :
    Finsupp.primePowerBase (Finsupp.single 0 4 : Fin 2 →₀ ℕ) = 2 := by
  rw [Finsupp.primePowerBase_single 0 (by norm_num)]
  exact Nat.primePowerBase_four_six.1

namespace Finsupp

/-- Agreement (Hazewinkel (16.4.5)): Mathlib's `Finsupp.Lex` order on `I_m`, read through
`toLex`, is the source's `n <_l k`: at the first index `j` where `n` and `k` differ, `n_j < k_j`
(the source's index `1` is `0 : Fin m`).
Catalogue: ht-def-lexicographic-order. -/
theorem lex_agreement {m : ℕ} (n k : Fin m →₀ ℕ) :
    (Finsupp.Lex (· < ·) (· < ·) n k ↔ ∃ j : Fin m, (∀ i < j, n i = k i) ∧ n j < k j) ∧
      (toLex n < toLex k ↔ Finsupp.Lex (· < ·) (· < ·) n k) := by
  refine ⟨by rw [Finsupp.lex_def], ?_⟩
  rw [Finsupp.Lex.lt_iff, Finsupp.lex_def]
  rfl

/-- Agreement (Hazewinkel (A.1.1)): a multi-index indexed by `K` is a `Finsupp K ℕ`, and
`Finsupp.degree`, the order, the sum and the zero of Mathlib are the source's `|n|`, `≤`, `+` and
`0`; the source's strict order (`n ≤ k` and `|n| < |k|`) is Mathlib's `<`, and `n > k` iff
`n = k + l` for a multi-index `l ≠ 0`.
Catalogue: ht-def-multi-index. -/
theorem multiIndex_agreement {K : Type*} (n k : Finsupp K ℕ) :
    Finsupp.degree n = ∑ i ∈ n.support, n i ∧ (n ≤ k ↔ ∀ i, n i ≤ k i) ∧
      (∀ i, (n + k) i = n i + k i) ∧ (∀ i, (0 : Finsupp K ℕ) i = 0) ∧
      (n < k ↔ n ≤ k ∧ Finsupp.degree n < Finsupp.degree k) ∧
      (k < n ↔ ∃ l : Finsupp K ℕ, l ≠ 0 ∧ n = k + l) := by
  refine ⟨Finsupp.degree_apply n, Finsupp.le_def, Finsupp.add_apply n k,
    fun _ => Finsupp.zero_apply,
    ⟨fun h => ?_, fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (by rintro rfl; exact lt_irrefl _ h2)⟩,
    ⟨fun h => ?_, fun ⟨l, hl, hn⟩ => ?_⟩⟩
  · refine ⟨h.le, ?_⟩
    obtain ⟨l, rfl⟩ := exists_add_of_le h.le
    have hl : l ≠ 0 := by rintro rfl; simp at h
    have := (Finsupp.degree_eq_zero_iff l).not.mpr hl
    rw [map_add]
    omega
  · obtain ⟨l, rfl⟩ := exists_add_of_le h.le
    exact ⟨l, by rintro rfl; simp at h, rfl⟩
  · subst hn
    exact lt_of_le_of_ne le_self_add (fun h => hl (by simpa using h))

end Finsupp

namespace MvPowerSeries

/-- Agreement (Hazewinkel I.1.2): `MvPolynomial X A` is `A[X]`, every polynomial being
the finite sum of its monomials; `MvPowerSeries X A` is `A[[X]]`, every family of coefficients
indexed by the multi-indices being a series, with polynomials included coefficientwise;
`PowerSeries A` is the case of one indeterminate; `Matrix (Fin n) (Fin m) A` is the `n × m`
arrays over `A`; `Units A` consists of the invertible elements; `FractionRing` of a domain is its
quotient field.
Catalogue: ht-not-standard-ring-and-algebra-notation. -/
theorem standardNotation_agreement (X A : Type*) [CommRing A] :
    (∀ p : MvPolynomial X A,
        p = ∑ n ∈ p.support, MvPolynomial.monomial n (MvPolynomial.coeff n p)) ∧
      (∀ c : (X →₀ ℕ) → A, ∃ φ : MvPowerSeries X A, ∀ n, coeff n φ = c n) ∧
      (∀ (p : MvPolynomial X A) (n : X →₀ ℕ),
        coeff n (p : MvPowerSeries X A) = MvPolynomial.coeff n p) ∧
      PowerSeries A = MvPowerSeries Unit A ∧
      (∀ n m : ℕ, Matrix (Fin n) (Fin m) A = (Fin n → Fin m → A)) ∧
      (∀ a : A, IsUnit a ↔ ∃ b, a * b = 1) ∧
      (∀ a : Units A, (a : A) * ↑a⁻¹ = 1) ∧
      (∀ (B : Type) [CommRing B] [IsDomain B], IsFractionRing B (FractionRing B)) :=
  ⟨MvPolynomial.as_sum, fun c => ⟨c, fun n => coeff_apply c n⟩,
    fun p n => by rw [MvPolynomial.coeff_coe], rfl, fun _ _ => rfl,
    fun _ => isUnit_iff_exists_inv, fun a => a.mul_inv, fun _ _ _ => inferInstance⟩

end MvPowerSeries
