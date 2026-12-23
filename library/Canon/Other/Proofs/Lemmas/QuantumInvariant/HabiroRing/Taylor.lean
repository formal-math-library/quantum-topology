import Canon.Other.Proofs.Lemmas.NumberTheory.PrimeDivisibility
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing
import Canon.Other.Proofs.QuantumInvariant.PAdicEvaluation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Habiro ring and p-adic values of its expansion at `q = 1`

An element of the Habiro ring converges p-adically, through its expansion at `q = 1`, to its value
at any `p ^ e`-th root of unity; a series is determined by its p-adic values at the primitive
`p`-th roots of unity for odd primes `p`.
-/

open Polynomial Finset

namespace Canon

namespace HabiroRing

/-- Habiro's commutative square at a root of unity of prime power order: the expansion at `1`
converges p-adically to the value. -/
theorem hasPAdicValueAt_taylorOne (f : HabiroRing ℤ) {A : Type*} [CommRing A] {p e : ℕ}
    (hp : p.Prime) {ζ : A} (h : ζ ^ p ^ e = 1) (hζ : IsOfFinOrder ζ) :
    HasPAdicValueAt (taylorOne f) p ζ (eval ζ hζ f) := by
  intro k
  refine ⟨p ^ e * k, fun N hN => ?_⟩
  let n := max N (orderOf ζ) + 1
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (proj n f)
  let T := taylor 1 P
  have hd : X ^ N ∣ T - ∑ i ∈ range N, monomial i (T.coeff i) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_monomial, Finset.sum_ite_eq', mem_range.2 hd]
  obtain ⟨U, hU⟩ := hd
  obtain ⟨w, hw, hwe⟩ := exists_mem_adjoin_sub_one_pow_eq hp h
  have hmem : ∀ Q : ℤ[X], aeval (ζ - 1) Q ∈ Algebra.adjoin ℤ ({ζ} : Set A) := by
    intro Q
    have hle : Algebra.adjoin ℤ ({ζ - 1} : Set A) ≤ Algebra.adjoin ℤ ({ζ} : Set A) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2
        (sub_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) (one_mem _)))
    exact hle (aeval_mem_adjoin_singleton ℤ _)
  refine ⟨w ^ k * ((ζ - 1) ^ (N - p ^ e * k) * aeval (ζ - 1) U), ?_, ?_⟩
  · exact mul_mem (pow_mem hw k)
      (mul_mem (pow_mem (sub_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) (one_mem _)) _) (hmem U))
  · have hT : aeval (ζ - 1) T = aeval ζ P := by
      simp [T, taylor_apply, aeval_comp]
    have hE := congrArg (aeval (ζ - 1)) hU
    rw [map_sub, map_sum, map_mul, map_pow, aeval_X, hT] at hE
    rw [eval_eq_aeval hζ f (show orderOf ζ ≤ n by omega) hP.symm, ← mul_assoc, ← mul_assoc,
      ← mul_pow, ← hwe, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hN, ← hE]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_taylorOne f (show i < n by have := mem_range.1 hi; omega) hP.symm, aeval_monomial]
    simp [T]

end HabiroRing

/-- A p-adic value at a root of unity is unique. -/
theorem HasPAdicValueAt.unique {K : Type*} [Field K] [CharZero K] {s : PowerSeries ℤ} {p : ℕ}
    (hp : 1 < p) {ζ x y : K} (hζ : IsIntegral ℤ ζ) (hx : HasPAdicValueAt s p ζ x)
    (hy : HasPAdicValueAt s p ζ y) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_forall_isIntegral_pow_mul hp fun k => ?_)
  obtain ⟨N, hN⟩ := hx k
  obtain ⟨N', hN'⟩ := hy k
  obtain ⟨w, hw, hwe⟩ := hN (max N N') (le_max_left _ _)
  obtain ⟨w', hw', hwe'⟩ := hN' (max N N') (le_max_right _ _)
  exact ⟨w - w', IsIntegral.of_mem_of_fg _ hζ.fg_adjoin_singleton _ (sub_mem hw hw'),
    by linear_combination hwe - hwe'⟩

/-- Habiro's Lemma 12.7: two integral series with a common p-adic value at a primitive `p`-th
root of unity for every odd prime `p` are equal. -/
theorem eq_of_hasPAdicValueAt {s t : PowerSeries ℤ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∃ x, HasPAdicValueAt s p ζ x ∧ HasPAdicValueAt t p ζ x) : s = t := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hne
    let d : ℕ → ℤ := fun i => PowerSeries.coeff i s - PowerSeries.coeff i t
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes ((d n).natAbs + 3)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hζi : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
    obtain ⟨x, hs, ht⟩ := h p hp (by omega) ζ hζ
    obtain ⟨N, hN⟩ := hs (n + 1)
    obtain ⟨N', hN'⟩ := ht (n + 1)
    let M := max (max N N') (n + 1)
    obtain ⟨w, hw, hwe⟩ := hN M (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨w', hw', hwe'⟩ := hN' M (le_trans (le_max_right _ _) (le_max_left _ _))
    have hsum : ∑ i ∈ range M, (d i : ℂ) * (ζ - 1) ^ i = (p : ℂ) ^ (n + 1) * (w' - w) := by
      simp only [d, Int.cast_sub, sub_mul, sum_sub_distrib]
      linear_combination hwe' - hwe
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (n + 1)) (le_max_right _ _),
      ← range_eq_Ico, sum_range_succ, sum_eq_zero fun i hi => by
        simp [d, ih i (mem_range.1 hi)], zero_add, sum_Ico_eq_sum_range] at hsum
    let u : ℂ := ∑ i ∈ range p, -∑ j ∈ range i, ζ ^ j
    have hu : (p : ℂ) = (ζ - 1) * u := by
      have e : ∀ i, (ζ - 1) * -∑ j ∈ range i, ζ ^ j = 1 - ζ ^ i := fun i => by
        rw [mul_neg, mul_geom_sum, neg_sub]
      simp only [u]
      rw [mul_sum, sum_congr rfl fun i _ => e i, sum_sub_distrib, hζ.geom_sum_eq_zero hp.one_lt]
      simp
    have hne1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
    have hi : IsIntegral ℤ (ζ - 1) := hζi.sub isIntegral_one
    let v : ℂ := u ^ (n + 1) * (w' - w) -
      ∑ i ∈ range (M - (n + 1)), (d (n + 1 + i) : ℂ) * (ζ - 1) ^ i
    have hv : IsIntegral ℤ v := by
      refine ((IsIntegral.pow ?_ _).mul ?_).sub (IsIntegral.sum _ fun i _ => ?_)
      · exact IsIntegral.sum _ fun i _ => (IsIntegral.sum _ fun j _ => hζi.pow j).neg
      · exact IsIntegral.of_mem_of_fg _ hζi.fg_adjoin_singleton _ (sub_mem hw' hw)
      · exact (isIntegral_algebraMap (R := ℤ) (x := d (n + 1 + i))).mul (hi.pow i)
    have hdv : (d n : ℂ) = (ζ - 1) * v := by
      refine mul_right_cancel₀ (pow_ne_zero n hne1) ?_
      have e : ∑ i ∈ range (M - (n + 1)), (d (n + 1 + i) : ℂ) * (ζ - 1) ^ (n + 1 + i) =
          (ζ - 1) ^ (n + 1) *
            ∑ i ∈ range (M - (n + 1)), (d (n + 1 + i) : ℂ) * (ζ - 1) ^ i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [e, hu, mul_pow] at hsum
      simp only [v]
      linear_combination hsum
    have hdvd := Int.natCast_dvd.1 (prime_dvd_of_intCast_eq_sub_one_mul hp hζ hv hdv)
    have : p ≤ (d n).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 hne)) hdvd
    omega

end Canon
