/-
Subspaces of a finite extension of `k(h)` modulo the multiples of `h`.
-/
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite quotients in extensions of finite degree

Let the field `K` have finite degree over `k(h)`, and let `O` be a subspace of `K` over `k` with
`h O` contained in `O`.  Elements of `O` that are independent modulo `h O` over `k` are independent
over `k(h)`, so `O / h O` has finite dimension over `k`.

## Main result

* `Published3.finiteDimensional_quotient_mul`: the dimension of `O / h O` is finite.
-/

namespace Published3

open Polynomial Submodule
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {h : K} {O : Submodule k K}

theorem aeval_mul_mem (hO : ∀ a ∈ O, h * a ∈ O) (p : k[X]) {a : K} (ha : a ∈ O) :
    aeval h p * a ∈ O := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
    refine O.smul_mem c ?_
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [pow_succ', mul_assoc]; exact hO _ ih

/-- Elements of `O` that are independent modulo `h O` satisfy no relation with coefficients in
`k[h]`. -/
theorem eq_zero_of_sum_aeval_mul_eq_zero (h0 : h ≠ 0) (hO : ∀ a ∈ O, h * a ∈ O) {ι : Type*}
    [Fintype ι] {v : ι → O}
    (hv : LinearIndependent k fun i =>
      ((O.map (LinearMap.mulLeft k h)).submoduleOf O).mkQ (v i))
    {p : ι → k[X]} (hp : ∑ i, aeval h (p i) * (v i : K) = 0) : p = 0 := by
  suffices H : ∀ n i, X ^ n ∣ p i from funext fun i => Polynomial.ext fun n =>
    X_pow_dvd_iff.1 (H (n + 1) i) n n.lt_succ_self
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    choose q hq using ih
    have h1 : ∑ i, aeval h (q i) * (v i : K) = 0 := by
      refine (mul_eq_zero.1 (?_ : h ^ n * _ = 0)).resolve_left (pow_ne_zero n h0)
      rw [Finset.mul_sum, ← hp]
      exact Finset.sum_congr rfl fun i _ => by rw [hq i, map_mul, map_pow, aeval_X, mul_assoc]
    have h2 : ∑ i, (q i).coeff 0 •
        ((O.map (LinearMap.mulLeft k h)).submoduleOf O).mkQ (v i) = 0 := by
      simp only [← map_smul, ← map_sum]
      refine (Quotient.mk_eq_zero _).2 ⟨-∑ i, aeval h (divX (q i)) * (v i : K),
        neg_mem (sum_mem fun i _ => aeval_mul_mem hO _ (v i).2), ?_⟩
      rw [LinearMap.mulLeft_apply, mul_neg, neg_eq_iff_add_eq_zero, Finset.mul_sum, ← h1,
        coe_subtype, Submodule.coe_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [coe_smul, Algebra.smul_def, map_add, map_mul, aeval_X, aeval_C]
      ring
    intro i
    rw [hq i, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 (Fintype.linearIndependent_iff.1 hv _ h2 i))

/-- If `K` has finite degree over `k(h)` and `O` is a subspace of `K` with `h O ⊆ O`, then `O / h O`
has finite dimension over `k`. -/
theorem finiteDimensional_quotient_mul [FiniteDimensional k⟮h⟯ K] (h0 : h ≠ 0)
    (hO : ∀ a ∈ O, h * a ∈ O) :
    FiniteDimensional k (O ⧸ (O.map (LinearMap.mulLeft k h)).submoduleOf O) := by
  refine Module.rank_lt_aleph0_iff.1
    ((rank_le (n := Module.finrank k⟮h⟯ K) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  choose v hv using fun i : s => mkQ_surjective _ i.1
  have h1 : LinearIndependent k⟮h⟯ fun i : s => (v i : K) := by
    rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {h}) k⟮h⟯,
      Fintype.linearIndependent_iff]
    intro g hg
    choose p hp using fun i => (Algebra.adjoin_singleton_eq_range_aeval k h).le (g i).2
    have hp0 := eq_zero_of_sum_aeval_mul_eq_zero h0 hO (v := v) (p := p)
      (by simpa only [hv] using hs)
      (by rw [← hg]; exact Finset.sum_congr rfl fun i _ => congrArg (· * (v i : K)) (hp i))
    exact fun i => Subtype.ext ((hp i).symm.trans (by simp [hp0]))
  simpa using h1.fintype_card_le_finrank

end Published3
