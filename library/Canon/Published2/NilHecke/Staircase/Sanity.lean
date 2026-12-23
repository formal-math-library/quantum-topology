import Canon.Lemmas.Links2.NilHecke.ArtinBasis
import Canon.Lemmas.Links2.NilHecke.PolynomialDifferential
import Canon.Published2.NilHecke.Staircase

/-!
# Tests for the staircase monomials

There are `n!` staircase monomials in `n` variables, for `n = 2` the monomials `1` and `x₀`.  The
differential of the module `P_n⁺` preserves the polynomials which they span.
-/

namespace Published2.NilHecke.StaircaseSanity

open MvPolynomial

/-- Example. In two variables the staircase monomials are `1` and `x₀`. -/
theorem staircase_two : staircase 2 = {0, Finsupp.single 0 1} := by
  ext b
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 : b 0 ≤ 1 := h 0
    have h1 : b 1 = 0 := Nat.le_zero.1 (h 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with h | h
    · exact .inl (Finsupp.ext fun t => by fin_cases t <;> simp [h, h1])
    · exact .inr (Finsupp.ext fun t => by fin_cases t <;> simp [h, h1])
  · rintro (rfl | rfl) t
    · simp
    · fin_cases t <;> simp

/-- Property. There are `n!` staircase monomials in `n` variables. -/
theorem ncard_staircase_eq (n : ℕ) : (staircase n).ncard = n.factorial :=
  ncard_staircase n

/-- Agreement. The span of the staircase monomials is Mathlib's module of the polynomials all of
whose monomials are staircase monomials. -/
theorem staircaseSpan_eq_restrictSupport (k : Type*) [CommSemiring k] (n : ℕ) :
    staircaseSpan k n = restrictSupport k (staircase n) :=
  (restrictSupport_eq_span k (staircase n)).symm

/-- Example. The variable `x₀` lies in the span for two variables, `x₁` does not. -/
theorem X_mem_staircaseSpan_two :
    (X 0 : MvPolynomial (Fin 2) ℚ) ∈ staircaseSpan ℚ 2 ∧
      (X 1 : MvPolynomial (Fin 2) ℚ) ∉ staircaseSpan ℚ 2 := by
  rw [staircaseSpan_eq_restrictSupport, staircase_two, mem_restrictSupport_iff,
    mem_restrictSupport_iff, support_X, support_X, Finset.coe_singleton, Finset.coe_singleton,
    Set.singleton_subset_iff, Set.singleton_subset_iff]
  refine ⟨.inr rfl, ?_⟩
  rintro (h | h)
  · simpa using DFunLike.congr_fun h 1
  · simpa using DFunLike.congr_fun h 1

/-- Property. Over a field the span has dimension `n!`. -/
theorem finrank_staircaseSpan (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (staircaseSpan k n) = n.factorial := by
  rw [staircaseSpan_eq_restrictSupport, ← ncard_staircase n, ← Nat.card_coe_set_eq]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport k (staircase n))

/-- Property. The differential of the module `P_n⁺` preserves the span. -/
theorem balancedDifferential_mem_staircaseSpan {k : Type*} [CommRing k] {n : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f ∈ staircaseSpan k n) :
    balancedDifferential k n f ∈ staircaseSpan k n := by
  refine Submodule.span_induction ?_ (by simp)
    (fun f g _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun r f _ hf => by rw [map_smul]; exact Submodule.smul_mem _ r hf) hf
  rintro _ ⟨b, hb, rfl⟩
  have h : balancedDifferential k n (monomial b 1) =
      ∑ i : Fin n, (b i + i + 1 - n : k) • monomial (b + Finsupp.single i 1) 1 := by
    rw [balancedDifferential, ← mul_one (monomial b 1), twistedDifferential_mul,
      twistedDifferential_one, derivation_monomial_of_sq squareDerivation_X, mul_one,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_one (X i), ← monomial_add_single, ← Nat.cast_smul_eq_nsmul k, ← add_smul]
    ring_nf
  show balancedDifferential k n (monomial b 1) ∈ _
  rw [h]
  refine sum_mem fun i _ => ?_
  rcases (hb i).lt_or_eq with hi | hi
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun t => ?_, rfl⟩)
    rcases eq_or_ne t i with rfl | ht
    · simpa using hi
    · simpa [Finsupp.single_eq_of_ne ht] using hb t
  · have hn : (b i + i + 1 : k) = n := by
      rw [hi]
      have : n - (i + 1) + i + 1 = n := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → k) this
    rw [hn, sub_self, zero_smul]
    exact zero_mem _

end Published2.NilHecke.StaircaseSanity
