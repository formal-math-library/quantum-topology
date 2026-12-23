/-
Tests for the divisors of a function field of one variable.
-/
import Canon.Lemmas.Links3.FunctionField.RationalDivisor
import Canon.Published3.FunctionField.Divisor
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Divisors of function fields: tests

Over the complex numbers the places have degree one and the principal divisors degree zero. Over the
real numbers the polynomial `X² + 1` has one zero, of degree two, and the principal divisors of
rational functions still have degree zero. Multiplication by an element shifts the local lattices by
its divisor, and the elements in all the lattices of `n` times infinity are the polynomials of
degree at most `n`.
-/

namespace Published3.FunctionField

open AlgebraicSet IsDedekindDomain Polynomial

/-- In a function field of one variable over the complex numbers, the coefficients of the divisor
of an element are its orders, the places have degree one and principal divisors have degree zero. -/
theorem divisor_complex {K : Type} [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K]
    (hK : Algebra.trdeg ℂ K = 1) (f : K) :
    (∀ x : Place ℂ K, placeDegree x = 1 ∧ principalDivisor f x = x.ord f) ∧
      degree (principalDivisor f : Place ℂ K →₀ ℤ) = 0 := by
  have : CurveField.IsCurveField ℂ K := ⟨hK⟩
  exact ⟨fun x => ⟨placeDegree_eq_one x, principalDivisor_apply f x⟩, degree_principalDivisor f⟩

/-- Over the real numbers, `X² + 1` has a simple zero at a place of degree two, and a double pole at
infinity, of degree one. -/
theorem divisor_X_sq_add_one : ∃ x : Place ℝ (RatFunc ℝ),
    placeDegree x = 2 ∧ placeDegree (placeInfty ℝ) = 1 ∧ degree (Finsupp.single x 1) = 2 ∧
      principalDivisor (RatFunc.X ^ 2 + 1 : RatFunc ℝ) =
        Finsupp.single x 1 - Finsupp.single (placeInfty ℝ) 2 := by
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hirr : Irreducible (X ^ 2 + 1 : ℝ[X]) := by
    refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_
    refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
    have h : r ^ 2 + 1 = 0 := by simpa using (mem_roots'.1 hr).2
    nlinarith [sq_nonneg r]
  let u : HeightOneSpectrum ℝ[X] := ⟨Ideal.span {X ^ 2 + 1},
    (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime, by simpa using hirr.ne_zero⟩
  have hu : placeDegree (placeOfPrime u) = 2 := (placeDegree_placeOfPrime u rfl).trans hdeg
  refine ⟨placeOfPrime u, hu, placeDegree_placeInfty, ?_, ?_⟩
  · rw [degree_single, hu]
    norm_num
  · have h := principalDivisor_irreducible u rfl
    rw [hdeg] at h
    simpa using h

/-- Over the real numbers, the divisor of a rational function has degree zero. -/
theorem degree_principalDivisor_real (f : RatFunc ℝ) :
    degree (principalDivisor f : Place ℝ (RatFunc ℝ) →₀ ℤ) = 0 :=
  degree_principalDivisor_ratFunc f

/-- The variable has a simple zero at the origin and a simple pole at infinity. -/
theorem principalDivisor_X : principalDivisor (RatFunc.X : RatFunc ℝ) =
    Finsupp.single (placeAt (0 : ℝ)) 1 - Finsupp.single (placeInfty ℝ) 1 := by
  have h := principalDivisor_irreducible (idealXSubC (0 : ℝ)) rfl
  rw [natDegree_X_sub_C, Polynomial.C_0, sub_zero, RatFunc.algebraMap_X] at h
  exact h

/-- The lattices of the divisor zero are the valuation rings. -/
theorem mem_divisorLattice_zero (x : Place ℝ (RatFunc ℝ)) (f : RatFunc ℝ) :
    f ∈ divisorLattice 0 x ↔ f ∈ x.ring := by
  rw [mem_divisorLattice, ← x.ord_nonneg_iff, Finsupp.zero_apply, neg_zero, or_iff_right_of_imp]
  rintro rfl
  exact (Place.ord_zero x).ge

/-- Multiplication by a rational function shifts the local lattices by its divisor. -/
theorem mul_mem_divisorLattice_iff (D : Place ℝ (RatFunc ℝ) →₀ ℤ) (x : Place ℝ (RatFunc ℝ))
    {f : RatFunc ℝ} (hf : f ≠ 0) (g : RatFunc ℝ) :
    f * g ∈ divisorLattice D x ↔ g ∈ divisorLattice (D + principalDivisor f) x := by
  rw [mem_divisorLattice, mem_divisorLattice, mul_eq_zero, or_iff_right hf, Finsupp.add_apply,
    principalDivisor_ratFunc_apply]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [x.ord_mul hf hg, or_iff_right hg, or_iff_right hg]
    omega

/-- The rational functions in all the lattices of `n` times infinity are the polynomials of degree
at most `n`. -/
theorem mem_divisorLattice_infty (n : ℕ) (f : RatFunc ℝ) :
    (∀ x, f ∈ divisorLattice (Finsupp.single (placeInfty ℝ) (n : ℤ)) x) ↔
      ∃ p : ℝ[X], p.natDegree ≤ n ∧ algebraMap ℝ[X] (RatFunc ℝ) p = f :=
  forall_mem_divisorLattice_single_placeInfty_iff n f

end Published3.FunctionField
