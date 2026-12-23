import Canon.Lemmas.Links3.QuantumGroup.ParameterValue
import Canon.Published3.QuantumGroup.IntegralParameter

/-!
# Tests for the ring of Laurent polynomials in the quantum parameter

* `mem_integerRing_iff`, `eval₂_injective`: the elements are the values at `v` of the Laurent
  polynomials over `ℤ`; if the constant term of `t` is not zero, as for the source's `t = 1/2`,
  different Laurent polynomials have different values.
* `inv_mem`: the ring contains `v⁻¹`.
* `exists_constantCoeff_eq`, `half_notMem`: constant terms are integers, so that the ring does not
  contain `1/2`.
-/

namespace Published3.UhBIntegerRingSanity

open PowerSeries
open _root_.QuantumGroup (UhB.q UhB.constantCoeff_q_zpow)

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- **The elements** are the values at `v` of the Laurent polynomials with integral
coefficients. -/
theorem mem_integerRing_iff {x : k⟦X⟧} :
    x ∈ UhB.integerRing k t ↔
      ∃ p, LaurentPolynomial.eval₂ (Int.castRingHom k⟦X⟧) (UhB.q k t) p = x := by
  constructor
  · intro hx
    suffices h : UhB.integerRing k t ≤
      (LaurentPolynomial.eval₂ (Int.castRingHom k⟦X⟧) (UhB.q k t)).range from h hx
    refine Subring.closure_le.2 ?_
    rintro _ (rfl | rfl)
    · exact ⟨LaurentPolynomial.T 1, by simp⟩
    · exact ⟨LaurentPolynomial.T (-1), by simp⟩
  · rintro ⟨p, rfl⟩
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | C_mul_T n a =>
      have h1 : (UhB.q k t : k⟦X⟧) ∈ UhB.integerRing k t := Subring.subset_closure (by simp)
      have h2 : ((UhB.q k t)⁻¹ : k⟦X⟧ˣ).val ∈ UhB.integerRing k t :=
        Subring.subset_closure (by simp)
      have h3 : ((UhB.q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) ∈ UhB.integerRing k t := by
        obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
        · simpa using pow_mem h1 m
        · simpa using pow_mem h2 m
      simpa using mul_mem (intCast_mem _ a) h3

/-- **Laurent polynomials.** If the constant term of `t` is not zero, different Laurent polynomials
have different values at `v`. -/
theorem eval₂_injective (K : Type*) [Field K] [Algebra ℚ K] (t : K⟦X⟧)
    (ht : constantCoeff t ≠ 0) :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom K⟦X⟧) (UhB.q K t)) :=
  _root_.QuantumGroup.UhB.laurentValue_injective ht

/-- The ring contains the inverse of the parameter. -/
theorem inv_mem : (↑(UhB.q k t)⁻¹ : k⟦X⟧) ∈ UhB.integerRing k t :=
  Subring.subset_closure (by simp)

/-- The constant term of an element of the ring is an integer. -/
theorem exists_constantCoeff_eq {x : k⟦X⟧} (hx : x ∈ UhB.integerRing k t) :
    ∃ n : ℤ, constantCoeff x = n := by
  suffices h : UhB.integerRing k t ≤ (Int.castRingHom k).range.comap constantCoeff by
    obtain ⟨n, hn⟩ := h hx
    exact ⟨n, hn.symm⟩
  refine Subring.closure_le.2 ?_
  rintro _ (rfl | rfl)
  · exact ⟨1, by simpa using (UhB.constantCoeff_q_zpow k t 1).symm⟩
  · exact ⟨1, by simpa using (UhB.constantCoeff_q_zpow k t (-1)).symm⟩

/-- The ring does not contain `1/2`. -/
theorem half_notMem (K : Type*) [Field K] [Algebra ℚ K] (t : K⟦X⟧) :
    C (1 / 2 : K) ∉ UhB.integerRing K t := fun h => by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨n, hn⟩ := exists_constantCoeff_eq K t h
  rw [constantCoeff_C, div_eq_iff two_ne_zero] at hn
  have h2 : (1 : ℤ) = n * 2 := by exact_mod_cast hn
  omega

end Published3.UhBIntegerRingSanity
