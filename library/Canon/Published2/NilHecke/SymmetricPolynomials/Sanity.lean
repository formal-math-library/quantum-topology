import Canon.Lemmas.Links2.NilHecke.Centre
import Canon.Lemmas.Links2.NilHecke.Differential
import Canon.Lemmas.Links2.NilHecke.PolynomialAction
import Canon.Lemmas.Links2.NilHecke.PolynomialDifferential
import Canon.Published2.NilHecke.SymmetricPolynomials

/-!
# Tests for the symmetric polynomials in the nilHecke algebra

For two strands `x₀ + x₁` is one of them and `x₀` is not.  Over a domain they are the centre, and
the differentials preserve them.
-/

namespace Published2.NilHecke.SymmetricPolynomialsSanity

open _root_.NilHecke MvPolynomial

/-- Example. For two strands the sum of the dots is a symmetric polynomial, a dot is not. -/
theorem mem_symmetricPolynomials_two :
    dot ℚ (0 : Fin 2) + dot ℚ 1 ∈ symmetricPolynomials ℚ 2 ∧
      dot ℚ (0 : Fin 2) ∉ symmetricPolynomials ℚ 2 := by
  constructor
  · refine ⟨X 0 + X 1, fun σ => ?_, ?_⟩
    · have := Fintype.sum_equiv σ (fun i => (X (σ i) : MvPolynomial (Fin 2) ℚ)) X fun _ => rfl
      simpa using this
    · exact (map_add _ _ _).trans (congrArg₂ _ (ofPolynomial_X ℚ 0) (ofPolynomial_X ℚ 1))
  · rw [symmetricPolynomials_eq_center, Subalgebra.mem_center_iff]
    intro h
    obtain ⟨ρ, -, hx, h1, h2⟩ := exists_polynomialAction ℚ 2
    have := LinearMap.congr_fun (congrArg ρ (h (crossing ℚ 0))) 1
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, map_zero, hx, mul_one] at this
    exact one_ne_zero ((h2 0).symm.trans this)

/-- Agreement. Over a domain the symmetric polynomials are the centre of the nilHecke algebra. -/
theorem eq_center (k : Type*) [CommRing k] [IsDomain k] (n : ℕ) :
    symmetricPolynomials k n = Subalgebra.center k (StrandAlgebra k n) :=
  symmetricPolynomials_eq_center k n

/-- Property. On polynomials in the dots the differentials of the nilHecke algebra are the
derivation that squares the variables. -/
theorem differential_ofPolynomial {k : Type*} [CommRing k] {n : ℕ} (a : k)
    (f : MvPolynomial (Fin n) k) :
    differential a (ofPolynomial k n f) = ofPolynomial k n (squareDerivation k (Fin n) f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← algebraMap_eq, AlgHom.commutes, differential_algebraMap, Derivation.map_algebraMap, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, isLeibniz_differential, hf, ofPolynomial_X, differential_dot, Derivation.leibniz,
      squareDerivation_X, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_pow, ofPolynomial_X,
      mul_comm (X i), map_mul, ofPolynomial_X, add_comm]

end Published2.NilHecke.SymmetricPolynomialsSanity
