import Canon.Other.Proofs.HopfAlgebra.QuantumTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylMultiplicity

/-!
# Weyl's formula for quantum dimensions at every parameter

In finite type the trace of `K_{2ρ}` on a Weyl module times the product at `ρ` is the product at
`λ + ρ`, at every parameter. Both sides are values of one Laurent polynomial
identity, which holds at a transcendental parameter.

## Main results

* `Canon.LusztigSpecialisation.trace_pivotalElement_mul_weylProduct`
* `Canon.LusztigSpecialisation.quantumDim_weylModule_mul_weylProduct`
-/

noncomputable section

open Finsupp Module

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I}

/-- The generic parameter `q` of `ℚ(q)` is transcendental. -/
lemma evalLaurent_qVar_injective : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
  simpa using evalLaurent_qVar_pow_injective one_pos

/-- In finite type finitely many labels give the basis of a Weyl module. -/
lemma finite_weylLabels (hD : D.IsFiniteType) (n : I → ℕ) : Finite (weylLabels D n) := by
  have := (exists_isWeylCharacter_trace_pivotalElement (evalLaurent_qVar_injective) n hD).1
  exact Module.Finite.finite_basis (weylGlobalBasis D (qVar : (RatFunc ℚ)ˣ) n)

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- On a Weyl module the trace of `K_{2ρ}` is the sum of the exponentials of the weights of the
global basis, which do not depend on the parameter. -/
lemma trace_pivotalElement_weylModule (n : I → ℕ) [Fintype (weylLabels D n)] :
    LinearMap.trace k (WeylModule D ζ n)
        (Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ)) =
      ∑ b : weylLabels D n,
        ((ζ ^ D.weightPairing (lusztigForm.labelWeight n b.1) D.twoRho : kˣ) : k) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (weylGlobalBasis D ζ n), Matrix.trace]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply]
  have h : Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ) (weylGlobalBasis D ζ n b) =
      ((ζ ^ D.weightPairing (lusztigForm.labelWeight n b.1) D.twoRho : kˣ) : k) •
        weylGlobalBasis D ζ n b := by
    rw [weylGlobalBasis_apply]
    exact pivotalElement_smul_mem (weylGlobalVector_mem_weightSpace ζ b.1)
  rw [h, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

/-- The product `weylProduct` at any parameter is the value of one Laurent polynomial. -/
lemma evalLaurent_weylProduct (hD : D.IsFiniteType) (x : I → ℤ) :
    evalLaurent ζ (∏ β ∈ hD.finite_positiveRoots.toFinset,
      (LaurentPolynomial.T (D.weightPairing x β) -
        LaurentPolynomial.T (-D.weightPairing x β) : LaurentPolynomial ℚ)) =
      D.weylProduct ζ x := by
  rw [hD.weylProduct_eq_prod, map_prod]
  exact Finset.prod_congr rfl fun β _ => by rw [map_sub, evalLaurent_T, evalLaurent_T]

/-- Weyl's formula at every parameter: the trace of `K_{2ρ}` on the Weyl module of weight `n`
times the product at `ρ` is the product at `n + ρ`. -/
theorem trace_pivotalElement_mul_weylProduct (hD : D.IsFiniteType) (n : I → ℕ) :
    LinearMap.trace k (WeylModule D ζ n)
        (Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ)) *
      D.weylProduct ζ D.weylVector =
        D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) := by
  classical
  have := hD.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  have := finite_weylLabels hD n
  cases nonempty_fintype (weylLabels D n)
  set P : (I → ℤ) → LaurentPolynomial ℚ := fun x =>
    ∏ β ∈ hD.finite_positiveRoots.toFinset, (LaurentPolynomial.T (D.weightPairing x β) -
      LaurentPolynomial.T (-D.weightPairing x β))
  have key : (∑ b : weylLabels D n,
      LaurentPolynomial.T (D.weightPairing (lusztigForm.labelWeight n b.1) D.twoRho) :
        LaurentPolynomial ℚ) * P D.weylVector = P ((fun i => (n i : ℤ)) + D.weylVector) := by
    refine evalLaurent_qVar_injective ?_
    rw [map_mul, map_sum, Finset.sum_congr rfl fun b _ => evalLaurent_T _ _,
      ← trace_pivotalElement_weylModule, evalLaurent_weylProduct _ hD,
      evalLaurent_weylProduct _ hD]
    obtain ⟨-, χ, hχ, htr⟩ :=
      exists_isWeylCharacter_trace_pivotalElement (evalLaurent_qVar_injective) n hD
    let φ : AddMonoidAlgebra ℤ (I → ℤ) →+* RatFunc ℚ :=
      (AddMonoidAlgebra.lift ℤ (RatFunc ℚ) (I → ℤ)
        ((Units.coeHom (RatFunc ℚ)).comp ((zpowersHom (RatFunc ℚ)ˣ qVar).comp
          (AddMonoidHom.mk' (fun μ => D.weightPairing μ D.twoRho)
            fun a b => CartanDatum.weightPairing_add_left a b _).toMultiplicative))).toRingHom
    have hφ : ∀ x : AddMonoidAlgebra ℤ (I → ℤ), φ x = x.coeff.sum fun μ c =>
        (c : RatFunc ℚ) * ((qVar ^ D.weightPairing μ D.twoRho : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
      fun x => by
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply]
        exact Finsupp.sum_congr fun μ _ => by simp [zpowersHom_apply, Algebra.smul_def]
    have hA : ∀ x, φ (D.alternatingSum x) = D.weylProduct qVar x := fun x => by
      rw [← hD.sum_det_mul_zpow_eq_weylProduct, CartanDatum.alternatingSum,
        finsum_eq_sum_of_fintype, map_sum]
      simp [hφ]
    have e := congrArg φ hχ.2.2
    rw [map_mul, hA, hA, hφ, ← htr] at e
    exact e
  have e := congrArg (evalLaurent ζ) key
  rwa [map_mul, map_sum, Finset.sum_congr rfl fun b _ => evalLaurent_T _ _,
    ← trace_pivotalElement_weylModule, evalLaurent_weylProduct _ hD,
    evalLaurent_weylProduct _ hD] at e

/-- The quantum dimension of a Weyl module, times the product at `ρ`, is the product at `n + ρ`. -/
theorem quantumDim_weylModule_mul_weylProduct (hD : D.IsFiniteType) (n : I → ℕ) :
    haveI : Finite I := hD.1
    haveI : FiniteDimensional k (WeylModule D ζ n) := finiteDimensional_weylModule hD
    quantumDim (WeylModule D ζ n) (g := pivotalElement D ζ)
        (isPivotalElement_pivotalElement hD) * D.weylProduct ζ D.weylVector =
      D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) := by
  rw [← trace_pivotalElement_mul_weylProduct ζ hD n]
  rfl

end Canon.LusztigSpecialisation

end
