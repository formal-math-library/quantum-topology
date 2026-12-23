import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ContravariantForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.RMatrixContinuity
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction

/-!
# Continuity of the action and the form of Weyl modules in the parameter

In the bases by global elements the elements of the integral form and the contravariant form of a
Weyl module have entries that are values of fixed Laurent polynomials, so they vary continuously
with the parameter; so do the divided powers of the `E i` on a product of two modules.

## Main results

* `Canon.LusztigSpecialisation.continuous_repr_ofForm_smul`
* `Canon.LusztigSpecialisation.continuous_repr_dividedE_tensor`
* `Canon.LusztigSpecialisation.continuous_weylForm`
-/

noncomputable section

open CategoryTheory MonoidalCategory ComplexConjugate Module
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

open lusztigForm (globalMonomial labelWeight)

variable {T : Type*} [TopologicalSpace T] {ζ : T → ℂˣ} (hζ : Continuous fun t => ((ζ t : ℂˣ) : ℂ))

include hζ in
lemma continuous_units_zpow (a : ℤ) : Continuous fun t => ((ζ t ^ a : ℂˣ) : ℂ) := by
  simpa using continuous_evalLaurent hζ (LaurentPolynomial.T a)

variable {I : Type} {D : CartanDatum I}

include hζ in
/-- The entries of an element of the integral form in the global basis are continuous. -/
lemma continuous_repr_ofForm_smul (n : I → ℕ) (u : lusztigForm D) (b b' : weylLabels D n) :
    Continuous fun t =>
      (weylGlobalBasis D (ζ t) n).repr (ofForm D (ζ t) u • weylGlobalBasis D (ζ t) n b) b' := by
  classical
  obtain ⟨c, hc⟩ := exists_ofForm_smul_weylGlobalBasis n u b
  simp only [hc, Finsupp.sum, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs
  · exact continuous_evalLaurent hζ _
  · exact continuous_const

section Pair

variable {F G : Type*} {X Y : ∀ t, FinDimModule ℂ (LusztigSpecialisation D (ζ t))}
  (bX : ∀ t, Basis F ℂ (X t)) (bY : ∀ t, Basis G ℂ (Y t))

include hζ in
/-- The entries of a divided power of `E i` on a product of two modules are continuous if those
of the elements of the integral form on the factors are. -/
lemma continuous_repr_dividedE_tensor
    (hX : ∀ u f f', Continuous fun t => (bX t).repr ((X t).action (ofForm D (ζ t) u) (bX t f)) f')
    (hY : ∀ u g g', Continuous fun t => (bY t).repr ((Y t).action (ofForm D (ζ t) u) (bY t g)) g')
    (i : I) (r : ℕ) (p q : F × G) :
    Continuous fun t => ((bX t).tensorProduct (bY t)).repr
      (FinDimModule.tensorAction (X t) (Y t) (ofForm D (ζ t) (lusztigForm.dividedE D i r))
        (bX t p.1 ⊗ₜ[ℂ] bY t p.2)) q := by
  refine Continuous.congr (continuous_finsetSum (Finset.range (r + 1)) fun j _ =>
    ((continuous_units_zpow hζ ((D.d i : ℤ) * -((j : ℤ) * ((r : ℤ) - j)))).mul
      ((hX (lusztigForm.dividedE D i j) p.1 q.1).mul
        (hY (lusztigForm.K D (Finsupp.single i (j : ℤ)) *
          lusztigForm.dividedE D i (r - j)) p.2 q.2)))) fun t => ?_
  rw [tensorAction_dividedE]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul, zpow_mul, zpow_natCast]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  exact ((Basis.tensorProduct_repr_tmul_apply _ _ _ _ _ _).trans (mul_comm _ _)).symm

end Pair

include hζ in
/-- The Gram matrix of the contravariant form in the global basis is continuous. -/
lemma continuous_weylForm (hc : ∀ t, conj (ζ t : ℂ) = (((ζ t)⁻¹ : ℂˣ) : ℂ)) (n : I → ℕ)
    (b b' : weylLabels D n) :
    Continuous fun t => weylForm (hc t) n (weylGlobalBasis D (ζ t) n b)
      (weylGlobalBasis D (ζ t) n b') := by
  have e : ∀ t, weylForm (hc t) n (weylGlobalBasis D (ζ t) n b) (weylGlobalBasis D (ζ t) n b') =
      evalLaurent (ζ t)
        (vacuumLaurent n (lusztigForm.star D (globalMonomial b.1) * globalMonomial b'.1)) :=
    fun t => by
      rw [weylGlobalBasis_apply, weylGlobalBasis_apply]
      exact weylForm_ofForm_smul (hc t) n _ _
  simp only [e]
  exact continuous_evalLaurent hζ _

end Canon.LusztigSpecialisation

end
