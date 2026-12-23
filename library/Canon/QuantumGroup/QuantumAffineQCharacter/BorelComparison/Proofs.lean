/-
The q-character of a finite-dimensional module is that of its restriction to the Borel algebra.
-/
import Canon.Lemmas.ComparisonTheorems.QCharacter.EvalPhi
import Canon.Lemmas.GarsideBaxter.Baxter.RestrictCharacter
import Canon.Lemmas.QuantumAffine.CategoryO.BorelModes
import Canon.QuantumGroup.QuantumAffineQCharacter.BorelComparison.Statements

/-!
# The two definitions of the q-character agree

## Main statements

* `ComparisonTheorems.QCharacter.finrank_lWeightSpace_restrict`: the ℓ-weight space of a monomial in the
  restriction has the dimension of its joint generalised eigenspace in the module.
* `ComparisonTheorems.QCharacter.qCharacter_restrict_proved`
-/

namespace ComparisonTheorems.QCharacter

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

/-- The formal sum of ℓ-weights in which each monomial of a Laurent polynomial in the `Y_{i,a}` is
replaced by its ℓ-weight has the coefficient of `m` at `m(φ(z))`. -/
theorem sum_lClass_evalPhi {I : Type} {C : CartanDatum I} {q : ℂˣ} (hq : ¬ IsOfFinOrder q)
    (χ : QCharacterRing I) (m : I × ℂˣ →₀ ℤ) :
    χ.coeff.sum (fun m c => c • GarsideBaxter.Borel.lClass (evalPhi C q m)) (evalPhi C q m) =
      χ.coeff m := by
  classical
  rw [Finsupp.sum, Finset.sum_apply, Finset.sum_eq_single m]
  · simp [GarsideBaxter.Borel.lClass]
  · intro b _ hb
    simp [GarsideBaxter.Borel.lClass, (evalPhi_injective hq).eq_iff, hb.symm]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul, Pi.zero_apply]

/-- The ℓ-weight space of a monomial in the restriction of a type 1 module to the Borel algebra has
the dimension of the joint generalised eigenspace of the monomial in the module. -/
theorem finrank_lWeightSpace_restrict {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ i (n : ℕ), toLoop C q (phi C q 1 i n) ∈ borel C q) (V : TypeOneModule C q)
    (m : I × ℂˣ →₀ ℤ) :
    finrank ℂ (GarsideBaxter.Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V)
      (evalPhi C q m)) = finrank ℂ (lWeightSpace C q V m) := by
  rw [evalPhi_eq, GarsideBaxter.Baxter.lWeightSpace_restrict V hφ,
    LinearEquiv.finrank_map_eq (GarsideBaxter.Baxter.toRestrict V),
    GarsideBaxter.Baxter.plusSpace_monomialLWeight hfin V.typeOne hq,
    lWeightSpace_eq_lSpace V.typeOne.1 (qPow_sub_inv_ne_zero hq)]

/-- **The q-character of a finite-dimensional module is that of its restriction to the Borel
algebra.**

Route: the source states that each `φ^+_{i,m}` lies in the Borel algebra (`BorelModes.phi_mem`),
that monomials have distinct ℓ-weights (`evalPhi_injective`) and, after Frenkel and Reshetikhin,
that a finite-dimensional module is the sum of the ℓ-weight spaces of monomials
(`exists_monomial_of_plusSpace_ne_bot`).  That the modes at zero alone have the same joint
eigenspaces as all the modes is `plusSpace_monomialLWeight`. -/
theorem qCharacter_restrict_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) :
    (∀ (i : I) (n : ℕ), toLoop C q (phi C q 1 i n) ∈ borel C q) ∧
    Function.Injective (evalPhi C q) ∧
    ∀ V : TypeOneModule C q,
      QuantumAffine.Borel.IsCategoryO C q (QuantumAffine.Borel.restrict C q V) ∧
      (∀ m : I × ℂˣ →₀ ℤ,
        finrank ℂ (GarsideBaxter.Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V)
          (evalPhi C q m)) = finrank ℂ (lWeightSpace C q V m)) ∧
      (∀ Ψ ∉ Set.range (evalPhi C q),
        GarsideBaxter.Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V) Ψ = ⊥) ∧
      GarsideBaxter.Borel.qCharacter C q (QuantumAffine.Borel.restrict C q V) =
        (qCharacter C q V).coeff.sum
          (fun m c => c • GarsideBaxter.Borel.lClass (evalPhi C q m)) ∧
      ∀ χ : QCharacterRing I,
        GarsideBaxter.Borel.qCharacter C q (QuantumAffine.Borel.restrict C q V) =
            χ.coeff.sum (fun m c => c • GarsideBaxter.Borel.lClass (evalPhi C q m)) →
          χ = qCharacter C q V := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hφ := (CategoryO.borelModes hqi hC.1 hC.2.1).phi_mem
  refine ⟨hφ, evalPhi_injective hq, fun V => ?_⟩
  refine ⟨GarsideBaxter.Baxter.isCategoryO_restrict V,
    finrank_lWeightSpace_restrict hC.1 hq hφ V, fun Ψ hΨ => ?_, ?_, fun χ h => ?_⟩
  · rw [GarsideBaxter.Baxter.lWeightSpace_restrict V hφ]
    by_contra h
    obtain ⟨m, rfl⟩ := GarsideBaxter.Baxter.exists_monomial_of_plusSpace_ne_bot hC.1 V.typeOne hq
      (Ψ := Ψ) fun h0 => h (by rw [h0, Submodule.map_bot])
    exact hΨ ⟨m, evalPhi_eq C q m⟩
  · rw [GarsideBaxter.Baxter.qCharacter_restrict V hφ hC.1 hq, Finsupp.sum]
    simp only [evalPhi_eq]
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    rw [← sum_lClass_evalPhi (C := C) hq χ m, ← h, GarsideBaxter.Borel.qCharacter,
      finrank_lWeightSpace_restrict hC.1 hq hφ, coeff_qCharacter V.typeOne hq,
      lWeightSpace_eq_lSpace V.typeOne.1 (qPow_sub_inv_ne_zero hq)]

end ComparisonTheorems.QCharacter
