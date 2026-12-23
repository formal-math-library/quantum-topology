/-
Proof of the multiplicative formula for the universal R-matrix of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldForm
import Canon.Lemmas.QuantumGroup.QuantumWeyl.RMatrixUniqueness
import Canon.Lemmas.RootSystem.LongestLength
import Canon.QuantumGroup.UhMultiplicativeRMatrix.Statements

/-!
# The multiplicative formula for the universal R-matrix: proof

The product of `q`-exponentials along a reduced word of the longest element is the flip of
`D Θ⁻¹`; it is Drinfeld's universal R-matrix, which is unique, and ignores the word.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

/-- The multiplicative R-matrix is the flip of `D Θ⁻¹`. -/
theorem multiplicativeRMatrix_eq_completedTensorComm {I : Type*} [Fintype I] [DecidableEq I]
    (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) (hC : C.IsFiniteType)
    (w : List I) :
    multiplicativeRMatrix k C t hC w =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC w) := by
  rw [completedTensorComm_rMatrixOp, multiplicativeRMatrix]

/-- **The multiplicative formula** gives Drinfeld's universal R-matrix, whatever the word.

Route: the list of positive roots by the exchange property
(`CartanDatum.IsReducedWord.wordRoot_injective`,
`CartanDatum.IsLongestWord.range_coe_wordRoot`). The cited proofs build the R-matrix by the
quantum Weyl group or by reduction to rank two; departing from them, the product is identified
with the flip of `D Θ⁻¹` (`UhB.multiplicativeRMatrix_eq_completedTensorComm`), whose universality
and independence of the word come from the quasi-R-matrix over the field of fractions
(`UhB.isUniversalRMatrix_completedTensorComm_rMatrixOp`,
`UhB.completedTensorComm_rMatrixOp_eq_of_isLongestWord`). Drinfeld's normalisation:
`UhB.hasDrinfeldForm_multiplicativeRMatrix`. Uniqueness, in place of the double construction:
`UhB.eq_of_isUniversalRMatrix_of_hasDrinfeldForm`, by the counit, extreme weight vectors and
separation by lattice representations. -/
theorem multiplicativeRMatrix_isUniversalRMatrix_proved {I : Type*} [Fintype I] [DecidableEq I]
    (k : Type*) [Field k] [CharZero k] (C : CartanDatum I) (hC : C.IsFiniteType)
    (w : List I) (hw : C.IsLongestWord w) :
    (Function.Injective (fun r => (⇑(C.wordRoot w r) : I → ℤ)) ∧
      Set.range (fun r => (⇑(C.wordRoot w r) : I → ℤ)) = C.positiveRoots) ∧
    Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C 1) (multiplicativeRMatrix k C 1 hC w) ∧
    IsDrinfeldRMatrix k C 1 hC (multiplicativeRMatrix k C 1 hC w) ∧
    (∀ R, IsDrinfeldRMatrix k C 1 hC R → R = multiplicativeRMatrix k C 1 hC w) ∧
    ∀ w' : List I, C.IsLongestWord w' →
      multiplicativeRMatrix k C 1 hC w' = multiplicativeRMatrix k C 1 hC w := by
  have ht : constantCoeff (1 : k⟦X⟧) ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  obtain ⟨t, htC⟩ : ∃ t : k⟦X⟧, t = PowerSeries.C 1 := ⟨_, rfl⟩
  have hone : t = 1 := htC.trans (map_one _)
  have huniv :
      Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C 1) (multiplicativeRMatrix k C 1 hC w) := by
    rw [← hone, drinfeldJimboComul_eq, multiplicativeRMatrix_eq_completedTensorComm, htC]
    exact isUniversalRMatrix_completedTensorComm_rMatrixOp k C hC (c := 1) isUnit_one hw
  have hform := hasDrinfeldForm_multiplicativeRMatrix k C 1 hC ht hw.1
  refine ⟨⟨fun r s h => CartanDatum.IsReducedWord.wordRoot_injective C hw.1
    (DFunLike.coe_injective h), CartanDatum.IsLongestWord.range_coe_wordRoot C hw⟩, huniv,
      ⟨huniv, hform⟩,
    fun R hR => eq_of_isUniversalRMatrix_of_hasDrinfeldForm k C 1 hC ht huniv hform
      hR.isUniversalRMatrix hR.exists_eq_diagonalPart_mul,
    fun w' hw' => ?_⟩
  rw [← hone, multiplicativeRMatrix_eq_completedTensorComm,
    multiplicativeRMatrix_eq_completedTensorComm, htC]
  exact completedTensorComm_rMatrixOp_eq_of_isLongestWord k C hC (c := 1) isUnit_one hw' hw

end UhB

end QuantumGroup
