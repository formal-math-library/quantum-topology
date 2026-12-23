import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRoots
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleRankOne
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of the pivotal element on the Weyl modules of `sl₂`

It is the quantum integer of the dimension.
-/

noncomputable section

namespace Canon.LusztigSpecialisation

open Module
open CartanDatum (typeA)

variable {k : Type*} [Field k] [CharZero k]

/-- On the Weyl module of `sl₂` of highest weight `λ` the pivotal element has trace `[λ + 1]`. -/
lemma trace_pivotalElement_weylModule_A1 (v : kˣ) (w : Fin 1 → ℕ) :
    LinearMap.trace k (WeylModule (typeA 1) v w)
      (DistribSMul.toLinearMap k (WeylModule (typeA 1) v w) (pivotalElement (typeA 1) v)) =
      qNat v (w 0 + 1) := by
  let b := Basis.mk
    (linearIndependent_dividedF_smul_weylVector (D := (typeA 1)) (ζ := v)
      (n := w) (0 : Fin 1))
    (span_dividedF_smul_weylVector (D := (typeA 1)) (ζ := v) (n := w) 0).ge
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, qNat,
    ← Fin.sum_univ_eq_sum_range (fun j => ((v ^ (((w 0 + 1 : ℕ) : ℤ) - 1 - 2 * j) : kˣ) : k))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmem : b r ∈ weightSpace (typeA 1) v (WeylModule (typeA 1) v w)
      (lusztigForm.fWeight (typeA 1) w [((0 : Fin 1), (r : ℕ))]) := by
    simpa [b, lusztigForm.fMonomial] using
      fMonomial_smul_weylVector_mem_weightSpace (typeA 1) v w
        [((0 : Fin 1), (r : ℕ))]
  have h2 : (typeA 1).twoRho = Finsupp.single 0 1 := by
    rw [CartanDatum.twoRho, CartanDatum.positiveRoots_A1, finsum_mem_singleton]
  have hK := (mem_weightSpace.1 hmem).1 0
  rw [Matrix.diag, LinearMap.toMatrix_apply, DistribSMul.toLinearMap_apply,
    pivotalElement, h2, hK, map_smul, Finsupp.smul_apply, b.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, lusztigForm.fWeight_single]
  simp [CartanDatum.typeA]

end Canon.LusztigSpecialisation

end
