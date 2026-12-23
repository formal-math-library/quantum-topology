import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.QuantumEnhancement
import Canon.Models.QuantumSlTwoCabling
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant
import Canon.Models.TuraevBraid.Markov

noncomputable section

namespace QuantumEnhancementSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.WeightCartan QuantumGroup.TraceValue
  QuantumGroup.CablingYangBaxter QuantumGroup.QuantumEnhancement TensorProduct
open scoped Matrix
open SlTwoQuasiRModel (sl2 gram_sl2 sl2QuasiR)
open SlTwoWeightsModel (det_sl2_ne wt wts proj isWeightDecomposition proj_single param_sl2)
open SlTwoCablingModel (twist_sl2)

/-- `ρ_3(K_β) e_0 = v^{-2} e_0` for the twist `β = -α` (`e_0` of weight `2`; a reading with
`K_{+α}` gives `v^{2}`). See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitK_twist_single_zero :
    SlTwoModule.rep ℚ sl2 3 (unitK ℚ sl2 (twist (Matrix.of sl2.pairing))) (Pi.single 0 1) =
      ((ratParam ℚ ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Pi.single 0 1 := by
  show SlTwoModule.rep ℚ sl2 3 (K (twist (Matrix.of sl2.pairing))) (Pi.single 0 1) = _
  rw [SlTwoTrace.rep_K_single, param_sl2, twist_sl2]
  congr 3

/-- The inverse of `μ = ρ_3(K_β)` sends `e_0` to `v^{2} e_0` (the inverse field of `muEquiv`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_symm_single_zero :
    (muEquiv (SlTwoModule.rep ℚ sl2 3) (twist (Matrix.of sl2.pairing))).symm (Pi.single 0 1) =
      ((ratParam ℚ ^ (2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Pi.single 0 1 := by
  show SlTwoModule.rep ℚ sl2 3 (K (-twist (Matrix.of sl2.pairing))) (Pi.single 0 1) = _
  rw [SlTwoTrace.rep_K_single, param_sl2, twist_sl2]
  congr 3

/-- `μ = ρ_3(K_β)`: `muEquiv_toLinearMap` applied at `(sl₂, V_3)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_three :
    (muEquiv (SlTwoModule.rep ℚ sl2 3) (twist (Matrix.of sl2.pairing))).toLinearMap =
      SlTwoModule.rep ℚ sl2 3 (K (twist (Matrix.of sl2.pairing))) :=
  muEquiv_toLinearMap _ _

/-- A non-example: `β = 0` (`µ = id`) does not meet the twist condition `(e + β, α) = 0` at `sl₂`
(the value is `2`). See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem not_twist_zero_sl2 :
    (((1 : Matrix Unit Unit ℤ) () + 0) ᵥ* (Matrix.of sl2.pairing)) () ≠ 0 := by
  simp [Matrix.vecMul, dotProduct, gram_sl2]

/-- The trace of `μ = ρ_3(K_{-α})` on `V_3` is `v^{-2} + 1 + v^2`.
See more: Murakami, An introduction to the volume conjecture, Remark 2.10, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem trace_mu_three :
    LinearMap.trace (RatFunc ℚ) (Fin 3 → RatFunc ℚ) (SlTwoModule.rep ℚ sl2 3 (K (twist (Matrix.of sl2.pairing)))) =
      ((ratParam ℚ ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) + 1 +
        ((ratParam ℚ ^ (2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  have h : ∀ j : Fin 3, SlTwoModule.rep ℚ sl2 3 (K (twist (Matrix.of sl2.pairing))) (Pi.single j 1) =
      ((ratParam ℚ ^ (-SlTwoModule.weight 3 j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Pi.single j 1 := by
    intro j
    rw [SlTwoTrace.rep_K_single, param_sl2, twist_sl2]
    congr 3
    ring
  rw [LinearMap.trace_eq_matrix_trace (RatFunc ℚ) (Pi.basisFun (RatFunc ℚ) (Fin 3))]
  simp [Matrix.trace, Fin.sum_univ_three, h, SlTwoModule.weight]

end QuantumEnhancementSanity
