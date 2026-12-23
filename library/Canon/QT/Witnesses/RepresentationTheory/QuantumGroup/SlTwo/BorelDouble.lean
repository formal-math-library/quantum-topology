import Canon.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble
import Canon.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble.Sanity

noncomputable section

open QuantumSl2 QuantumSl2.BorelDouble QuantumSl2.BorelGenerator BorelDoubleSanity

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble

/-- The generator matrices of `V(3, 2, 1, 2)` (`N = 3`) satisfy the relations of `D_qB`,
with `K^{-1/2}`, `L^{-1/2}` the diagonal inverses. -/
theorem vRep_rels :
    Rels (A7 ^ 2) ((u3 : F7) • weightKHalf A7 0 3)
      (Matrix.diagonal fun i => (((u3 : F7) • weightKHalf A7 0 3) i i)⁻¹)
      ((u2 : F7) • weightKHalf A7⁻¹ 0 3)
      (Matrix.diagonal fun i => (((u2 : F7) • weightKHalf A7⁻¹ 0 3) i i)⁻¹)
      (cycleDown 3 (fun j => vCoeff A7 u3 u2 j + 1 * 2) 1) (cycleUp 3 2) := by
  unfold Rels; decide +kernel

/-- The weight representation `V(3, 2, 1, 2)` of `D_qB` on `𝔽₇³` (`A = 4`, `q = 2`, `N = 3`):
`K^{1/2} vᵢ = 3 q⁻ⁱ vᵢ`, `L^{1/2} vᵢ = 2 qⁱ vᵢ`, `F vᵢ = v_{i+1}`, `F v₂ = 2 v₀`,
`E v₀ = v₂`, `E vᵢ = (vCoeff A 3 2 i + 2) v_{i-1}`.
See more: karuo-korinman-semi-weight, Definition 4.3, pdf p. 23.
Catalogue: qt-def-weight-representations-of-d-qb. -/
def vRep :
    MatrixRep (A7 ^ 2) (Fin 3) ((u3 : F7) • weightKHalf A7 0 3)
      ((u2 : F7) • weightKHalf A7⁻¹ 0 3)
      (cycleDown 3 (fun j => vCoeff A7 u3 u2 j + 1 * 2) 1) (cycleUp 3 2) :=
  ⟨liftRep _ _ _ _ _ _ _ vRep_rels, liftRep_gen _ _ _ _ _ _ _ vRep_rels kHalf,
    liftRep_gen _ _ _ _ _ _ _ vRep_rels lHalf, liftRep_gen _ _ _ _ _ _ _ vRep_rels E,
    liftRep_gen _ _ _ _ _ _ _ vRep_rels F⟩

end QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble

