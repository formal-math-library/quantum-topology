import Canon.Topology.Knot.BottomTangle.Hopf.Sanity
import Canon.Topology.Knot.BottomTangle.Hopf.Widening.IsUniversalRMatrixOne
import Canon.Topology.Knot.BottomTangle.Hopf.Widening.Z2RibbonModel

noncomputable section

namespace HopfClosedInstances

open UniversalRMatrixInhabitant in
/-- The trivial bottom tangle has universal invariant `1` in the trivial Hopf algebra `ℚ⟦h⟧`
(`Δ(x) = 1 ⊗ x`, `ε = S = id`) with `R = 1 ⊗ 1` and `r = 1`: the R-matrix and ribbon laws that
the general row takes as hypotheses are discharged here. -/
theorem isUniversalInvariant_trivial_trivialHopf :
    trivialHopf.IsUniversalInvariant oneR 1 BottomTangleDiagram.trivial
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _
        (PiTensorProduct.tprod (PowerSeries ℚ) fun _ => 1)) :=
  BottomTangleHopfSanity.isUniversalInvariant_trivial trivialHopf 1 1 1 isUniversalRMatrix_oneR
    isRibbonElement_one

open ZModTwoRibbon in
/-- The negative clasp at the Hopf algebra of `ℤ/2` over `ℚ⟦h⟧` with `R = δ₀ ⊗ 1 + δ₁ ⊗ g` and
`r = 1`, both laws discharged: `J_{C₋} = ∑_σ S(β_{σ0}) S²(α_{σ1}) ⊗ β_{σ1} S(α_{σ0})` with
`α = (δ₀, δ₁)` and `β = (1, g)`. -/
theorem isUniversalInvariant_cMinus_z2 :
    hopf.IsUniversalInvariant rZ2 1 BottomTangleDiagram.cMinus
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _
        (∑ σ : Fin BottomTangleDiagram.cMinus.crossings.length → Fin 2,
          PiTensorProduct.tprod (PowerSeries ℚ)
            ![hopf.antipode (rβ (σ ⟨0, by decide⟩)) *
                hopf.antipode (hopf.antipode (rα (σ ⟨1, by decide⟩))),
              rβ (σ ⟨1, by decide⟩) * hopf.antipode (rα (σ ⟨0, by decide⟩))])) :=
  BottomTangleHopfSanity.isUniversalInvariant_cMinus hopf rα rβ 1 isUniversalRMatrix_rZ2
    isRibbonElement_one

open ZModTwoRibbon in
/-- The positive clasp, as a bottom tangle, at the Hopf algebra of `ℤ/2` over `ℚ⟦h⟧` with
`R = δ₀ ⊗ 1 + δ₁ ⊗ g` and `r = 1`, both laws discharged:
`J_{C₊} = ∑_σ S(α_{σ0}) S(β_{σ1}) ⊗ α_{σ1} β_{σ0}` with `α = (δ₀, δ₁)` and `β = (1, g)`. -/
theorem exists_isUniversalInvariant_cPlus_z2 :
    ∃ D, (Quot.mk _ D : BottomTangle 2) = Quot.mk _ BottomTangleDiagram.cPlus ∧
      hopf.IsUniversalInvariant rZ2 1 D
        (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) _
          (∑ σ : Fin BottomTangleDiagram.cPlus.crossings.length → Fin 2,
            PiTensorProduct.tprod (PowerSeries ℚ)
              ![hopf.antipode (rα (σ ⟨0, by decide⟩)) * hopf.antipode (rβ (σ ⟨1, by decide⟩)),
                rα (σ ⟨1, by decide⟩) * rβ (σ ⟨0, by decide⟩)])) :=
  BottomTangleHopfSanity.exists_isUniversalInvariant_cPlus hopf rα rβ 1 isUniversalRMatrix_rZ2
    isRibbonElement_one

end HopfClosedInstances

end
