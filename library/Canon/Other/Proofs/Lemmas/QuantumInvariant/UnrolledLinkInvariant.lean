import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant
import Canon.Other.Proofs.QuantumInvariant.UnrolledLinkInvariant

/-!
# The renormalised value at typical colours exists, is unique and is unchanged by isotopy

It is a renormalised value for the modified trace whose value on the identity of `V_α` is the
modified dimension `d(α)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open RenormalizedInvariant ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

lemma hasScalarEnd_of_isTypical {V : UnrolledWeightModule r} {α : ℂ}
    (e : V ≅ highestWeightModule r α) : HasScalarEnd_o ℂ V :=
  have := hasScalarEnd_highestWeightModule (r := r) α
  hasScalarEnd_of_iso e

/-- A typical renormalised value is a renormalised value of the typical trace. -/
lemma isRenormalizedValue_of_typical {L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} {x : ℂ}
    (hx : IsTypicalRenormalizedValue r L x) :
    IsRenormalizedValue ℂ (rightIdealGeneratedBy (idealGenerator r)) (typicalTrace r) L x := by
  obtain ⟨α, hα, V, ⟨e⟩, T, c, hT, hc, rfl⟩ := hx
  refine ⟨V, generated_of_isTypical hα e, T, hT, ?_⟩
  rw [hc, map_smul, typicalTrace_of_iso hα e, smul_eq_mul, mul_comm]

lemma isLevelValue_of_typical {L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} {x : ℂ}
    (hx : IsTypicalRenormalizedValue r L x) : IsLevelValue (typicalTrace r) L x :=
  isLevelValue_of_isRenormalizedValue (SlicedTangle.respectsCouponMoves id couponColour)
    (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace
    (isRenormalizedValue_of_typical hx)

/-- A graph has at most one typical renormalised value. -/
theorem isTypicalRenormalizedValue_unique {L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)}
    {x y : ℂ} (hx : IsTypicalRenormalizedValue r L x) (hy : IsTypicalRenormalizedValue r L y) :
    x = y :=
  isLevelValue_unique isModifiedTrace_typicalTrace (isLevelValue_of_typical hx)
    (isLevelValue_of_typical hy)

/-- A graph with an edge of typical colour has exactly one typical renormalised value. -/
theorem existsUnique_typicalValue (L : ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    (h : HasEdgeColouredIn L (isTypical r)) : ∃! x : ℂ, IsTypicalRenormalizedValue r L x := by
  obtain ⟨V, ⟨α, hα, ⟨e⟩⟩, T, hT⟩ := exists_isCuttingPresentation L h
  have := hasScalarEnd_of_isTypical e
  refine ⟨modifiedDim r α * endScalar ℂ (cutEndomorphism T),
    ⟨α, hα, V, ⟨e⟩, T, _, hT, (endScalar_smul_id _).symm, rfl⟩, fun y hy => ?_⟩
  exact isTypicalRenormalizedValue_unique hy
    ⟨α, hα, V, ⟨e⟩, T, _, hT, (endScalar_smul_id _).symm, rfl⟩

/-- Isotopic graphs have the same typical renormalised value. -/
theorem isTypicalRenormalizedValue_eq_of_equivalent
    {L L' : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} (h : SlicedTangle.Equivalent L L')
    {x y : ℂ} (hx : IsTypicalRenormalizedValue r L x)
    (hy : IsTypicalRenormalizedValue r L' y) : x = y :=
  isLevelValue_unique isModifiedTrace_typicalTrace
    ((isLevelValue_iff_of_equivalent (SlicedTangle.respectsCouponMoves id couponColour)
      (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace h x).1
        (isLevelValue_of_typical hx))
    (isLevelValue_of_typical hy)

end Canon.UnrolledWeightModule
