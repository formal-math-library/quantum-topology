import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleBraidClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadValueColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsClosureValue

/-!
# The universal invariant of a bottom tangle on the words of its closed braids

An ad-invariant functional, twisted by powers of the ribbon element, gives the universal invariant
of a bottom tangle the bead value of every braid word whose closure is the link of the closure of
the tangle with the framings.

## Main result

* `Canon.BottomTangleDiagram.lift_universalInvariant_eq_closedWordValue`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BottomTangleDiagram

open BeadCalculus BraidBeads BraidWord SlicedTangle

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- An ad-invariant functional with framings gives the universal invariant of a bottom tangle the
bead value of any word of a braid with the link of the closure as labelled closure. -/
theorem lift_universalInvariant_eq_closedWordValue (hv : IsRibbonElement R v) {χ : H →ₗ[k] k}
    (hχ : IsAdInvariant χ) {n : ℕ} (T : BottomTangleDiagram n) {f : Fin n → ℤ}
    {F : SpatialFramedLink} (hF : (T.framedClosure f).linkDiagram.RepresentsFramed F) {m : ℕ}
    {w : BraidWord (m + 1)} {l : Fin (m + 1) → Fin F.numComponents}
    (h : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F l) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
        χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-f i) : Hˣ) : H))
      (universalInvariant hv T) =
      closedWordValue hv
        (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))) w := by
  obtain ⟨v, -, hrec, number⟩ := T.exists_equivalent_closeUp
  obtain ⟨σ, d, -, hs, he⟩ := number hF
  obtain ⟨w', hw, hc, he⟩ :=
    he (Coupon := NoCoupon Unit) (fun _ : Fin F.numComponents => ()) h
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      T.framedClosure f := by
    refine SlicedTangle.ext ?_
    show d.slices.map _ = _
    rw [hs, List.map_append, colourStrands_colouredArcs, List.map_map]
    refine congrArg₂ (· ++ ·) (colouredArcs_unit f) (.trans ?_ hrec)
    exact List.map_congr_left fun x _ => Slice.colourStrands_colourStrands _ _ x
  have hμ := circleFunctional_cyclic hv hχ
  rw [← T.adInvariantEvaluation_framedClosure hv hχ f, ← value_eq_adInvariantEvaluation hv hχ, ← hd,
    value_eq_of_equivalent hv hμ he rfl ⟨by simp, by simp, by simp⟩,
    value_closeUp_cutClosure hv _ hμ _ w' hc, closedWordValue_eq_of_ofWord_eq hv hμ hw]

end Canon.BottomTangleDiagram

end
