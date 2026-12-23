import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordClosureIsotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Diagram
import Canon.Other.Proofs.QuantumInvariant.Hennings.LinkValue

/-!
# The Hennings value of a closed braid

The bead value of a closed word depends on the braid alone, and at an invariant integral it is
the Hennings value of every labelled closure of the braid.

## Main results

* `Canon.BraidBeads.closedWordValue_eq_of_ofWord_eq`
* `Canon.BraidGroup.IsLabelledClosure.isHenningsLinkValue_closedWordValue`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open SlicedTangle BraidGroup

namespace BraidBeads

open BraidWord BeadCalculus

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) {μ : H →ₗ[k] k}

/-- **The bead value of a closed word depends on the braid alone.** -/
theorem closedWordValue_eq_of_ofWord_eq (hμ : ∀ a b, μ (a * b) = μ (b * a)) {m : ℕ}
    {w w' : BraidWord (m + 1)} (h : ofWord w = ofWord w') :
    closedWordValue hv μ w = closedWordValue hv μ w' := by
  have ht : ∀ x : BraidWord (m + 1), topColours (fun _ : Fin (m + 1) => ())
      (x.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) = fun _ => () := fun _ => rfl
  rw [← value_closeUp_cutClosure hv μ hμ _ w (ht w),
    ← value_closeUp_cutClosure hv μ hμ _ w' (ht w')]
  obtain ⟨h₁, h₂, he⟩ := wordIsotopic_closeUp (fun _ : Fin (m + 1) => ()) h (ht w) (ht w')
  exact value_eq_of_equivalent hv hμ he rfl ⟨by simp, by simp, by simp⟩

end BraidBeads

namespace BraidGroup

open BraidBeads BeadCalculus

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H} {χ : H →ₗ[k] k}

/-- At an invariant integral the value of any word of a braid is the Hennings value of the framed
closures of the braid. -/
theorem IsFramedClosure.isHenningsLinkValue_closedWordValue (hv : IsRibbonElement R v)
    (hχ : IsInvariantIntegral χ) {m : ℕ} {w : BraidWord (m + 1)} {F : SpatialFramedLink}
    (h : IsFramedClosure (ofWord w) F) :
    IsHenningsLinkValue hv χ F (closedWordValue hv
      (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))) w) := by
  obtain ⟨w', hw, hrep⟩ := h
  have had := isAdInvariant_of_mul_comm hχ.mul_comm
  have hμ := circleFunctional_cyclic hv had
  have ht : BraidWord.topColours (fun _ : Fin (m + 1) => ())
      (w'.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) = fun _ => () := rfl
  refine ⟨hχ, closeUp (BraidWord.cutClosure (Coupon := NoCoupon Unit) (fun _ : Fin (m + 1) => ())
    (w'.map (Prod.map Fin.rev _root_.id)) ht), ?_, ?_⟩
  · rw [BraidWord.linkDiagram_closeUp_cutClosure]
    exact UnorientedDiagram.RepresentsFramed.of_linkDiagram hrep (UnorientedDiagram.isIso_refl _)
  · rw [← value_eq_adInvariantEvaluation hv had, value_closeUp_cutClosure hv _ hμ _ w',
      closedWordValue_eq_of_ofWord_eq hv hμ hw.symm]

/-- The Hennings value of a labelled closure is the value of any word of the braid. -/
theorem IsLabelledClosure.isHenningsLinkValue_closedWordValue (hv : IsRibbonElement R v)
    (hχ : IsInvariantIntegral χ) {m : ℕ} {w : BraidWord (m + 1)} {F : SpatialFramedLink}
    {f : Fin (m + 1) → Fin F.numComponents} (h : IsLabelledClosure (ofWord w) F f) :
    IsHenningsLinkValue hv χ F (closedWordValue hv
      (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))) w) :=
  h.isFramedClosure.isHenningsLinkValue_closedWordValue hv hχ

end BraidGroup

end Canon

end
