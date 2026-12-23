import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Parameter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.Closure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADOEvaluation
import Canon.Other.Proofs.QuantumInvariant.UnrolledLinkInvariant

/-!
# A numbered diagram of a labelled closed braid at `r = 2`

A labelled closed braid has a numbered diagram whose renormalised value at `r = 2` is `-2i` times
the power of `i` given by the linking matrix times the numerator of the Alexander–Conway function
over the last variable less its inverse.

## Main result

* `Canon.BraidGroup.IsLabelledClosure.exists_isTypicalRenormalizedValue_two`
-/

noncomputable section

open Complex CategoryTheory MonoidalCategory

namespace Canon.BraidGroup

open BraidWord SlicedTangle UnrolledWeightModule

/-- No odd integer is excluded among the typical parameters at `r = 2`. -/
theorem mem_typicalParameters_two {α : ℂ} (h : ∀ k : ℤ, α ≠ 2 * k + 1) :
    α ∈ UnrolledWeightModule.typicalParameters 2 := by
  by_cases hα : ∀ n : ℤ, α ≠ n
  · exact Or.inl hα
  · push Not at hα
    obtain ⟨n, rfl⟩ := hα
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd n
    · exact Or.inr ⟨k, by push_cast; ring⟩
    · exact absurd (by push_cast; ring) (h k)

/-- **The value at `r = 2` of a numbered diagram of a labelled closed braid.** -/
theorem IsLabelledClosure.exists_isTypicalRenormalizedValue_two {n : ℕ} {F : SpatialFramedLink}
    {w : BraidWord (n + 1)} {f : Fin (n + 1) → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F f) :
    ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
      d.IsNumberedDiagram ∧
      ∀ α : Fin F.numComponents → ℂ, (∀ j, ∀ k : ℤ, α j ≠ 2 * k + 1) →
        IsTypicalRenormalizedValue 2
          (d.colourStrands fun j => highestWeightModule 2 (α j))
          (-2 * I *
            exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 * (F.linkingMatrix j k : ℂ)) *
            w.potentialNumerator (fun p => ADO.alexanderLog (α (f p))) /
              (exp (ADO.alexanderLog (α (f (Fin.last n)))) -
                exp (-ADO.alexanderLog (α (f (Fin.last n)))))) := by
  obtain ⟨v, hv, hc, hd⟩ := h.exists_isNumberedDiagram
  refine ⟨_, hd, fun α hα => ?_⟩
  rw [← hv] at h
  have htop : topColours (α ∘ f ∘ Fin.rev) (v.map (Prod.map Fin.rev _root_.id) : BraidWord
      (n + 1)) =
      α ∘ f ∘ Fin.rev := by
    rw [topColours_comp, hc]
  have htop' : topColours (highestWeightModule 2 ∘ α ∘ f ∘ Fin.rev)
      (v.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        highestWeightModule 2 ∘ α ∘ f ∘ Fin.rev := by
    rw [topColours_comp, htop]
  rw [colourStrands_closeUp_cutClosure (fun j => highestWeightModule 2 (α j)) (f ∘ Fin.rev) _ hc
    htop', ← potentialNumerator_eq_of_ofWord_eq hv, ← h.adoInvariant_two hα]
  refine ⟨(α ∘ f ∘ Fin.rev) 0, mem_typicalParameters_two (hα _), _, ⟨Iso.refl _⟩, _, _,
    Relation.EqvGen.refl _, ADO.cutEndomorphism_cutClosure _ _ htop' htop, ?_⟩
  exact mul_comm _ _

end Canon.BraidGroup
