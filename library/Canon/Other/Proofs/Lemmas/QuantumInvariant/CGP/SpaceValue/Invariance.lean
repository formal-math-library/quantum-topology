import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledClosureValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.IsotopyColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing

/-!
# The value of a closed graph in space exists and is invariant under isotopy

A closed graph is isotopic to a drawing, and drawings of isotopic graphs are of equivalent
diagrams, whose renormalised values agree. So a graph with a strand of projective colour has
exactly one value, the same for isotopic graphs.

## Main results

* `Canon.SpaceRibbonGraph.exists_hasValue`, `Canon.SpaceRibbonGraph.HasValue.unique`
* `Canon.SpaceRibbonGraph.value_eq_of_isIsotopic`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule RenormalizedInvariant ModifiedTraceConstruction Skein

variable {r : ℕ} [r.AtLeastTwo]

/-- Renormalised values of equivalent diagrams at projective colours are equal. -/
theorem eq_of_isProjectiveRenormalizedValue_of_equivalent
    {d d' : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} (h : SlicedTangle.Equivalent d d')
    {x y : ℂ} (hx : IsProjectiveRenormalizedValue r d x)
    (hy : IsProjectiveRenormalizedValue r d' y) : x = y := by
  have key : ∀ {e : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} {z : ℂ},
      IsProjectiveRenormalizedValue r e z → IsLevelValue (typicalTrace r) e z := fun {e z} hz => by
    obtain ⟨t, ht, hd, V, hV, T, hT, rfl⟩ := hz
    rw [eq_projectiveTrace ht hd]
    exact isLevelValue_of_isRenormalizedValue (SlicedTangle.respectsCouponMoves id couponColour)
      (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace
      ⟨V, generated_of_projective V, T, hT, rfl⟩
  exact isLevelValue_unique isModifiedTrace_typicalTrace
    ((isLevelValue_iff_of_equivalent (SlicedTangle.respectsCouponMoves id couponColour)
      (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace h x).1 (key hx)) (key hy)

namespace SpaceRibbonGraph

variable {G G' : SpaceRibbonGraph r}

/-- Isotopy keeps the strands of projective colour. -/
theorem hasProjectiveStrand_iff_of_isIsotopic (h : G.IsIsotopic G') :
    G.HasProjectiveStrand ↔ G'.HasProjectiveStrand := by
  constructor <;> rintro ⟨e, he⟩
  · obtain ⟨e', he'⟩ := (h.exists_strandColour_eq_iff _).1 ⟨e, rfl⟩
    exact ⟨e', he' ▸ he⟩
  · obtain ⟨e', he'⟩ := (h.exists_strandColour_eq_iff _).2 ⟨e, rfl⟩
    exact ⟨e', he' ▸ he⟩

/-- A graph with a strand of projective colour has a value. -/
theorem exists_hasValue (G : SpaceRibbonGraph r) (h : G.HasProjectiveStrand) :
    ∃ x, G.HasValue x := by
  obtain ⟨G', d, hG, hd⟩ := RibbonLevel.exists_isIsotopic_isDrawing G
  obtain ⟨e, he⟩ := (hasProjectiveStrand_iff_of_isIsotopic hG).1 h
  obtain ⟨x, hx, a, ha, hac⟩ := RibbonLevel.exists_end_of_isDrawing hd e
  obtain ⟨v, hv⟩ := exists_isProjectiveRenormalizedValue d ⟨x, hx, a, ha, by rwa [hac]⟩
  exact ⟨v, G', d, hG, hd, hv⟩

/-- Isotopic graphs have the same values. -/
theorem hasValue_iff_of_isIsotopic (h : G.IsIsotopic G') (x : ℂ) :
    G.HasValue x ↔ G'.HasValue x :=
  ⟨fun ⟨H, d, hH, hd⟩ => ⟨H, d, .trans _ _ _ (.symm _ _ h) hH, hd⟩,
    fun ⟨H, d, hH, hd⟩ => ⟨H, d, .trans _ _ _ h hH, hd⟩⟩

/-- A graph has at most one value. -/
theorem HasValue.unique {x y : ℂ} (hx : G.HasValue x) (hy : G.HasValue y) : x = y := by
  obtain ⟨A, d, hA, hd, hdx⟩ := hx
  obtain ⟨B, e, hB, he, hey⟩ := hy
  exact eq_of_isProjectiveRenormalizedValue_of_equivalent
    (RibbonLevel.equivalent_of_isIsotopic_of_isDrawing (.trans _ _ _ (.symm _ _ hA) hB) hd he)
    hdx hey

/-- The value of a graph is the one it has. -/
theorem HasValue.value_eq {x : ℂ} (hx : G.HasValue x) : G.value = x := by
  have h : ∃ x, G.HasValue x := ⟨x, hx⟩
  rw [value, dif_pos h]
  exact h.choose_spec.unique hx

/-- Isotopic graphs have the same value. -/
theorem value_eq_of_isIsotopic (h : G.IsIsotopic G') : G.value = G'.value := by
  by_cases hG : ∃ x, G.HasValue x
  · obtain ⟨x, hx⟩ := hG
    rw [hx.value_eq, ((hasValue_iff_of_isIsotopic h x).1 hx).value_eq]
  · have hG' : ¬ ∃ x, G'.HasValue x := fun ⟨x, hx⟩ =>
      hG ⟨x, (hasValue_iff_of_isIsotopic h x).2 hx⟩
    rw [value, value, dif_neg hG, dif_neg hG']

end SpaceRibbonGraph

end Canon

end
