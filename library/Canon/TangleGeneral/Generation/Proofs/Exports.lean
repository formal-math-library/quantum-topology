import Canon.TangleGeneral.Generation.Proofs.CentredStep

/-!
# The minima and the maxima are attached by cells

Let a centred step over the marked curves without horizontal points include locally in those
with minima, and one over those with minima include locally in those with extrema.  When the new
families of each slot are read by weak equivalences, each of these classes is the previous one
with a cell with parameters attached along its boundary, up to a local map.

## Main results

* `TangleGeneral.Generation.IsAttached.comp_isLocal`: attaching up to a further local map.
* `TangleGeneral.Generation.isAttached_minimaCurves`: the minima are attached to the regular
  curves by cells with parameters.
* `TangleGeneral.Generation.isAttached_maximaCurves`: the maxima are attached to the minima by
  cells with parameters.
-/

open CategoryTheory MonoidalCategory Limits
open TangleGeneral.Local (Diagram Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

/-- An attachment followed by a local map is an attachment. -/
theorem IsAttached.comp_isLocal {N : ℕ} {A B V W U : Diagram N} {i : A ⟶ B} {b : A ⟶ V}
    {c : B ⟶ W} {j : V ⟶ W} (h : IsAttached i b c j) {e : W ⟶ U} (he : IsLocal e) :
    IsAttached i b (c ≫ e) (j ≫ e) := by
  refine ⟨by rw [reassoc_of% h.comm], ?_⟩
  have : pushout.desc (j ≫ e) (c ≫ e) (by rw [reassoc_of% h.comm]) =
      pushout.desc j c h.comm ≫ e := by
    refine pushout.hom_ext ?_ ?_
    · exact (pushout.inl_desc _ _ _).trans (pushout.inl_desc_assoc _ _ _ _).symm
    · exact (pushout.inr_desc _ _ _).trans (pushout.inr_desc_assoc _ _ _ _).symm
  exact this ▸ h.isLocal_desc.comp he

variable {k : ℕ} {W : Sub (Marked k)} {S R : SSet.{0}} (φ : cellWith k S ⟶ Marked k)
  (hφ : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith k S).obj K).obj L), W.Mem ((φ.app K).app L z))
  (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)

section Minima

variable (h : IsCentredStep isExactCondition_noPoint W)
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ (regularCurves k).Mem
    ((φ.app (Opposite.op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)))
  (r : ∀ K, (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ R)

include hφ hρ hcell in
/-- **The minima are attached by cells.** For a centred step over the regular curves which
includes locally in the minima and is read at each slot by weak equivalences, the minima are the
regular curves with the cell with parameters attached along its boundary, up to a local map. -/
theorem isAttached_minimaCurves (hW : W ≤ minimaCurves k) (hloc : IsLocal (Sub.homOfLE hW))
    (hr : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K),
      Canon.IsWeakEquivalence ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ r K))
    (hread : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (z : ((cellWith k S).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L),
        (r K).app L ⟨_, hz⟩ = ρ.app L z.2) :
    IsAttached (cellBoundaryWithι k S)
      (attachingMap φ
        (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_noPoint) φ hcell))
      (Sub.lift φ W hφ ≫ Sub.homOfLE hW) (Sub.homOfLE (regularCurves_le_minimaCurves k)) :=
  (h.isAttached φ hφ hcell ρ hρ r hr hread).comp_isLocal hloc

end Minima

section Maxima

variable (h : IsCentredStep isExactCondition_minimumPoint W)
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ (minimaCurves k).Mem
    ((φ.app (Opposite.op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)))
  (r : ∀ K, (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ R)

include hφ hρ hcell in
/-- **The maxima are attached by cells.** For a centred step over the minima which includes
locally in the extrema and is read at each slot by weak equivalences, the extrema are the minima
with the cell with parameters attached along its boundary, up to a local map. -/
theorem isAttached_maximaCurves (hW : W ≤ maximaCurves k) (hloc : IsLocal (Sub.homOfLE hW))
    (hr : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K),
      Canon.IsWeakEquivalence ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ r K))
    (hread : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (z : ((cellWith k S).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L),
        (r K).app L ⟨_, hz⟩ = ρ.app L z.2) :
    IsAttached (cellBoundaryWithι k S)
      (attachingMap φ
        (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_minimumPoint) φ hcell))
      (Sub.lift φ W hφ ≫ Sub.homOfLE hW) (Sub.homOfLE (minimaCurves_le_maximaCurves k)) :=
  (h.isAttached φ hφ hcell ρ hρ r hr hread).comp_isLocal hloc

end Maxima

end TangleGeneral.Generation
