import Canon.TangleGeneral.DimensionZero.Proofs.Small

/-!
# Configurations with few curves

The small configurations with at most `r` curves form a subdiagram of the small configurations.

## Main definitions

* `TangleGeneral.DimensionZero.fewSub d r`: at most `r` curves.

## Main results

* `TangleGeneral.DimensionZero.mem_fewSub_one`: at most one curve is all that is asked for `r = 1`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d r : ℕ}

/-- The small configurations with at most `r` curves. -/
def fewSub (d r : ℕ) : Local.Sub (labelled d) :=
  Local.Sub.ofMem (fun {_ _} σ => Labelled.IsSmall σ ∧ σ.points.card ≤ r)
    (fun _ σ h => ⟨Labelled.isSmall_pull _ h.1, (Labelled.card_pull _ σ).trans_le h.2⟩)
    fun g _ σ h => ⟨Labelled.isSmall_reindex g.unop h.1,
      (Labelled.card_reindex_le g.unop σ).trans h.2⟩

/-- Configurations with few curves are small. -/
theorem fewSub_le_smallSub (d r : ℕ) : fewSub d r ≤ smallSub d :=
  fun _ _ _ h => h.1

/-- For one curve smallness is automatic. -/
theorem mem_fewSub_one {K : (Fin d → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((labelled d).obj K).obj l) :
    (fewSub d 1).Mem σ ↔ (Labelled.points σ).card ≤ 1 :=
  ⟨fun h => h.2, fun h => ⟨Labelled.isSmall_of_card_le_one h, h⟩⟩

end TangleGeneral.DimensionZero
