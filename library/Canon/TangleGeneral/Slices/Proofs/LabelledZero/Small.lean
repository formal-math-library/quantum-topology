import Canon.TangleGeneral.DimensionZero.Proofs.Small
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Coloured

/-!
# Small coloured configurations

A coloured configuration is small when it is small without its colours.  As for configurations
without colours, small coloured configurations include at each level by a weak equivalence.

## Main definitions and results

* `TangleGeneral.DimensionZero.colouredSmallSub X d`: the small coloured configurations.
* `TangleGeneral.DimensionZero.isWeakEquivalence_colouredSmallSub_ι_app`: they suffice.
-/

open CategoryTheory Simplicial Opposite
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

variable (X : Type) [TopologicalSpace X] (d : ℕ)

/-- The coloured configurations that are small without their colours. -/
def colouredSmallSub : Local.Sub (coloured X d) :=
  Local.Sub.preimage (colouredForget X d) (smallSub d)

variable {X d}

/-- **Small coloured configurations suffice**: at each level their inclusion is a weak
equivalence. -/
theorem isWeakEquivalence_colouredSmallSub_ι_app (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((colouredSmallSub X d).ι.app K) :=
  (colouredPullback K).isWeakEquivalence_of_local (A := (colouredSmallSub X d).set K)
    (fun x σ h => Eq.mpr (congrArg Labelled.IsSmall (Coloured.uncolour_pull x σ))
      (Labelled.isSmall_pull x h)) fun n σ => by
      obtain ⟨δ, hδ, h⟩ :=
        (Coloured.uncolour (show Coloured X K.unop n from σ)).exists_isSmall_pull
      exact ⟨δ, hδ, fun m x hx =>
        Eq.mpr (congrArg Labelled.IsSmall (Coloured.uncolour_pull x σ)) (h m x hx)⟩

end TangleGeneral.DimensionZero
