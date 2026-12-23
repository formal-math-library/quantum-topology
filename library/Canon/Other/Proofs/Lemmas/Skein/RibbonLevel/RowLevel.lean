import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Beside
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DiagramStops
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Drawing

/-!
# The level of a row

The points of a standard row, read as a level, are listed from left to right.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein.RibbonLevel

open RibbonGraphCategory

universe u

variable {V : Type u} {X : SkeinObject V (𝓡 2) Plane}

/-- The ends of a row are listed from left to right. -/
lemma levelEnds_objectLevel (hX : IsRow X) : levelEnds (objectEnd X) (objectLevel X) = rowEnds X :=
    by
  rw [levelEnds, listing_eq_finRange (isLevel_objectLevel X) hX.1, rowEnds, List.ofFn_eq_map]
  rfl

end Canon.Skein.RibbonLevel

end
