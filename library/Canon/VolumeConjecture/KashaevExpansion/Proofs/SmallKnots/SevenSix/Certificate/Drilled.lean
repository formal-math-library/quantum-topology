import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Certificate.DrilledData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Coning off the knot `7₆`

The halvings may be coned off, and the facets given for the result have its faces.
-/

namespace VolumeConjecture.Expansion.SevenSix.Certificate

open Canon.FacetComplex

/-- Coning off is allowed. -/
theorem canConeOff_knot :
    canConeOff 102 2 knotMask midpointMask fullFacets fullEdges halvedFacets halvings
      halvingWitness = true :=
  PathKernel.canConeOff_of_check (by decide +kernel)

/-- These facets have the faces of the coned-off complex. -/
theorem coversFaces_drilledFacets :
    coversFaces (coneFacets 2 knotMask midpointMask halvedFacets) drilledFacets coneInDrilled =
        true ∧
      coversFaces drilledFacets (coneFacets 2 knotMask midpointMask halvedFacets) drilledInCone =
        true :=
  ⟨coversFaces_of_checkFaces (by decide +kernel), coversFaces_of_checkFaces (by decide +kernel)⟩

end VolumeConjecture.Expansion.SevenSix.Certificate
