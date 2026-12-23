import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.DrilledData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Coning off the knot `6₃`

The halvings may be coned off, and the facets given for the result have its faces.
-/

namespace VolumeConjecture.Expansion.SixThree.Certificate

open Canon.FacetComplex

/-- Coning off is allowed. -/
theorem canConeOff_knot :
    canConeOff 92 0 knotMask midpointMask fullFacets fullEdges halvedFacets halvings
      halvingWitness = true :=
  PathKernel.canConeOff_of_check (by decide +kernel)

/-- These facets have the faces of the coned-off complex. -/
theorem coversFaces_drilledFacets :
    coversFaces (coneFacets 0 knotMask midpointMask halvedFacets) drilledFacets coneInDrilled =
        true ∧
      coversFaces drilledFacets (coneFacets 0 knotMask midpointMask halvedFacets) drilledInCone =
        true :=
  ⟨coversFaces_of_checkFaces (by decide +kernel), coversFaces_of_checkFaces (by decide +kernel)⟩

end VolumeConjecture.Expansion.SixThree.Certificate
