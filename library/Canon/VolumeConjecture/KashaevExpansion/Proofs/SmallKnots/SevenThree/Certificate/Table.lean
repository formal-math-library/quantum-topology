import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.TableData
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FacetTableKernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel

/-!
# From the reduced complex to ideal tetrahedra: `7₃`

The reduced complex less its cone vertex is a space of glued tetrahedra, which checked moves turn
into five tetrahedra with all corners ideal.
-/

namespace VolumeConjecture.Expansion.SevenThree.Certificate

open Canon.GluedTetrahedra

/-- The table fits the reduced complex. -/
theorem checkFacets_reduced :
    checkFacets 92 2 reducedFacets vertexLists reducedTable = true :=
  FacetKernel.checkFacets_of_packed (by decide +kernel)

/-- Step 1 is allowed and gives this result. -/
theorem tableStep1 : checkMoves tableMoves1 reducedTable tableAfter1 = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem tableStep2 : checkMoves tableMoves2 tableAfter1 tableAfter2 = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem tableStep3 : checkMoves tableMoves3 tableAfter2 idealTable = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem nonempty_homeomorph_idealTable :
    Nonempty (Space reducedTable ≃ₜ Space idealTable) := by
  obtain ⟨e1⟩ := nonempty_homeomorph_of_checkMoves tableStep1
  obtain ⟨e2⟩ := nonempty_homeomorph_of_checkMoves tableStep2
  obtain ⟨e3⟩ := nonempty_homeomorph_of_checkMoves tableStep3
  exact ⟨(e1.trans e2).trans e3⟩

end VolumeConjecture.Expansion.SevenThree.Certificate
