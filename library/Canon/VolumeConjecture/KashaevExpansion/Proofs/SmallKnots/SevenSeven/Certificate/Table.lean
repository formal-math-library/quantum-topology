import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.TableData
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FacetTableKernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel

/-!
# From the reduced complex to ideal tetrahedra: `7₇`

The reduced complex less its cone vertex is a space of glued tetrahedra, which checked moves turn
into eight tetrahedra with all corners ideal.
-/

namespace VolumeConjecture.Expansion.SevenSeven.Certificate

open Canon.GluedTetrahedra

/-- The table fits the reduced complex. -/
theorem checkFacets_reduced :
    checkFacets 134 4 reducedFacets vertexLists reducedTable = true :=
  FacetKernel.checkFacets_of_packed (by decide +kernel)

/-- Step 1 is allowed and gives this result. -/
theorem tableStep1 : checkMoves tableMoves1 reducedTable tableAfter1 = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem tableStep2 : checkMoves tableMoves2 tableAfter1 tableAfter2 = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem tableStep3 : checkMoves tableMoves3 tableAfter2 tableAfter3 = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem tableStep4 : checkMoves tableMoves4 tableAfter3 idealTable = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem nonempty_homeomorph_idealTable :
    Nonempty (Space reducedTable ≃ₜ Space idealTable) := by
  obtain ⟨e1⟩ := nonempty_homeomorph_of_checkMoves tableStep1
  obtain ⟨e2⟩ := nonempty_homeomorph_of_checkMoves tableStep2
  obtain ⟨e3⟩ := nonempty_homeomorph_of_checkMoves tableStep3
  obtain ⟨e4⟩ := nonempty_homeomorph_of_checkMoves tableStep4
  exact ⟨((e1.trans e2).trans e3).trans e4⟩

end VolumeConjecture.Expansion.SevenSeven.Certificate
