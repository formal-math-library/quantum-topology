/-
The complement of the closures of a word of the knot 7₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.Core
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.Drilled
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.Path
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.Table
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Gluing

/-!
# The complement of a closure of the word of `7₃`

The word is `σ₁ σ₁ σ₁ σ₁ σ₁ σ₂ σ₁⁻¹ σ₂`.
It is the closed word of the grid diagram of the certificates, which lead to the table of
the gluing data.  So the complement of a closure of the word is the glued space of the
five tetrahedra.

## Main results

* `VolumeConjecture.Expansion.SevenThree.nonempty_homeomorph_gluing`
-/

noncomputable section

open scoped Manifold

namespace VolumeConjecture.Expansion.SevenThree

open Certificate

/-- The table of the certificates is that of the data. -/
theorem matchesTable_idealTable : gluingData.matchesTable idealTable = true := by
  decide +kernel

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The complement of a closure of the word is the glued space of the data. -/
theorem nonempty_homeomorph_gluing
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk braidWord)) L₀) (u : ℂ) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ Quot (gluingData.gluing u).Glue) := by
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 92) (by omega)
    isPairHomeomorphic_full canConeOff_knot coversFaces_drilledFacets isPairHomeomorphic_reduced
    checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  exact SmallKnots.nonempty_homeomorph_gluing_of_grid numStrands_grid
    (closureWord_grid.trans (by decide +kernel)) ⟨e.trans f⟩ matchesTable_idealTable
    hw u

end VolumeConjecture.Expansion.SevenThree

end
