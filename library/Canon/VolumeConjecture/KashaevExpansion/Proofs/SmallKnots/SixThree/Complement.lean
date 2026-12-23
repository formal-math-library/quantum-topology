/-
The complement of the closures of a word of the knot 6₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.Core
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.Drilled
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.Path
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.Table
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Gluing
import Canon.Lemmas.Braid.CyclicRewrite

/-!
# The complement of a closure of the word of `6₃`

The word is `σ₂ σ₂ σ₁⁻¹ σ₁⁻¹ σ₂ σ₁⁻¹`.
Turned, it is the closed word of the grid diagram of the certificates, which lead to the table of
the gluing data.  So the complement of a closure of the word is the glued space of the
six tetrahedra.

## Main results

* `VolumeConjecture.Expansion.SixThree.nonempty_homeomorph_gluing`
-/

noncomputable section

open scoped Manifold

namespace VolumeConjecture.Expansion.SixThree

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
    (hw.rotate 2) u

end VolumeConjecture.Expansion.SixThree

end
