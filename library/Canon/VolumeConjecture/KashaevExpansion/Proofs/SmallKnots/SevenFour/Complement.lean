/-
The complement of the closures of a word of the knot 7₄.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Certificate.Core
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Certificate.Drilled
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Certificate.Path
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Certificate.Table
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Gluing

/-!
# The complement of a closure of the word of `7₄`

The word is `σ₁ σ₁ σ₂ σ₁⁻¹ σ₂ σ₂ σ₃ σ₂⁻¹ σ₃`.
It is the closed word of the grid diagram of the certificates, which lead to the table of
the gluing data.  So the complement of a closure of the word is the glued space of the
six tetrahedra.

## Main definitions

* `VolumeConjecture.Expansion.SevenFour.word`: the word.

## Main results

* `VolumeConjecture.Expansion.SevenFour.nonempty_homeomorph_gluing`
-/

noncomputable section

open scoped Manifold

namespace VolumeConjecture.Expansion.SevenFour

open Certificate

/-- A braid word with closure the knot `7₄`: `σ₁ σ₁ σ₂ σ₁⁻¹ σ₂ σ₂ σ₃ σ₂⁻¹ σ₃`. -/
def word : List (Fin (4 - 1) × Bool) :=
  [(0, true), (0, true), (1, true), (0, false), (1, true), (1, true), (2, true), (1, false),
    (2, true)]

/-- The table of the certificates is that of the data. -/
theorem matchesTable_idealTable : gluingData.matchesTable idealTable = true := by
  decide +kernel

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The complement of a closure of the word is the glued space of the data. -/
theorem nonempty_homeomorph_gluing
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) (u : ℂ) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ Quot (gluingData.gluing u).Glue) := by
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 110) (by omega)
    isPairHomeomorphic_full canConeOff_knot coversFaces_drilledFacets isPairHomeomorphic_reduced
    checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  exact SmallKnots.nonempty_homeomorph_gluing_of_grid numStrands_grid
    (closureWord_grid.trans (by decide +kernel)) ⟨e.trans f⟩ matchesTable_idealTable
    hw u

end VolumeConjecture.Expansion.SevenFour

end
