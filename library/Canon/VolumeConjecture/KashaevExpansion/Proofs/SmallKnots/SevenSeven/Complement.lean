/-
The complement of the closures of a word of the knot 7₇.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Cases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.Core
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.Drilled
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.Path
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.Table
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Gluing

/-!
# The complement of a closure of the word of `7₇`

The word is `σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹`.
With all crossings changed, it is the closed word of the grid diagram of the certificates, which
lead to the table of the gluing data.  So the complement of a closure is the glued space of the
eight tetrahedra.

## Main definitions

* `VolumeConjecture.Expansion.SevenSeven.word`: the word.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.nonempty_homeomorph_gluing`
-/

noncomputable section

open scoped Manifold

namespace VolumeConjecture.Expansion.SevenSeven

open Certificate

/-- A braid word with closure the knot `7₇`: `σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹`. -/
def word : List (Fin (4 - 1) × Bool) :=
  [(0, false), (1, true), (0, false), (1, true), (2, false), (1, true), (2, false)]

/-- The table of the certificates is that of the data. -/
theorem matchesTable_idealTable : gluingData.matchesTable idealTable = true := by
  decide +kernel

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The complement of a closure of the word is the glued space of the data. -/
theorem nonempty_homeomorph_gluing
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) (u : ℂ) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ Quot (gluingData.gluing u).Glue) := by
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 134) (by omega)
    isPairHomeomorphic_full canConeOff_knot coversFaces_drilledFacets isPairHomeomorphic_reduced
    checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  obtain ⟨a⟩ := SmallKnots.nonempty_homeomorph_complement_mirror L₀
  obtain ⟨b⟩ := SmallKnots.nonempty_homeomorph_gluing_of_grid numStrands_grid
    (closureWord_grid.trans (by decide +kernel)) ⟨e.trans f⟩ matchesTable_idealTable
    ((isClosure_mirror (w := word.map fun x => (x.1, !x.2))
      (by simpa [List.map_map, Function.comp_def] using hw))) u
  exact ⟨a.trans b⟩

end VolumeConjecture.Expansion.SevenSeven

end
