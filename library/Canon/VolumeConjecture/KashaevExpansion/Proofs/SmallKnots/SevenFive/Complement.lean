/-
The complement of the closures of a word of the knot 7₅.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Cases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Certificate.Core
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Certificate.Drilled
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Certificate.Path
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Certificate.Table
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Gluing
import Canon.Lemmas.Braid.CyclicRewrite

/-!
# The complement of a closure of the word of `7₅`

The word is `σ₂ σ₂ σ₁ σ₁ σ₁ σ₁ σ₂ σ₁⁻¹`.
Turned and with all crossings changed, it is the closed word of the grid diagram of the
certificates, which lead to the table of the gluing data.  So the complement of a
closure of the word is the glued space of the seven tetrahedra.

## Main definitions

* `VolumeConjecture.Expansion.SevenFive.word`: the word.

## Main results

* `VolumeConjecture.Expansion.SevenFive.nonempty_homeomorph_gluing`
-/

noncomputable section

open scoped Manifold

namespace VolumeConjecture.Expansion.SevenFive

open Certificate

/-- A braid word with closure the knot `7₅`: `σ₂ σ₂ σ₁ σ₁ σ₁ σ₁ σ₂ σ₁⁻¹`. -/
def word : List (Fin (3 - 1) × Bool) :=
  [(1, true), (1, true), (0, true), (0, true), (0, true), (0, true), (1, true), (0, false)]

/-- The table of the certificates is that of the data. -/
theorem matchesTable_idealTable : gluingData.matchesTable idealTable = true := by
  decide +kernel

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The complement of a closure of the word is the glued space of the data. -/
theorem nonempty_homeomorph_gluing
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk word)) L₀) (u : ℂ) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ Quot (gluingData.gluing u).Glue) := by
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 112) (by omega)
    isPairHomeomorphic_full canConeOff_knot coversFaces_drilledFacets isPairHomeomorphic_reduced
    checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  obtain ⟨a⟩ := SmallKnots.nonempty_homeomorph_complement_mirror L₀
  obtain ⟨b⟩ := SmallKnots.nonempty_homeomorph_gluing_of_grid numStrands_grid
    (closureWord_grid.trans (by decide +kernel)) ⟨e.trans f⟩ matchesTable_idealTable
    ((isClosure_mirror (w := word.map fun x => (x.1, !x.2))
      (by simpa [List.map_map, Function.comp_def] using hw)).rotate 2) u
  exact ⟨a.trans b⟩

end VolumeConjecture.Expansion.SevenFive

end
