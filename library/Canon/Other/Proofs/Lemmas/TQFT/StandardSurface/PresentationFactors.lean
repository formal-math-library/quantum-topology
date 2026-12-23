import Canon.Other.Proofs.Lemmas.CharacterVariety.SurjectiveEndomorphism
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Fixing
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# Representations of the standard surface group live on the standard surface

The loops of the standard surface present its fundamental group onto, and that group is isomorphic
to the standard surface group, so every representation in `SL(2, ℂ)` of the presented group is one
of the fundamental group.

## Main results

* `Canon.StandardSurface.exists_comp_presentation`
-/

noncomputable section

open scoped Manifold MatrixGroups
open Canon.CharacterVariety Canon.CharacterVariety.CharacterRigidity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile

/-- Every representation of the standard surface group comes from one of the fundamental group of
the standard surface. -/
theorem exists_comp_presentation {g : ℕ} (σ : SurfaceGroup g →* SL(2, ℂ)) :
    ∃ σ' : FundamentalGroup (Surface g) (base g) →* SL(2, ℂ),
      σ'.comp (presentation g) = σ := by
  obtain ⟨e⟩ := QuantumRep.nonempty_mulEquiv_surfaceGroup (S := StandardCollar.surface g)
    (isSurfaceOfType g) (base g)
  obtain ⟨σ', hσ⟩ := exists_comp_eq_of_surjective
    (a := fun i => PresentedGroup.of (rels := {orientableWord g}) (finProdFinEquiv.symm i))
    (by
      rw [show Set.range (fun i => PresentedGroup.of (rels := {orientableWord g})
        (finProdFinEquiv.symm i)) = Set.range (PresentedGroup.of (rels := {orientableWord g}))
        from finProdFinEquiv.symm.surjective.range_comp
          (PresentedGroup.of (rels := {orientableWord g}))]
      exact PresentedGroup.closure_range_of _)
    (θ := e.toMonoidHom.comp (presentation g)) (e.surjective.comp presentation_surjective) σ
  exact ⟨σ'.comp e.toMonoidHom, hσ⟩

end Canon.StandardSurface

end
