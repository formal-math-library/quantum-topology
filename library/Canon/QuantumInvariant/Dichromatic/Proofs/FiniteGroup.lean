/-
Proof that the dichromatic invariant of a finite group counts homomorphisms of the fundamental
group.
-/
import Canon.Lemmas.Braid.ClosureGroup
import Canon.Lemmas.TensorCat.MignardSchauenburg.CenterTraces
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.QuantumInvariant.Dichromatic.Proofs.GroupCount

/-!
# The untwisted Dijkgraaf–Witten model as a dichromatic invariant

The value of a presentation is a number of colourings of the strands of a framed closure, and
the group of a framed closure is read on its word, so this is the number of homomorphisms from
the fundamental group of the presented manifold.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold ContDiff

noncomputable section

namespace Dichromatic

/-- Proof of `Dichromatic.isInvariant_iff_card_hom_fundamentalGroup`.

Route: Bärenz and Barrett rewrite the diagram: a 1-handle becomes a projection to invariant
vectors, a 2-handle the trace of its relation word in the regular representation. Here the closed
braid acts on the regular object of `Z(Vec_G)` by a permutation of a basis, whose trace counts the
colourings (`Dichromatic.isInvariant_iff_card_hom_of_closureGroup`), and the fundamental group is
computed by van Kampen's theorem from the hollow ball, the handles and the Artin presentation of
the group of the link (`Braid.IsFramedClosure.exists_mulEquiv_peripheral`). -/
theorem isInvariant_iff_card_hom_fundamentalGroup_proved (G : Type) [Group G] [Finite G] :
    ∃ hC : IsTwist (Iso.refl (𝟭 (FDRep ℂ G))),
      letI : PivotalCategoryB (FDRep ℂ G) := twistPivotal (Iso.refl _) hC
      IsModular ℂ (doubleTwist ℂ G) ∧
        (∀ Y : DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)), Simple Y →
          ∃ n : ℕ, 0 < n ∧ ribbonScalarDim ℂ (doubleTwist ℂ G) Y = n) ∧
        kirbyDim ℂ (FDRep ℂ G) = Nat.card G ∧
        premodularDim ℂ (doubleTwist ℂ G) = (Nat.card G : ℂ) ^ 2 ∧
        (∃ (F : FDRep ℂ G ⥤ DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)))
            (_ : F.Monoidal), IsUnitDegreeInclusion F) ∧
        ∀ (F : FDRep ℂ G ⥤ DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)))
          [F.Monoidal], IsUnitDegreeInclusion F →
          ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
            [ConnectedSpace M] (o : Manifold.Orientation (𝓡 4) M) (x : M) (z : ℂ),
            IsInvariant ℂ (doubleTwist ℂ G) F M o z ↔
              z = (Nat.card G : ℂ) *
                ((Nat.card (FundamentalGroup M x →* G) : ℂ) / (Nat.card G : ℂ)) := by
  refine ⟨isTwist_refl_of_symmetric, isModular_doubleTwist ℂ G, fun Y hY =>
    ⟨_, Fintype.card_pos_iff.2 (have := hY; VecG.nonempty_centerι_of_simple Y),
      ribbonScalarDim_doubleTwist Y⟩,
    kirbyDim_fdRep _, premodularDim_doubleTwist ℂ G, exists_isUnitDegreeInclusion ℂ G, ?_⟩
  intro F _ hF M _ _ _ _ _ _ _ o x z
  refine isInvariant_iff_card_hom_of_closureGroup (fun he T hT x' => ?_) _ hF M o x z
  obtain ⟨θ, h1, h2⟩ := he.exists_mulEquiv_peripheral T hT x'
  exact ⟨θ, h1, fun i γ hγ k hk Ψ => h2 i γ hγ k hk G Ψ⟩

end Dichromatic

end
