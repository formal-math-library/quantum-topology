import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.ContinuousCuts

/-!
# Chains of cuts when regular levels do not exceed every bound

Families with chains of cuts model all families as soon as near each parameter some level is
regular and some level is regular above each regular one.  So it is enough that regular levels
exist inside a window.

## Main results

* `StableMappingClass.PositiveBoundary.isWeakEquivalence_forgetCuts_of_eventually`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter CobordismProgram
  CobordismProgram.CutsResolution CobordismProgram.Submanifolds CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {M : Type} (F : FamilyClass M) (R : ℝ → M → Prop)

/-- **Families with chains of cuts model all families**, when near each parameter of a family
some level is regular, and some level above each regular one.  In contrast to
`CobordismProgram.CutsResolution.isWeakEquivalence_forgetCuts`, regular levels need not exceed
every bound. -/
theorem isWeakEquivalence_forgetCuts_of_eventually
    (hex : ∀ {n : ℕ} (v : F.space _⦋n⦌) (z : TopologicalSimplex n), ∃ b, ∀ᶠ s in 𝓝 z, R b (v.1 s))
    (habove : ∀ {n : ℕ} (v : F.space _⦋n⦌) (z : TopologicalSimplex n) (lo : ℝ), R lo (v.1 z) →
      ∃ b, lo < b ∧ ∀ᶠ s in 𝓝 z, R b (v.1 s)) :
    Canon.IsWeakEquivalence (forgetCuts F R) := by
  have hmarked : Canon.IsWeakEquivalence (forgetMarks (regularAt F R)) := by
    refine isWeakEquivalence_forgetMarks _
      (.ofContinuous (fun u σ ↦ F.pull u σ) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl)
      (fun b _ _ x σ h s ↦ h _) (fun σ a b ha hb ↦ ?_) fun σ z ↦ ?_
    · rcases le_total a b with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
    · obtain ⟨b, hb⟩ := hex σ z
      obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hb
      exact ⟨b, O, hOo, hzO, fun x hx s ↦ hO _ (hx ⟨s, rfl⟩)⟩
  have hcuts : ∀ p, Canon.IsWeakEquivalence (forgetMarks (below F R p)) := fun p ↦ by
    refine isWeakEquivalence_forgetMarks _ (cutsPullback F R _)
      (fun b _ _ x σ h ↦ ⟨fun s ↦ h.1 _,
        h.2.preimage (TopologicalSimplex.continuous_affinePoint x)⟩)
      (fun σ a b ha hb ↦ ?_) fun σ z ↦ ?_
    · rcases le_total a b with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
    · obtain ⟨b, hlt, hb⟩ := habove ⟨fun s ↦ (σ.1 s).2, σ.2.2.2.2⟩ z ((σ.1 z).1 (Fin.last _))
        ((σ.2.2.2.1 z).2 _)
      have hlt' : ∀ᶠ s in 𝓝 z, (σ.1 s).1 (Fin.last _) < b :=
        ((continuous_apply _).comp σ.2.1).continuousAt.eventually_lt continuousAt_const hlt
      obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 (hb.and hlt')
      refine ⟨b, O, hOo, hzO, fun x hx ↦ ⟨fun s ↦
        ⟨(hO _ (hx ⟨s, rfl⟩)).1, (hO _ (hx ⟨s, rfl⟩)).2.le⟩, ?_⟩⟩
      convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun s hs ↦ (hO _ (hx ⟨s, rfl⟩)).2.ne hs
  let u : cutsBelowLevels F R ⟶ cutsSpaces F R :=
    { app := fun p ↦ forgetMarks (below F R p)
      naturality := fun _ _ _ ↦ rfl }
  have hu : Canon.IsWeakEquivalence (diag.map u) := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_diag_map u fun p ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hcuts p))
  have hw : Canon.IsWeakEquivalence (diag.map (forgetBelow F R)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_diag_map _ (isWeakEquivalence_forgetBelow F R))
  have : ∀ L, IsIso ((exchange F R).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z ↦ z.1.1) h)),
      fun y ↦ ⟨⟨(y.1.2, y.1.1), y.2⟩, rfl⟩⟩
  have : IsIso (exchange F R) := NatIso.isIso_of_isIso_app _
  have : ∀ L, IsIso ((levelChainsToMarked F R).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z ↦ z.1.1) h)),
      fun y ↦ ⟨⟨(y.1.2, y.1.1), y.2⟩, rfl⟩⟩
  have : IsIso (levelChainsToMarked F R) := NatIso.isIso_of_isIso_app _
  have e : exchange F R ≫ diag.map (forgetBelow F R) ≫ levelChainsToMarked F R ≫
      forgetMarks (regularAt F R) = diag.map u ≫ forgetCuts F R := rfl
  exact (Canon.IsWeakEquivalence.comp_iff_right hu).1
    (e ▸ (Canon.IsWeakEquivalence.of_isIso _).comp
      (hw.comp ((Canon.IsWeakEquivalence.of_isIso _).comp hmarked)))

end StableMappingClass.PositiveBoundary
