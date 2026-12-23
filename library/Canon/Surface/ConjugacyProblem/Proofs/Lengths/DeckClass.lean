/-
Deck transformations of lifts of loops as classes.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Crossings
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves

/-!
# Deck transformations and classes

For a simply connected covering there is an isomorphism of the deck group with the opposite of the
fundamental group under which a deck transformation moving a lift of a loop by a period is an
element that the loop represents.

## Main results

* `NormalSurfaces.Conjugacy.exists_deckEquiv`: the isomorphism.
-/

noncomputable section

open Set Function Topology Canon
open scoped unitInterval

namespace NormalSurfaces.Conjugacy

/-- The deck group of a simply connected covering is the opposite fundamental group, and a loop
represents the element of the deck transformation of each of its lifts. -/
theorem exists_deckEquiv {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (e₀ : E) :
    ∃ Φ : Canon.deckTransformations p ≃* (FundamentalGroup X (p e₀))ᵐᵒᵖ,
      ∀ (γ : C(ℝ, E)) (g : Canon.deckTransformations p), (∀ t, γ (t + 1) = g • γ t) →
        LoopRepresents (fun t => p (γ t)) (Φ g).unop := by
  obtain ⟨D, Φ, hD, hchar⟩ := hp.exists_deck_mulEquiv_fundamentalGroup e₀
  have heq : Canon.deckTransformations p = D := by
    ext φ
    rw [hD]
    exact ⟨fun h => funext h, fun h => congrFun h⟩
  refine ⟨(MulEquiv.subgroupCongr heq).trans Φ, fun γ g hg => ?_⟩
  let α : Path e₀ (γ 0) := PathConnectedSpace.somePath _ _
  let β : Path (γ 0) (g.1 (γ 0)) :=
    { toFun := fun t => γ t
      continuous_toFun := γ.continuous.comp continuous_subtype_val
      source' := rfl
      target' := by
        show γ ((1 : I) : ℝ) = g • γ 0
        rw [← hg, zero_add]
        rfl }
  let Γ : Path e₀ (g.1 e₀) := (α.trans β).trans (α.map g.1.continuous).symm
  let ℓ : Path (p (γ 0)) (p (γ 0)) :=
    (β.map hp.continuous).cast rfl (g.2 (γ 0)).symm
  let q : Path (p e₀) (p (γ 0)) := α.map hp.continuous
  have hΓ : ∀ t, ((q.trans ℓ).trans q.symm) t = p (Γ t) := fun t => by
    simp only [Γ, ℓ, q, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
      Function.comp_apply]
    split_ifs
    · rfl
    · rfl
    · exact (g.2 _).symm
  exact ⟨ℓ, q, fun t => rfl, hchar (MulEquiv.subgroupCongr heq g) Γ _ hΓ⟩

end NormalSurfaces.Conjugacy

end
