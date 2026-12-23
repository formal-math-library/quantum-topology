import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Simply connected coverings are regular

The homeomorphisms over the base of a simply connected, locally path connected covering space act
freely and transitively on the fibres, so the covering is the quotient by them.

## Main results

* `Canon.isQuotientCoveringMap_deckTransformations`
-/

noncomputable section

open Topology

namespace Canon

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The homeomorphisms of the total space over the base. -/
def deckTransformations (p : E → X) : Subgroup (E ≃ₜ E) where
  carrier := {h | ∀ e, p (h e) = p e}
  mul_mem' {g h} hg hh e := (hg (h e)).trans (hh e)
  one_mem' _ := rfl
  inv_mem' {g} hg e := by
    have := hg (g.symm e)
    rw [g.apply_symm_apply] at this
    exact this.symm

instance (p : E → X) : MulAction (deckTransformations p) E where
  smul h e := h.1 e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}

/-- A deck transformation of a simply connected covering takes any point to any other over the same
point. -/
theorem exists_deckTransformation_apply_eq (hp : IsCoveringMap p) {e₁ e₂ : E} (he : p e₁ = p e₂) :
    ∃ g : deckTransformations p, g • e₂ = e₁ := by
  obtain ⟨F, ⟨hF, hFp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₂ e₁ he
  obtain ⟨G, ⟨hG, hGp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₁ e₂ he.symm
  have hFG : ∀ y, p (F y) = p y := congrFun hFp
  have hGF : ∀ y, p (G y) = p y := congrFun hGp
  have h1 : G ∘ F = id := hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
    (funext fun y => (hGF _).trans (hFG y)) e₂ (by simp [hF, hG])
  have h2 : F ∘ G = id := hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
    (funext fun y => (hFG _).trans (hGF y)) e₁ (by simp [hF, hG])
  exact ⟨⟨⟨⟨F, G, congrFun h1, congrFun h2⟩, F.continuous, G.continuous⟩, hFG⟩, hF⟩

/-- A surjective covering map with simply connected, locally path connected total space is the
quotient by the deck transformations. -/
theorem isQuotientCoveringMap_deckTransformations (hp : IsCoveringMap p)
    (hs : Function.Surjective p) : IsQuotientCoveringMap p (deckTransformations p) := by
  have hcont : ∀ h : deckTransformations p, Continuous fun e : E => h • e := fun h => h.1.continuous
  refine (isQuotientCoveringMap_iff_isCoveringMap_and p _).2
    ⟨hp, hs, ⟨hcont⟩, ⟨fun g g' e he => ?_⟩, fun {e₁ e₂} => ⟨fun he => ?_, ?_⟩⟩
  · refine Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq (hcont g) (hcont g')
      (funext fun y => (g.2 y).trans (g'.2 y).symm) e he)))
  · exact exists_deckTransformation_apply_eq hp he
  · rintro ⟨g, rfl⟩
    exact g.2 e₂

end Canon

end
