/-
The change of a ribbon structure by a monoidal automorphism of the identity functor.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.TensorCat.RibbonStructure

/-!
# Ribbon structures on a braided monoidal category

The monoidal automorphisms `ψ` of the identity functor with `ψ² = 1` act on the ribbon structures of
a braided monoidal category with duals, and any two ribbon structures differ by exactly one of them.

* `Published3.ribbonStructureMul`: the ribbon structure with the twist `θ ∘ ψ`.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

omit [BraidedCategory C] in
/-- A monoidal automorphism of the identity functor that is its own inverse commutes with duals:
`(ψ_X)^* = ψ_{X^*}`. -/
theorem rightAdjointMate_app {ψ : 𝟭 C ≅ 𝟭 C}
    (hψ : ∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y)
    (h₂ : ψ ≪≫ ψ = Iso.refl (𝟭 C)) (X : C) : (ψ.hom.app X)ᘁ = ψ.hom.app (Xᘁ : C) := by
  have h2 : ∀ Y : C, (ψ.hom.app Y : Y ⟶ Y) ≫ (ψ.hom.app Y : Y ⟶ Y) = 𝟙 Y := fun Y =>
    congrArg (fun φ : 𝟭 C ≅ 𝟭 C => φ.hom.app Y) h₂
  have h1 : ψ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
    have h := ψ.hom.naturality (λ_ (𝟙_ C)).hom
    change (λ_ (𝟙_ C)).hom ≫ ψ.hom.app (𝟙_ C) = ψ.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom at h
    rw [hψ] at h
    exact (cancel_epi (λ_ (𝟙_ C)).hom).1
      (h.trans ((tensorHom_comp_leftUnitor_unit _ _).trans (congrArg _ (h2 (𝟙_ C)))))
  have h : (ψ.hom.app (Xᘁ : C) ⊗ₘ ψ.hom.app X) ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    have h := ψ.hom.naturality (ε_ X (Xᘁ : C))
    change ε_ X (Xᘁ : C) ≫ ψ.hom.app (𝟙_ C) = ψ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ : C) at h
    rw [← hψ, ← h, h1]
    exact Category.comp_id _
  have key : ∀ (f : X ⟶ X) (g : (Xᘁ : C) ⟶ Xᘁ), f ≫ f = 𝟙 X →
      (g ⊗ₘ f) ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) → fᘁ = g := fun f g hf h => by
    have h' : fᘁ ▷ X ≫ ε_ X (Xᘁ : C) = g ▷ X ≫ ε_ X (Xᘁ : C) := by
      rw [rightAdjointMate_comp_evaluation]
      conv_lhs => rw [← h, tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, hf,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have e := congrArg (tensorRightHomEquiv (Xᘁ : C) X (Xᘁ : C) (𝟙_ C)) h'
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation] at e
    exact (cancel_mono (λ_ (Xᘁ : C)).inv).1 e
  exact key _ _ (h2 X) h

/-- The ribbon structure `θ ∘ ψ` that arises from a ribbon structure `θ` on a braided monoidal
category with duals and a monoidal automorphism `ψ` of the identity functor, `ψ_{X ⊗ Y} = ψ_X ⊗
ψ_Y`, with `ψ ∘ ψ = 1`.

See more: egno-tensor-categories p.238
Convention: for any braided monoidal category with duals; ψ has order at most two on every object, not on the simple ones alone. -/
def ribbonStructureMul (r : RibbonStructure C) (ψ : 𝟭 C ≅ 𝟭 C)
    (hψ : ∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y)
    (h₂ : ψ ≪≫ ψ = Iso.refl (𝟭 C)) : RibbonStructure C where
  twist := ψ ≪≫ r.twist
  isRibbon := by
    have h : ψ ≪≫ r.twist = r.twist ≪≫ ψ := by
      ext X
      exact (ψ.hom.naturality (r.twist.hom.app X : X ⟶ X)).symm
    exact h ▸ r.isRibbon.trans hψ (rightAdjointMate_app hψ h₂)

end Published3
