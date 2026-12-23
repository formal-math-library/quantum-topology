/-
A composite through an object as a multiple of the identity of the unit.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Value

/-!
# Closed composites as traces

A morphism from the unit followed by one back is the trace of the composite in the other order
times the identity of the unit.  The mate of the pairing of a morphism into the dual is that
morphism, so for an identification with the dual it cancels against the inverse.

## Main results

* `BordismPresentation.ModularFunctor.InvariantData.comp_eq_modTrace_smul_id`,
  `BordismPresentation.ModularFunctor.InvariantData.conj_comp_eq_modTrace_smul_id`.
* `BordismPresentation.ModularFunctor.mate_whisker_evaluation`,
  `BordismPresentation.ModularFunctor.whisker_comp_mate_evaluation`.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The mate of the evaluation after a morphism into the dual is this morphism. -/
theorem mate_whisker_evaluation {p q : C} (f : q ⟶ pᘁ) : mate (f ▷ p ≫ ε_ p pᘁ) = f := by
  let c : q ⊗ p ⟶ 𝟙_ C := (tensorRightHomEquiv q p pᘁ (𝟙_ C)).symm (f ≫ (λ_ pᘁ).inv)
  have hc : mate c = f := by
    show tensorRightHomEquiv q p pᘁ (𝟙_ C) c ≫ (λ_ pᘁ).hom = f
    rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc mate (f ▷ p ≫ ε_ p pᘁ) = mate (mate c ▷ p ≫ ε_ p pᘁ) := by rw [hc]
    _ = mate c := by rw [mate_whiskerRight_evaluation]
    _ = f := hc

/-- An identification with the dual on the last letter of a word cancels against the mate of the
pairing of its inverse. -/
theorem whisker_comp_mate_evaluation {V p q : C} (d : pᘁ ≅ q) :
    V ◁ p ◁ (d.hom ▷ 𝟙_ C) ≫ V ◁ p ◁ (mate (d.inv ▷ p ≫ ε_ p pᘁ) ▷ 𝟙_ C) =
      𝟙 (V ⊗ p ⊗ pᘁ ⊗ 𝟙_ C) := by
  simp [mate_whisker_evaluation]

end Mate

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- A morphism into an object followed by one out of it is the trace of the reversed composite
times the identity. -/
theorem InvariantData.comp_eq_modTrace_smul_id (h : IsModular ℂ θ) (I : InvariantData θ) {Z : C}
    (g : 𝟙_ C ⟶ Z) (f : Z ⟶ 𝟙_ C) :
    g ≫ f = I.modTrace ⟨Z, allProjective h Z⟩ (f ≫ g) • 𝟙 (𝟙_ C) := by
  have := h.1.1
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) (g ≫ f)
  rw [I.isTrace.2.2.1 ⟨Z, allProjective h Z⟩ ⟨𝟙_ C, allProjective h _⟩ f g, ← hc, map_smul,
    smul_assoc, I.trace_smul_id, show ribbonTrace θ (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) from
      ribbonDim_unit θ h.1.2.1.app_unit]

/-- The same, read through an identification of an object with the unit. -/
theorem InvariantData.conj_comp_eq_modTrace_smul_id (h : IsModular ℂ θ) (I : InvariantData θ)
    {E Z : C} (e : E ≅ 𝟙_ C) (g : 𝟙_ C ⟶ Z) (f : Z ⟶ 𝟙_ C) :
    e.hom ≫ (g ≫ f) ≫ e.inv = I.modTrace ⟨Z, allProjective h Z⟩ (f ≫ g) • 𝟙 E := by
  rw [I.comp_eq_modTrace_smul_id h g f, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    e.hom_inv_id]

end BordismPresentation.ModularFunctor

end
