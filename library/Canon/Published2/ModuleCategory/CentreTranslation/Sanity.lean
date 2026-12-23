import Canon.Lemmas.Links2.ModuleCategory.Bicharacter
import Canon.Published2.ModuleCategory.CentreTranslation
import Canon.TensorCat.BimoduleCentreFactors
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Tests for translations by central objects
-/

namespace Published2.CentreTranslation.Tests

open CategoryTheory MonoidalCategory TensorCat Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

section Module

universe v₁ v₂ u₁ u₂

attribute [local instance] moduleStructure

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The translation by the unit of the centre is the identity functor of the module category: the
isomorphisms `𝟙 ⊙ₗ m ≅ m` are an isomorphism of module functors. -/
theorem δₗ_unit (c : C) (m : M) :
    (moduleStructure M (𝟙_ (Center C))).δₗ c m ≫ c ⊴ₗ (λₗ m).hom = (λₗ (c ⊙ₗ m)).hom := by
  change ((αₗ (𝟙_ C) c m).inv ≫ ((λ_ c).hom ≫ (ρ_ c).inv) ⊵ₗ m ≫ (αₗ c (𝟙_ C) m).hom) ≫
    c ⊴ₗ (λₗ m).hom = (λₗ (c ⊙ₗ m)).hom
  simp [rightUnitor_inv_actionHomLeft]

/-- The translation by `z ⊗ w` is the translation by `w` followed by the translation by `z`: the
isomorphisms `(z ⊗ w) ⊙ₗ m ≅ z ⊙ₗ (w ⊙ₗ m)` are an isomorphism of module functors. -/
theorem δₗ_tensor (z w : Center C) (c : C) (m : M) :
    (moduleStructure M (z ⊗ w)).δₗ c m ≫ c ⊴ₗ (αₗ z.1 w.1 m).hom =
      (αₗ z.1 w.1 (c ⊙ₗ m)).hom ≫ z.1 ⊴ₗ (moduleStructure M w).δₗ c m ≫
        (moduleStructure M z).δₗ c (w.1 ⊙ₗ m) := by
  change ((αₗ (z.1 ⊗ w.1) c m).inv ≫ ((α_ z.1 w.1 c).hom ≫ z.1 ◁ (w.2.β c).hom ≫
      (α_ z.1 c w.1).inv ≫ (z.2.β c).hom ▷ w.1 ≫ (α_ c z.1 w.1).hom) ⊵ₗ m ≫
        (αₗ c (z.1 ⊗ w.1) m).hom) ≫ c ⊴ₗ (αₗ z.1 w.1 m).hom =
    (αₗ z.1 w.1 (c ⊙ₗ m)).hom ≫
      z.1 ⊴ₗ ((αₗ w.1 c m).inv ≫ (w.2.β c).hom ⊵ₗ m ≫ (αₗ c w.1 m).hom) ≫
        (αₗ z.1 c (w.1 ⊙ₗ m)).inv ≫ (z.2.β c).hom ⊵ₗ (w.1 ⊙ₗ m) ≫ (αₗ c z.1 (w.1 ⊙ₗ m)).hom
  simp [associator_hom_actionHomLeft, associator_inv_actionHomLeft]

end Module

section Cocycle

/-- On the module category of a bicharacter `ψ` the translation by `z` is the identity functor with
the module structure `ψ(-, z) / ψ(z, -)`. It is isomorphic to the identity functor with its identity
module structure only if `ψ(-, z) = ψ(z, -)`. -/
theorem exists_iso_id_iff {G A : Type} [CommGroup G] [CommGroup A] (ψ : G →* G →* A) (z : G) :
    letI := Bicharacter.action ψ
    (∃ η : MonoidalLeftAction.actionLeft (SingleObj A) (Bicharacter.central z).1 ≅ 𝟭 (SingleObj A),
      ∀ (c : Discrete G) (m : SingleObj A),
        (moduleStructure (SingleObj A) (Bicharacter.central z)).δₗ c m ≫ c ⊴ₗ η.hom.app m =
          η.hom.app (c ⊙ₗ m)) ↔ ∀ c : G, ψ c z = ψ z c := by
  refine ⟨fun ⟨η, hη⟩ c => ?_, fun h => ⟨NatIso.ofComponents (fun m => Iso.refl m) fun f => ?_,
    fun c m => ?_⟩⟩
  · have h : ψ c z * 1 * (ψ z c)⁻¹ = 1 := mul_eq_left.1 (hη (Discrete.mk c) (SingleObj.star A))
    exact mul_inv_eq_one.1 (by simpa using h)
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · change 1 * (ψ c.as z * 1 * (ψ z c.as)⁻¹) = (1 : A)
    simp [h]

end Cocycle

section Bimodule

universe w v u

variable {k : Type w} [Field k]

/-- For a finite bimodule category `M` from `C` to `D`, the translation by a central object `z` of
`C` is the bimodule functor underlying the image of `z` in the Drinfeld centre of the bimodule
endofunctors of `M`. -/
theorem leftCentreFunctor_obj {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (z : Center C.carrier) :
    (M.leftCentreFunctor.obj z).1 =
      bimoduleFunctor D.carrier M.carrier z (M.leftAction_bilinear.1 z.1) :=
  rfl

/-- For a central object `z` of the category of rational vector spaces, the translation of the
regular bimodule category by `z` multiplies dimensions by the dimension of `z`. -/
theorem finrank_obj (z : Center (ModuleCat.{0} ℚ))
    (h : IsRightExactLinear ℚ (MonoidalLeftAction.actionLeft (ModuleCat.{0} ℚ) z.1))
    (m : ModuleCat.{0} ℚ) :
    Module.finrank ℚ ((bimoduleFunctor (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) z h).toFunctor.obj m) =
      Module.finrank ℚ z.1 * Module.finrank ℚ m :=
  Module.finrank_tensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `f : z ⟶ w` of the Drinfeld centre gives the bimodule transformation with the
components `f ⊵ₗ m` between the translations by `z` and `w`. -/
theorem isBimoduleTransformation {D M : Type u} [Category.{v} D] [MonoidalCategory D]
    [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M] {z w : Center C} (f : z ⟶ w)
    (hz : IsRightExactLinear k (MonoidalLeftAction.actionLeft M z.1))
    (hw : IsRightExactLinear k (MonoidalLeftAction.actionLeft M w.1)) :
    IsBimoduleTransformation C D (F := (bimoduleFunctor D M z hz).toFunctor)
      (G := (bimoduleFunctor D M w hw).toFunctor)
      ((MonoidalLeftAction.curriedAction C M).map f.f) := by
  refine ⟨fun c m => ?_, fun m d =>
    (BimoduleCategory.actionHomLeft_middleAssocIso_inv f.f m d).symm⟩
  change (centerAction z c m).inv ≫ c ⊴ₗ (f.f ⊵ₗ m) = f.f ⊵ₗ (c ⊙ₗ m) ≫ (centerAction w c m).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact centerAction_naturality_middle c f m

private theorem eq_whiskerRight {x y : C} (a : ∀ c, x ⊗ c ⟶ y ⊗ c)
    (ha : ∀ {c d : C} (g : c ⟶ d), x ◁ g ≫ a d = a c ≫ y ◁ g)
    (ha' : ∀ c d, (α_ x c d).inv ≫ a c ▷ d = a (c ⊗ d) ≫ (α_ y c d).inv) (c : C) :
    a c = ((ρ_ x).inv ≫ a (𝟙_ C) ≫ (ρ_ y).hom) ▷ c := by
  have h : a (𝟙_ C ⊗ c) = (α_ x (𝟙_ C) c).inv ≫ a (𝟙_ C) ▷ c ≫ (α_ y (𝟙_ C) c).hom := by
    rw [reassoc_of% ha', Iso.inv_hom_id, Category.comp_id]
  have h' : x ◁ (λ_ c).hom ≫ (ρ_ x).inv ▷ c = (α_ x (𝟙_ C) c).inv := by
    rw [← triangle_assoc_comp_right, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  rw [← cancel_epi (x ◁ (λ_ c).hom), ha, h]
  simp [reassoc_of% h']

private theorem comm_of_eq {x y c : C} {β : x ⊗ c ≅ c ⊗ x} {γ : y ⊗ c ≅ c ⊗ y} {f : x ⟶ y}
    (h : ((α_ x c (𝟙_ C)).inv ≫ β.hom ▷ 𝟙_ C ≫ (α_ c x (𝟙_ C)).hom) ≫ c ◁ f ▷ 𝟙_ C =
      f ▷ (c ⊗ 𝟙_ C) ≫ (α_ y c (𝟙_ C)).inv ≫ γ.hom ▷ 𝟙_ C ≫ (α_ c y (𝟙_ C)).hom) :
    f ▷ c ≫ γ.hom = β.hom ≫ c ◁ f := by
  have h' : (f ▷ c ≫ γ.hom) ▷ 𝟙_ C = (β.hom ≫ c ◁ f) ▷ 𝟙_ C := by
    rw [← cancel_epi (α_ x c (𝟙_ C)).inv, ← cancel_mono (α_ c y (𝟙_ C)).hom]
    simpa using h.symm
  simpa using h'

variable [Preadditive C] [Linear k C] {z w : Center C}
  {hz : IsRightExactLinear k (MonoidalLeftAction.actionLeft C z.1)}
  {hw : IsRightExactLinear k (MonoidalLeftAction.actionLeft C w.1)}

/-- Two central objects of `C` are isomorphic in the Drinfeld centre if and only if their
translations of `C` are isomorphic functors of `C`-bimodule categories. -/
theorem nonempty_iso_iff :
    Nonempty (bimoduleFunctor C C z hz ≅ bimoduleFunctor C C w hw) ↔ Nonempty (z ≅ w) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨⟨⟨_, isBimoduleTransformation e.hom hz hw⟩,
    ⟨_, isBimoduleTransformation e.inv hw hz⟩, ?_, ?_⟩⟩⟩
  · let u : z.1 ⊗ 𝟙_ C ≅ w.1 ⊗ 𝟙_ C :=
      ⟨e.hom.1.app (𝟙_ C), e.inv.1.app (𝟙_ C), congrArg (fun η => η.1.app (𝟙_ C)) e.hom_inv_id,
        congrArg (fun η => η.1.app (𝟙_ C)) e.inv_hom_id⟩
    let f : z.1 ≅ w.1 := (ρ_ z.1).symm ≪≫ u ≪≫ ρ_ w.1
    have hf (c : C) : e.hom.1.app c = f.hom ▷ c :=
      eq_whiskerRight (fun c => e.hom.1.app c) (fun g => e.hom.1.naturality g) e.hom.2.2 c
    have h (c : C) : f.hom ▷ c ≫ (w.2.β c).hom = (z.2.β c).hom ≫ c ◁ f.hom := comm_of_eq (by
      rw [← hf, ← hf]
      exact e.hom.2.1 c (𝟙_ C))
    have : IsIso (Center.Hom.mk f.hom h).f := f.isIso_hom
    exact ⟨Center.isoMk ⟨f.hom, h⟩⟩
  · exact BimoduleFunctor.hom_ext (((MonoidalLeftAction.curriedAction C C).map_comp _ _).symm.trans
      (((MonoidalLeftAction.curriedAction C C).congr_map (congrArg Center.Hom.f e.hom_inv_id)).trans
        ((MonoidalLeftAction.curriedAction C C).map_id _)))
  · exact BimoduleFunctor.hom_ext (((MonoidalLeftAction.curriedAction C C).map_comp _ _).symm.trans
      (((MonoidalLeftAction.curriedAction C C).congr_map (congrArg Center.Hom.f e.inv_hom_id)).trans
        ((MonoidalLeftAction.curriedAction C C).map_id _)))

end Bimodule

end Published2.CentreTranslation.Tests
