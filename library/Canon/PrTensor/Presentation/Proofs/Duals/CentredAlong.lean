import Canon.PrTensor.Presentation.Proofs.Duals.CentreFunctor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Central functors carried along an invertible bimodule

A bimodule centred for a functor on the centre of `C` is centred for every central functor to `C`
followed by it. Along an invertible bimodule, centred central functors keep trivial double
braidings and cocontinuity.

* `BraidedDualizability.BrTensModel.Duals.centredAlong`
* `BraidedDualizability.BrTensModel.Duals.monodromy_of_centred`
* `BraidedDualizability.BrTensModel.Duals.isCocontinuousLinear_of_centred`
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

open Canon BraidedDualizability.Objects

universe w v u v₀ u₀ v₁ u₁

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  {A : Type u₀} [Category.{v₀} A] [MonoidalCategory A]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- A bimodule centred on the centre is centred for each central functor followed by it. -/
noncomputable def centredAlong {Φ : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier}
    [Φ.Monoidal] (η : CenteredStructure k (𝟭 (DrinfeldCenter C.carrier)) Φ M.carrier)
    (L : A ⥤ DrinfeldCenter C.carrier) [L.Monoidal] :
    CenteredStructure k L (L ⋙ Φ) M.carrier where
  iso a m := η.iso (L.obj a) m
  naturality_left f m := η.naturality_left (L.map f) m
  naturality_right a {m m'} g := η.naturality_right (L.obj a) g
  iso_left_action a c m := η.iso_left_action (L.obj a) c m
  iso_right_action a m d := η.iso_right_action (L.obj a) m d
  iso_tensor a b m := by
    have h₁ := η.naturality_left (δ L a b) m
    have h₂ : (δ L a b).f ⊵ₗ m ≫ (η.iso (L.obj a ⊗ L.obj b) m).hom ≫
        m ⊴ᵣ (Φ.map (μ L a b)).f = (η.iso (L.obj (a ⊗ b)) m).hom := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ m ⊴ᵣ (Φ.map (μ L a b)).f) h₁).trans ?_
      rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, ← DrinfeldCenter.comp_f,
        ← Φ.map_comp, Functor.Monoidal.δ_μ, Φ.map_id, DrinfeldCenter.id_f,
        MonoidalRightAction.actionHomRight_id, Category.comp_id]
    refine h₂.symm.trans (congrArg ((δ L a b).f ⊵ₗ m ≫ ·) ?_)
    rw [η.iso_tensor (L.obj a) (L.obj b) m]
    simp
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (MonoidalRightAction.actionHomRight_comp m _ _).symm)))

variable {F₁ : A ⥤ DrinfeldCenter C.carrier} [F₁.Monoidal]
  {G₁ : A ⥤ DrinfeldCenter D.carrier} [G₁.Monoidal]
  {F₂ : B ⥤ DrinfeldCenter C.carrier} [F₂.Monoidal]
  {G₂ : B ⥤ DrinfeldCenter D.carrier} [G₂.Monoidal]

/-- Trivial double braidings pass along an invertible bimodule centred for both functors. -/
theorem monodromy_of_centred (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (η₁ : CenteredStructure k F₁ G₁ M.carrier) (η₂ : CenteredStructure k F₂ G₂ M.carrier) (a : A)
    (b : B)
    (h : ((F₁.obj a).2.β (F₂.obj b).1).hom ≫ ((F₂.obj b).2.β (F₁.obj a).1).hom = 𝟙 _) :
    ((G₁.obj a).2.β (G₂.obj b).1).hom ≫ ((G₂.obj b).2.β (G₁.obj a).1).hom = 𝟙 _ := by
  refine actionHom_ext hT₂ (M := M) fun m => ?_
  have e₁ := η₁.iso_right_action a m (G₂.obj b).1
  have e₂ := η₂.iso_right_action b m (G₁.obj a).1
  have d₁ : m ⊴ᵣ ((G₁.obj a).2.β (G₂.obj b).1).hom = (αᵣ m _ _).hom ≫
      (η₁.iso a m).inv ⊵ᵣ (G₂.obj b).1 ≫ (BimoduleCategory.middle k _ m _).hom ≫
        (η₁.iso a (m ⊙ᵣ (G₂.obj b).1)).hom ≫ (αᵣ m _ _).inv := by
    rw [e₁]; simp
  have d₂ : m ⊴ᵣ ((G₂.obj b).2.β (G₁.obj a).1).hom = (αᵣ m _ _).hom ≫
      (η₂.iso b m).inv ⊵ᵣ (G₁.obj a).1 ≫ (BimoduleCategory.middle k _ m _).hom ≫
        (η₂.iso b (m ⊙ᵣ (G₁.obj a).1)).hom ≫ (αᵣ m _ _).inv := by
    rw [e₂]; simp
  have e₃ : (η₁.iso a (m ⊙ᵣ (G₂.obj b).1)).hom ≫ (η₂.iso b m).inv ⊵ᵣ (G₁.obj a).1 =
      (F₁.obj a).1 ⊴ₗ (η₂.iso b m).inv ≫ (η₁.iso a ((F₂.obj b).1 ⊙ₗ m)).hom :=
    (η₁.naturality_right a _).symm
  have e₄ : (F₂.obj b).1 ⊴ₗ (η₁.iso a m).hom ≫ (η₂.iso b (m ⊙ᵣ (G₁.obj a).1)).hom =
      (η₂.iso b ((F₁.obj a).1 ⊙ₗ m)).hom ≫ (η₁.iso a m).hom ⊵ᵣ (G₂.obj b).1 :=
    η₂.naturality_right b _
  simp only [MonoidalRightAction.actionHomRight_comp, d₁, d₂, Category.assoc,
    Iso.inv_hom_id_assoc, reassoc_of% e₃, η₁.iso_left_action, reassoc_of% e₄,
    η₂.iso_left_action]
  rw [Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
  simp

/-- Cocontinuity passes along an invertible bimodule centred for the two functors. -/
theorem isCocontinuousLinear_of_centred {A : Type u} [Category.{v} A] [MonoidalCategory A]
    [Preadditive A] [Linear k A] {F : A ⥤ DrinfeldCenter C.carrier} [F.Monoidal]
    {G : A ⥤ DrinfeldCenter D.carrier} [G.Monoidal]
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (η : CenteredStructure k F G M.carrier)
    (hF : IsCocontinuousLinear k (F ⋙ DrinfeldCenter.forget C.carrier)) :
    IsCocontinuousLinear k (G ⋙ DrinfeldCenter.forget D.carrier) := by
  let F' := F ⋙ DrinfeldCenter.forget C.carrier
  let G' := G ⋙ DrinfeldCenter.forget D.carrier
  let i : ∀ m, F' ⋙ MonoidalLeftAction.actionRight C.carrier m ≅
      G' ⋙ MonoidalRightAction.actionLeft D.carrier m := fun m =>
    NatIso.ofComponents (fun a => η.iso a m) (fun f => η.naturality_left f m)
  have hH : ∀ m, IsCocontinuousLinear k (G' ⋙ MonoidalRightAction.actionLeft D.carrier m) :=
    fun m => (hF.comp (M.isCocontinuousLinear_left' m)).of_iso (i m)
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (C := D.carrier)
    (self := D.isLocallyPresentable)
  have : HasColimitsOfSize.{v, v} D.carrier := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have hadd : G'.Additive := ⟨fun {a b f g} => actionHom_ext hT₂ (M := M) fun m => by
    have := (hH m).additive
    have := (M.isCocontinuousLinear_right' m).additive
    exact ((G' ⋙ MonoidalRightAction.actionLeft D.carrier m).map_add).trans
      (MonoidalRightAction.actionLeft D.carrier m).map_add.symm⟩
  refine ⟨hadd, ⟨fun {a b} f r => actionHom_ext hT₂ (M := M) fun m => ?_⟩, ⟨?_⟩⟩
  · have := (hH m).additive
    have := (hH m).linear
    have := (M.isCocontinuousLinear_right' m).additive
    have := (M.isCocontinuousLinear_right' m).linear
    exact ((G' ⋙ MonoidalRightAction.actionLeft D.carrier m).map_smul r f).trans
      ((MonoidalRightAction.actionLeft D.carrier m).map_smul r _).symm
  · intro J _
    refine ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩
    have key : IsIso ((colimit.isColimit (K ⋙ G')).desc (G'.mapCocone c)) := by
      refine isIso_of_action hT₁ hT₂ (M := M) _ fun m => ?_
      have := (hH m).preservesColimits
      have := (M.isCocontinuousLinear_right' m).preservesColimits
      let R := MonoidalRightAction.actionLeft D.carrier m
      let f : R.mapCocone (colimit.cocone (K ⋙ G')) ⟶ R.mapCocone (G'.mapCocone c) :=
        (Cocone.functoriality _ R).map
          ((colimit.isColimit (K ⋙ G')).descCoconeMorphism (G'.mapCocone c))
      have : IsIso f := IsColimit.hom_isIso (isColimitOfPreserves R (colimit.isColimit (K ⋙ G')))
        (isColimitOfPreserves (G' ⋙ R) hc) f
      exact inferInstanceAs (IsIso ((Cocone.forget _).map f))
    exact ⟨@IsColimit.ofPointIso _ _ _ _ _ (colimit.cocone (K ⋙ G')) (G'.mapCocone c)
      (colimit.isColimit (K ⋙ G')) key⟩

end BraidedDualizability.BrTensModel.Duals
