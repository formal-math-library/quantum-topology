/-
A central structure carried along an invertible bimodule.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CentralIso
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.PrTensor.Presentation.Proofs.Duals.CentreFunctor

/-!
# Central structures carried along invertible bimodules

Let `M` from `C` to `D` be an invertible bimodule. A central functor to `C` gives one to `D` for
which `M` is centred, cocontinuous linear if the first is, and so a central structure on `C` gives
one on `D` with `M` a centred bimodule. The carried functor is the only one up to monoidal
isomorphism: if `M` is centred for a given central functor to `D`, the two agree.

* `BraidedDualizability.RigidField.centredPullback`: centred structures pulled back along monoidal
  functors to the centre.
* `BraidedDualizability.RigidField.isCocontinuousLinear_of_centred`: cocontinuity is carried.
* `BraidedDualizability.RigidField.exists_transport`: the carried central structure.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.RigidField

open Canon BraidedDualizability.Objects BrTensModel.Duals

universe w v u v₁ u₁ v₂ u₂

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular
  TensorCatBimodule.preservesColimits_right'

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Z : Type u₂} [Category.{v₂} Z] [MonoidalCategory Z]

/-- A centred structure for all central objects of the source, pulled back along a monoidal
functor to the centre. -/
@[simps]
def centredPullback {G : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier} [G.Monoidal]
    (η : CenteredStructure k (𝟭 (DrinfeldCenter C.carrier)) G M.carrier)
    (H : X ⥤ DrinfeldCenter C.carrier) [H.Monoidal] :
    CenteredStructure k H (H ⋙ G) M.carrier where
  iso a m := η.iso (H.obj a) m
  naturality_left f m := η.naturality_left (H.map f) m
  naturality_right a _ _ g := η.naturality_right (H.obj a) g
  iso_left_action a c m := η.iso_left_action (H.obj a) c m
  iso_right_action a m d := η.iso_right_action (H.obj a) m d
  iso_tensor a b m := by
    have h : (δ H a b).f ⊵ₗ m ≫ (η.iso (H.obj a ⊗ H.obj b) m).hom =
        (η.iso (H.obj (a ⊗ b)) m).hom ≫ m ⊴ᵣ (G.map (δ H a b)).f :=
      η.naturality_left (δ H a b) m
    have e : (G.map (δ H a b)).f ≫ (G.map (μ H a b)).f = 𝟙 _ := by
      change (G.map (δ H a b) ≫ G.map (μ H a b)).f = 𝟙 _
      rw [← Functor.map_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]
      rfl
    have h' : (η.iso (H.obj (a ⊗ b)) m).hom = (δ H a b).f ⊵ₗ m ≫
        (η.iso (H.obj a ⊗ H.obj b) m).hom ≫ m ⊴ᵣ (G.map (μ H a b)).f := by
      rw [reassoc_of% h, ← MonoidalRightAction.actionHomRight_comp, e,
        MonoidalRightAction.actionHomRight_id, Category.comp_id]
    simp [h', η.iso_tensor]
    erw [MonoidalRightAction.actionHomRight_comp]

section Carried

variable {F : X ⥤ DrinfeldCenter C.carrier} [F.Monoidal] {G : X ⥤ DrinfeldCenter D.carrier}
  [G.Monoidal] (η : CenteredStructure k F G M.carrier)

variable (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)

include hT₁ hT₂ in
/-- A morphism acting on every object of an invertible bimodule by an isomorphism is one. -/
theorem isIso_of_isIso_actionHom {d d' : D.carrier} (g : d ⟶ d')
    (h : ∀ m : M.carrier, IsIso (m ⊴ᵣ g)) : IsIso g := by
  obtain ⟨e, he⟩ := exists_actionIso hT₁ hT₂ (fun m => asIso (m ⊴ᵣ g))
    (fun f => by simpa using (MonoidalRightAction.action_exchange f g).symm)
    (fun c m => by
      simpa using BimoduleCategory.middle_naturality_right (k := k) c m g)
  rw [actionHom_ext hT₂ (M := M) he]
  infer_instance

include hT₁ hT₂ in
/-- A functor centred with a cocontinuous linear one on an invertible bimodule is cocontinuous
linear. -/
theorem isCocontinuousLinear_of_centred {X : Type u} [Category.{v} X] [MonoidalCategory X]
    [Preadditive X] [Linear k X] {F : X ⥤ DrinfeldCenter C.carrier} [F.Monoidal]
    {G : X ⥤ DrinfeldCenter D.carrier} [G.Monoidal] (η : CenteredStructure k F G M.carrier)
    (hF : IsCocontinuousLinear k (F ⋙ DrinfeldCenter.forget C.carrier)) :
    IsCocontinuousLinear k (G ⋙ DrinfeldCenter.forget D.carrier) := by
  let L (m : M.carrier) : D.carrier ⥤ M.carrier := MonoidalRightAction.actionLeft D.carrier m
  let K (m : M.carrier) : C.carrier ⥤ M.carrier := MonoidalLeftAction.actionRight C.carrier m
  have e (m : M.carrier) : (F ⋙ DrinfeldCenter.forget C.carrier) ⋙ K m ≅
      (G ⋙ DrinfeldCenter.forget D.carrier) ⋙ L m :=
    NatIso.ofComponents (fun a => η.iso a m) fun f => η.naturality_left f m
  have hG (m : M.carrier) :
      IsCocontinuousLinear k ((G ⋙ DrinfeldCenter.forget D.carrier) ⋙ L m) :=
    (hF.comp (M.isCocontinuousLinear_left' m)).of_iso (e m)
  have hL (m : M.carrier) : IsCocontinuousLinear k (L m) := M.isCocontinuousLinear_right' m
  refine { additive := ⟨fun {a b f g} => ?_⟩, linear := ?_, preservesColimits := ⟨?_⟩ }
  · refine actionHom_ext hT₂ (M := M) fun m => ?_
    have := (hG m).additive
    have := (hL m).additive
    refine ((((G ⋙ DrinfeldCenter.forget D.carrier) ⋙ L m).map_add (f := f) (g := g))).trans ?_
    exact (Functor.map_add (L m)).symm
  · exact
      { map_smul := fun {a b} f r => by
          refine actionHom_ext hT₂ (M := M) fun m => ?_
          have := (hG m).additive
          have := (hL m).additive
          have := (hG m).linear
          have := (hL m).linear
          exact (Functor.map_smul ((G ⋙ DrinfeldCenter.forget D.carrier) ⋙ L m) r f).trans
            (Functor.map_smul (L m) r _).symm }
  · intro J _
    refine ⟨fun {K'} => ⟨fun {c} hc => ?_⟩⟩
    have := D.isLocallyPresentable
    have := hasColimitsOfSize_of_isLocallyPresentable D.carrier
    let g := G ⋙ DrinfeldCenter.forget D.carrier
    have : IsIso ((colimit.isColimit (K' ⋙ g)).desc (g.mapCocone c)) := by
      refine isIso_of_isIso_actionHom hT₁ hT₂ _ fun m => ?_
      have := (hG m).preservesColimits
      have := (hL m).preservesColimits
      have hc₁ := isColimitOfPreserves (g ⋙ L m) hc
      have hc₂ := isColimitOfPreserves (L m) (colimit.isColimit (K' ⋙ g))
      have := hc₂.hom_isIso hc₁ ((L m).mapCoconeMorphism
        ((colimit.isColimit (K' ⋙ g)).descCoconeMorphism (g.mapCocone c)))
      exact inferInstanceAs (IsIso ((Cocone.forget _).map ((L m).mapCoconeMorphism
        ((colimit.isColimit (K' ⋙ g)).descCoconeMorphism (g.mapCocone c)))))
    exact ⟨IsColimit.ofPointIso (colimit.isColimit (K' ⋙ g))⟩

end Carried

section Transport

variable {A B : BraidedTensorCat.{w, v, u} k}
  (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)

include hT₁ hT₂ in
/-- An invertible bimodule carries a central structure on its source to one on its target for
which it is centred. -/
theorem exists_transport (c : CentralStructure k A.carrier B.carrier C.carrier) :
    ∃ d : CentralStructure k A.carrier B.carrier D.carrier,
      Nonempty (CenteredStructure k c.left d.left M.carrier) ∧
        Nonempty (CenteredStructure k c.right d.right M.carrier) := by
  obtain ⟨Φ, _, ⟨η⟩⟩ := exists_centreFunctor hT₁ hT₂
  let ηl : CenteredStructure k c.left (c.left ⋙ Φ) M.carrier :=
    centredPullback η c.left
  let ηr : CenteredStructure k c.right (c.right ⋙ Φ) M.carrier := centredPullback η c.right
  have hl := isCocontinuousLinear_of_centred hT₁ hT₂ ηl
    { additive := c.left_additive
      linear := c.left_linear
      preservesColimits := c.left_preservesColimits }
  have hr := isCocontinuousLinear_of_centred hT₁ hT₂ ηr
    { additive := c.right_additive
      linear := c.right_linear
      preservesColimits := c.right_preservesColimits }
  exact ⟨
    { left := c.left ⋙ Φ
      right := c.right ⋙ Φ
      right_braided := fun x y => by
        rw [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← Functor.map_comp,
          c.right_braided, Functor.map_comp, ← Category.assoc, Functor.LaxBraided.braided,
          Category.assoc, Functor.LaxMonoidal.comp_μ]
        rfl
      centralize := fun a b => by
        have h : ∀ U V : DrinfeldCenter C.carrier,
            (β_ (Φ.obj U) (Φ.obj V)).hom = μ Φ U V ≫ Φ.map (β_ U V).hom ≫ δ Φ V U := fun U V => by
          rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc,
            Functor.Monoidal.μ_δ, Category.comp_id]
        change (β_ (Φ.obj _) (Φ.obj _)).hom ≫ (β_ (Φ.obj _) (Φ.obj _)).hom = 𝟙 _
        rw [h, h]
        simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
        rw [← Functor.map_comp_assoc, c.centralize, CategoryTheory.Functor.map_id,
          Category.id_comp, Functor.Monoidal.μ_δ]
      left_additive := hl.additive
      left_linear := hl.linear
      left_preservesColimits := hl.preservesColimits
      right_additive := hr.additive
      right_linear := hr.linear
      right_preservesColimits := hr.preservesColimits }, ⟨ηl⟩, ⟨ηr⟩⟩

end Transport

end BraidedDualizability.RigidField
