/-
Diagrams in a centered bimodule category form a centered bimodule category.
-/
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Centered
import Canon.PrTensor.CompactProjective
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.DiagramGenerators
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.PointwiseActions

/-!
# Diagrams in centered bimodule categories

For a centered bimodule category with enough compact projectives the diagrams of a small shape in
it form another one, and evaluation, reindexing and constant diagrams are centered functors.

* `RigidField.diagramBimod`: the centered bimodule category of diagrams.
* `RigidField.diagramEval`, `diagramReindex`, `diagramConst`: the centered functors.
-/

noncomputable section

universe u

namespace BraidedDualizability.RigidField

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] pointwiseLeft pointwiseRight pointwiseBimodule

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  (M : CenteredBimod C D) (hM : HasEnoughCompactProjectives k M.carrier)
  (J : Type u) [SmallCategory J]

/-- Tensoring a diagram pointwise is cocontinuous linear. -/
theorem isCocontinuousLinear_pointwise {K : Type (u + 1)} [Category.{u} K] [Preadditive K]
    [Linear k K] [HasColimitsOfSize.{u, u} K] (F : (J ⥤ K) ⥤ (J ⥤ K)) (G : J → (K ⥤ K))
    (hG : ∀ j, IsCocontinuousLinear k (G j))
    (e : ∀ j, F ⋙ (evaluation J K).obj j ≅ (evaluation J K).obj j ⋙ G j)
    (hmap : ∀ j {X Y : J ⥤ K} (f : X ⟶ Y),
      (F.map f).app j = (e j).hom.app X ≫ (G j).map (f.app j) ≫ (e j).inv.app Y) :
    IsCocontinuousLinear k F := by
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩, ?_⟩
  · ext j
    have := (hG j).1
    rw [NatTrans.app_add, hmap, hmap, hmap, NatTrans.app_add, Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  · ext j
    have := (hG j).2.1
    rw [NatTrans.app_smul, hmap, hmap, NatTrans.app_smul, Functor.map_smul, Linear.smul_comp,
      Linear.comp_smul]
  · refine preservesColimits_of_evaluation _ fun j => ?_
    have := (hG j).2.2
    exact preservesColimits_of_natIso (e j).symm

/-- Tensoring a fixed diagram pointwise is cocontinuous linear in the tensored object. -/
theorem isCocontinuousLinear_pointwise_fixed {L K : Type (u + 1)} [Category.{u} L] [Preadditive L]
    [Linear k L] [Category.{u} K] [Preadditive K]
    [Linear k K] [HasColimitsOfSize.{u, u} K] (F : L ⥤ (J ⥤ K)) (G : J → (L ⥤ K))
    (hG : ∀ j, IsCocontinuousLinear k (G j))
    (e : ∀ j, F ⋙ (evaluation J K).obj j ≅ G j)
    (hmap : ∀ j {X Y : L} (f : X ⟶ Y),
      (F.map f).app j = (e j).hom.app X ≫ (G j).map f ≫ (e j).inv.app Y) :
    IsCocontinuousLinear k F := by
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩, ?_⟩
  · ext j
    have := (hG j).1
    rw [NatTrans.app_add, hmap, hmap, hmap, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add]
  · ext j
    have := (hG j).2.1
    rw [NatTrans.app_smul, hmap, hmap, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  · refine preservesColimits_of_evaluation _ fun j => ?_
    have := (hG j).2.2
    exact preservesColimits_of_natIso (e j).symm

/-- The centered bimodule category of diagrams of shape `J` in `M`. -/
@[reducible]
def diagramBimod : CenteredBimod C D where
  toBimodCatB :=
    { carrier := J ⥤ M.carrier
      isLocallyPresentable := isLocallyPresentable_functor hM
      leftAction_bilinear := by
        have := hM.1
        exact ⟨fun c => isCocontinuousLinear_pointwise J _
            (fun _ => (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c)
            (fun _ => M.toBimodCatB.leftAction_bilinear.1 c) (fun _ => Iso.refl _)
            (fun j {X Y} f =>
              ((Category.id_comp _).trans (Category.comp_id _)).symm),
          fun X => isCocontinuousLinear_pointwise_fixed J _
            (fun j => (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj (X.obj j))
            (fun j => M.toBimodCatB.leftAction_bilinear.2 _) (fun _ => Iso.refl _)
            (fun j {X Y} f =>
              ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩
      rightAction_bilinear := by
        have := hM.1
        exact ⟨fun c => isCocontinuousLinear_pointwise J _
            (fun _ => (MonoidalRightAction.curriedAction D.carrier M.carrier).obj c)
            (fun _ => M.toBimodCatB.rightAction_bilinear.1 c) (fun _ => Iso.refl _)
            (fun j {X Y} f =>
              ((Category.id_comp _).trans (Category.comp_id _)).symm),
          fun X => isCocontinuousLinear_pointwise_fixed J _
            (fun j => (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj (X.obj j))
            (fun j => M.toBimodCatB.rightAction_bilinear.2 _) (fun _ => Iso.refl _)
            (fun j {X Y} f =>
              ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩ }
  centering p (X : J ⥤ M.carrier) :=
    NatIso.ofComponents (fun j => M.centering p (X.obj j)) fun f => by
      have h := M.centering_naturality (𝟙 p) (X.map f)
      simp only [CategoryTheory.Functor.map_id, Center.id_f, MonoidalLeftAction.id_actionHom,
        MonoidalRightAction.actionHom_id] at h
      exact h
  centering_naturality f g := by ext j; exact M.centering_naturality f _
  centering_left p c X := by ext j; exact M.centering_left p c _
  centering_right p X d := by ext j; exact M.centering_right p _ d
  centering_tensor p q X := by ext j; exact M.centering_tensor p q _

variable {J}

/-- Evaluation at a place of the shape. -/
def diagramEval (j : J) : diagramBimod M hM J ⟶ M :=
  have := hM.1
  ⟨{ toBimoduleFunctor :=
      { toFunctor := (evaluation J M.carrier).obj j
        leftLinear := evaluationLeftLinear j
        rightLinear := evaluationRightLinear j
        isRightExactLinear := ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩
        middle := fun c (X : J ⥤ M.carrier) d => by
          change (TensorCat.BimoduleCategory.middleAssocIso c (X.obj j) d).hom ≫
              𝟙 _ ≫ c ⊴ₗ 𝟙 (X.obj j ⊙ᵣ d) =
            𝟙 _ ≫ 𝟙 (c ⊙ₗ X.obj j) ⊵ᵣ d ≫
              (TensorCat.BimoduleCategory.middleAssocIso c (X.obj j) d).hom
          simp }
     preservesColimits :=
       (inferInstance : PreservesColimitsOfSize.{u, u} ((evaluation J M.carrier).obj j)) },
    fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

variable {J' : Type u} [SmallCategory J']

/-- Reindexing of diagrams. -/
def diagramReindex (φ : J' ⥤ J) : diagramBimod M hM J ⟶ diagramBimod M hM J' :=
  have := hM.1
  have hF : IsCocontinuousLinear k ((Functor.whiskeringLeft J' J M.carrier).obj φ) :=
    ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, preservesColimits_of_evaluation _ fun j =>
      inferInstanceAs (PreservesColimitsOfSize.{u, u} ((evaluation J M.carrier).obj (φ.obj j)))⟩
  ⟨{ toBimoduleFunctor :=
      { toFunctor := (Functor.whiskeringLeft J' J M.carrier).obj φ
        leftLinear := whiskeringLeftLinear φ
        rightLinear := whiskeringRightLinear φ
        isRightExactLinear := hF.isRightExactLinear
        middle := fun c (X : J ⥤ M.carrier) d => by
          ext j
          change (TensorCat.BimoduleCategory.middleAssocIso c (X.obj (φ.obj j)) d).hom ≫
              𝟙 _ ≫ c ⊴ₗ 𝟙 (X.obj (φ.obj j) ⊙ᵣ d) =
            𝟙 _ ≫ 𝟙 (c ⊙ₗ X.obj (φ.obj j)) ⊵ᵣ d ≫
              (TensorCat.BimoduleCategory.middleAssocIso c (X.obj (φ.obj j)) d).hom
          simp }
     preservesColimits := hF.2.2 },
    fun _ _ => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable (J)

/-- Constant diagrams. -/
def diagramConst : M ⟶ diagramBimod M hM J :=
  have := hM.1
  have hF : IsCocontinuousLinear k (Functor.const J : M.carrier ⥤ J ⥤ M.carrier) :=
    ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩
  ⟨{ toBimoduleFunctor :=
      { toFunctor := Functor.const J
        leftLinear := constLeftLinear
        rightLinear := constRightLinear
        isRightExactLinear := hF.isRightExactLinear
        middle := fun c (m : M.carrier) d => by
          ext j
          change (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫
              𝟙 _ ≫ c ⊴ₗ 𝟙 (m ⊙ᵣ d) =
            𝟙 _ ≫ 𝟙 (c ⊙ₗ m) ⊵ᵣ d ≫
              (TensorCat.BimoduleCategory.middleAssocIso c m d).hom
          simp }
     preservesColimits := hF.2.2 },
    fun _ _ => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)⟩

end BraidedDualizability.RigidField
