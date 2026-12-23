import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Opposite.Sanity
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.LinearAlgebra.Basis.VectorSpace


universe u

open CategoryTheory Limits MonoidalCategory Opposite Cardinal Module

namespace QT.Witnesses.CategoryTheory.Monoidal.Module.Opposite

attribute [local instance] fact_isRegular_aleph0

section Presentable

def coyonedaSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M x)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp
      right_inv := fun x => by simp }

theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

theorem isStrongGenerator_self :
    (ObjectProperty.ofObj fun _ : Unit => ModuleCat.of ℚ ℚ).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i _ hi => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext fun x => ?_
    have := h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x))
    simpa using congrArg (fun φ => φ.hom 1) this
  · have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 inferInstance
    have hsurj : Function.Surjective i.hom := fun y => by
      obtain ⟨f, hf⟩ := hi _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
      exact ⟨f.hom 1, by simpa using congrArg (fun φ => φ.hom 1) hf⟩
    exact (ConcreteCategory.isIso_iff_bijective i).2 ⟨hinj, hsurj⟩

theorem isLocallyFinitelyPresentable_vect :
    IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

def ihomForgetIso (X : ModuleCat.{0} ℚ) :
    ihom X ⋙ forget (ModuleCat.{0} ℚ) ≅ coyoneda.obj (op X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

theorem isFinitelyAccessible_ihom {X : ModuleCat.{0} ℚ} (hX : IsFinitelyPresentable.{0} X) :
    (ihom X).IsFinitelyAccessible.{0} := by
  have := hX
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ?_⟩
  have : PreservesColimitsOfShape J (ihom X ⋙ forget (ModuleCat.{0} ℚ)) :=
    preservesColimitsOfShape_of_natIso (ihomForgetIso X).symm
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{0} ℚ)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (ihom X) (forget (ModuleCat.{0} ℚ))

theorem isFinitelyPresentable_tensorObj {X Y : ModuleCat.{0} ℚ}
    (hX : IsFinitelyPresentable.{0} X) (hY : IsFinitelyPresentable.{0} Y) :
    IsFinitelyPresentable.{0} (X ⊗ Y) := by
  have := hY
  have := isFinitelyAccessible_ihom hX
  exact (ihom.adjunction X).isCardinalPresentable_leftAdjoint_obj ℵ₀ Y

end Presentable

noncomputable def vectLFP : LFPCat.{0, 0, 1} ℚ :=
  @LFPCat.mk _ _ ⟨ModuleCat.{0} ℚ⟩ isLocallyFinitelyPresentable_vect

noncomputable instance : MonoidalCategory vectLFP :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

noncomputable instance : SymmetricCategory vectLFP :=
  inferInstanceAs (SymmetricCategory (ModuleCat.{0} ℚ))

instance preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

theorem additive_tensorLeft (X : ModuleCat.{0} ℚ) : (tensorLeft X).Additive :=
  inferInstance

theorem additive_tensorRight (Y : ModuleCat.{0} ℚ) : (tensorRight Y).Additive :=
  inferInstance

theorem linear_tensorRight (Y : ModuleCat.{0} ℚ) : (tensorRight Y).Linear ℚ :=
  inferInstance

theorem isBilinearCocontinuous_tensor :
    Pr.IsBilinearCocontinuous ℚ (C := vectLFP.toPr) (D := vectLFP.toPr) (E := vectLFP.toPr)
      (curriedTensor vectLFP.toPr) :=
  ⟨fun (X : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorLeft X).Additive),
      (inferInstance : (tensorLeft X).Linear ℚ), preservesColimits_tensorLeft X⟩,
    fun (Y : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorRight Y).Additive),
      (inferInstance : (tensorRight Y).Linear ℚ), preservesColimits_tensorRight Y⟩⟩

instance vectIsTensorCategory : LFPCat.IsTensorCategory vectLFP where
  isBilinearCocontinuous_tensor := isBilinearCocontinuous_tensor
  isFinitelyPresentable_tensorUnit := isFinitelyPresentable_self
  isFinitelyPresentable_tensorObj hX hY := isFinitelyPresentable_tensorObj hX hY

theorem vectIsRightModuleCategory : LFPCat.IsRightModuleCategory vectLFP vectLFP :=
  LFPCat.isRightModuleCategory_self vectLFP

theorem vectIsLeftModuleCategory : LFPCat.IsLeftModuleCategory vectLFP vectLFP :=
  LFPCat.isLeftModuleCategory_self vectLFP

@[instance_reducible]
noncomputable def vectBimoduleCategory : LFPCat.BimoduleCategory vectLFP vectLFP vectLFP :=
  (LFPCat.exists_bimoduleCategory_self vectLFP).choose

theorem vectBimoduleCategory_middleAssoc (a m b : vectLFP) :
    MonoidalCategory.BimoduleAction.middleAssoc
      (self := vectBimoduleCategory.toBimoduleCategory.toBimoduleAction) a m b = α_ a m b :=
  (LFPCat.exists_bimoduleCategory_self vectLFP).choose_spec a m b

section Square

noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk _ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

noncomputable instance : MonoidalCategory vectPr := inferInstanceAs (MonoidalCategory (ModuleCat ℚ))

noncomputable instance : SymmetricCategory vectPr :=
  inferInstanceAs (SymmetricCategory (ModuleCat ℚ))

noncomputable def elt {X : ModuleCat.{0} ℚ} (x : X) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)

@[reassoc]
theorem elt_comp {X Y : ModuleCat.{0} ℚ} (x : X) (f : X ⟶ Y) : elt x ≫ f = elt (f x) := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

theorem elt_one : elt (X := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ) = 𝟙 _ := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

noncomputable def basisCofan (X : ModuleCat.{0} ℚ) :
    Cofan fun _ : Free.ChooseBasisIndex ℚ X => 𝟙_ (ModuleCat.{0} ℚ) :=
  Cofan.mk X fun i => elt (Free.chooseBasis ℚ X i)

noncomputable def basisCofanIsColimit (X : ModuleCat.{0} ℚ) : IsColimit (basisCofan X) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom ((Free.chooseBasis ℚ X).constr ℚ fun i => (s.inj i).hom 1))
    (fun s _ => by
      ext : 1
      apply LinearMap.ext_ring
      simp [basisCofan, elt])
    (fun s m hm => by
      refine ModuleCat.hom_ext (Eq.symm (Basis.constr_eq _ ℚ fun i => ?_))
      have h1 : ((basisCofan X).inj i ≫ m).hom 1 = m.hom (Free.chooseBasis ℚ X i) := by
        change m.hom (LinearMap.toSpanSingleton ℚ X _ 1) = _
        simp
      exact (congrArg (fun φ => φ.hom (1 : ℚ)) (hm i)).symm.trans h1)

theorem elt_eq_sum {X : ModuleCat.{0} ℚ} (x : X) :
    elt x = ∑ i ∈ ((Free.chooseBasis ℚ X).repr x).support,
      (Free.chooseBasis ℚ X).repr x i • elt (Free.chooseBasis ℚ X i) := by
  ext : 1
  apply LinearMap.ext_ring
  have := (Free.chooseBasis ℚ X).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
  simpa [elt] using this.symm

section EilenbergWatts

variable {E : Type u} [Category.{0} E]

theorem hom_ext_elt (F : ModuleCat.{0} ℚ ⥤ E) [PreservesColimitsOfSize.{0, 0} F]
    {X : ModuleCat.{0} ℚ} {Z : E} {g h : F.obj X ⟶ Z}
    (w : ∀ x : X, F.map (elt x) ≫ g = F.map (elt x) ≫ h) : g = h :=
  Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ _
    fun _ => w _

theorem natTrans_ext₂ {H K : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ ⥤ E}
    (hH₁ : PreservesColimitsOfSize.{0, 0} (H.obj (𝟙_ _)))
    (hH₂ : ∀ Y, PreservesColimitsOfSize.{0, 0} (H.flip.obj Y)) {α β : H ⟶ K}
    (h : (α.app (𝟙_ _)).app (𝟙_ _) = (β.app (𝟙_ _)).app (𝟙_ _)) : α = β := by
  have h₁ : α.app (𝟙_ _) = β.app (𝟙_ _) := by
    ext Y
    exact hom_ext_elt (H.obj (𝟙_ _)) fun y => by rw [NatTrans.naturality, NatTrans.naturality, h]
  ext X Y
  have := hH₂ Y
  exact hom_ext_elt (H.flip.obj Y) fun x => by
    simp only [Functor.flip_obj_map]
    rw [NatTrans.naturality_app, NatTrans.naturality_app, h₁]

variable [Preadditive E] [Linear ℚ E] (F G : ModuleCat.{0} ℚ ⥤ E) [F.Additive] [G.Additive]
  [PreservesColimitsOfSize.{0, 0} F]

noncomputable def extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) (X : ModuleCat.{0} ℚ) :
    F.obj X ⟶ G.obj X :=
  Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X))
    fun i => e ≫ G.map (elt (Free.chooseBasis ℚ X i))

@[reassoc]
theorem map_elt_extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) {X : ModuleCat.{0} ℚ} (x : X) :
    F.map (elt x) ≫ extendApp F G e X = e ≫ G.map (elt x) := by
  rw [elt_eq_sum x, F.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ i

noncomputable def extend (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) : F ⟶ G where
  app := extendApp F G e
  naturality X Y f := hom_ext_elt F fun x => by
    rw [← F.map_comp_assoc, elt_comp, map_elt_extendApp, map_elt_extendApp_assoc, ← G.map_comp,
      elt_comp]

theorem extend_app_unit (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) : (extend F G e).app (𝟙_ _) = e := by
  have := map_elt_extendApp F G e (X := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ)
  rwa [elt_one, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at this

theorem extend_comp [PreservesColimitsOfSize.{0, 0} G] (H : ModuleCat.{0} ℚ ⥤ E) [H.Additive]
    (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _))
    (e' : G.obj (𝟙_ _) ⟶ H.obj (𝟙_ _)) : extend F G e ≫ extend G H e' = extend F H (e ≫ e') := by
  ext X
  refine hom_ext_elt F fun x => ?_
  change F.map (elt x) ≫ extendApp F G e X ≫ extendApp G H e' X =
    F.map (elt x) ≫ extendApp F H (e ≫ e') X
  rw [map_elt_extendApp_assoc, map_elt_extendApp, map_elt_extendApp, Category.assoc]

theorem extend_id : extend F F (𝟙 _) = 𝟙 F := by
  ext X
  refine hom_ext_elt F fun x => ?_
  change F.map (elt x) ≫ extendApp F F (𝟙 _) X = F.map (elt x) ≫ 𝟙 _
  rw [map_elt_extendApp, Category.id_comp, Category.comp_id]

noncomputable def extendIso [PreservesColimitsOfSize.{0, 0} G] (e : F.obj (𝟙_ _) ≅ G.obj (𝟙_ _)) :
    F ≅ G where
  hom := extend F G e.hom
  inv := extend G F e.inv
  hom_inv_id := by rw [extend_comp, e.hom_inv_id, extend_id]
  inv_hom_id := by rw [extend_comp, e.inv_hom_id, extend_id]

end EilenbergWatts

variable {E : Pr.{0, 0, 1} ℚ}

noncomputable abbrev precompTensor (E : Pr.{0, 0, 1} ℚ) :=
  Pr.precomp (C := vectPr) (D := vectPr) (T := vectPr) (curriedTensor vectPr) E

instance (X : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ)

instance (Y : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ)

instance (X : vectPr) : (tensorLeft X).Additive :=
  additive_tensorLeft X

instance (Y : vectPr) : (tensorRight Y).Additive :=
  additive_tensorRight Y

instance (Y : vectPr) : (tensorRight Y).Linear ℚ :=
  linear_tensorRight Y

theorem isBilinearCocontinuous_tensor_pr :
    Pr.IsBilinearCocontinuous ℚ (C := vectPr) (D := vectPr) (E := vectPr) (curriedTensor vectPr) :=
  isBilinearCocontinuous_tensor

instance vectPrIsTensorCategory : Pr.IsTensorCategory ℚ vectPr :=
  ⟨isBilinearCocontinuous_tensor_pr⟩

theorem precompTensor_cocont₁ (F : vectPr ⟶ E) :
    PreservesColimitsOfSize.{0, 0} (((precompTensor E).obj F).obj (𝟙_ _)) :=
  preservesColimits_of_natIso (F := tensorLeft (𝟙_ vectPr) ⋙ F.functor) (Iso.refl _)

theorem precompTensor_cocont₂ (F : vectPr ⟶ E) (Y : vectPr) :
    PreservesColimitsOfSize.{0, 0} (((precompTensor E).obj F).flip.obj Y) :=
  preservesColimits_of_natIso (F := tensorRight Y ⋙ F.functor) (Iso.refl _)

theorem precompTensor_map_injective {F G : vectPr ⟶ E} {ψ ψ' : F ⟶ G}
    (h : (precompTensor E).map ψ = (precompTensor E).map ψ') : ψ = ψ' := by
  refine NatTrans.ext (funext fun Y => ?_)
  rw [← cancel_epi (F.functor.map (λ_ Y).hom)]
  have h₁ := (show F.functor ⟶ G.functor from ψ).naturality (λ_ Y).hom
  have h₂ := (show F.functor ⟶ G.functor from ψ').naturality (λ_ Y).hom
  dsimp at h₁ h₂
  rw [h₁, h₂]
  congr 1
  exact congrArg (fun η => NatTrans.app (NatTrans.app η (𝟙_ vectPr)) Y) h

instance (F : vectPr ⟶ E) :
    @Functor.Additive (ModuleCat.{0} ℚ) E (ModuleCat.moduleCategory ℚ) _ ModuleCat.instPreadditive _
      F.functor :=
  F.additive

instance (F : vectPr ⟶ E) :
    @PreservesColimitsOfSize.{0, 0} (ModuleCat.{0} ℚ) (ModuleCat.moduleCategory ℚ) E _ F.functor :=
  F.preservesColimits

theorem precompTensor_iso_surj {F G : vectPr ⟶ E}
    (φ : (precompTensor E).obj F ≅ (precompTensor E).obj G) :
    ∃ ψ : F ≅ G, (precompTensor E).map ψ.hom = φ.hom := by
  let e : F.functor.obj (𝟙_ vectPr) ≅ G.functor.obj (𝟙_ vectPr) :=
    F.functor.mapIso (λ_ _).symm ≪≫ (φ.app (𝟙_ _)).app (𝟙_ _) ≪≫ G.functor.mapIso (λ_ _)
  let ψ : F.functor ≅ G.functor := extendIso F.functor G.functor e
  refine ⟨Pr.Hom.mkIso ψ, natTrans_ext₂ (precompTensor_cocont₁ F) (precompTensor_cocont₂ F) ?_⟩
  have h := ψ.hom.naturality (λ_ (𝟙_ vectPr)).hom
  have h1 : ψ.hom.app (𝟙_ vectPr) = e.hom := extend_app_unit _ _ _
  rw [h1] at h
  change ψ.hom.app ((𝟙_ vectPr) ⊗ 𝟙_ vectPr) = (φ.hom.app (𝟙_ vectPr)).app (𝟙_ vectPr)
  apply (cancel_mono (G.functor.map (λ_ (𝟙_ vectPr)).hom)).1
  refine h.symm.trans ?_
  exact (F.functor.mapIso (λ_ (𝟙_ vectPr))).hom_inv_id_assoc _

section Unit

variable (G : vectPr ⥤ vectPr ⥤ E)
  (hG : Pr.IsBilinearCocontinuous ℚ (C := vectPr) (D := vectPr) (E := E) G)

noncomputable def unitHom : vectPr ⟶ E where
  functor := G.obj (𝟙_ _)
  additive := (hG.1 _).fst
  linear := (hG.1 _).snd.1
  preservesColimits := (hG.1 _).snd.2

noncomputable def rowHom (Y : vectPr) : vectPr ⟶ E where
  functor := tensorRight Y ⋙ G.obj (𝟙_ _)
  additive := by have := (hG.1 (𝟙_ vectPr)).fst; infer_instance
  linear := by have := (hG.1 (𝟙_ vectPr)).fst; infer_instance
  preservesColimits := by have := (hG.1 (𝟙_ vectPr)).snd.2; infer_instance

noncomputable def colHom (Y : vectPr) : vectPr ⟶ E where
  functor := G.flip.obj Y
  additive := (hG.2 Y).fst
  linear := (hG.2 Y).snd.1
  preservesColimits := (hG.2 Y).snd.2

noncomputable def rowColIso (Y : vectPr) : (rowHom G hG Y).functor ≅ (colHom G hG Y).functor :=
  extendIso _ _ ((G.obj (𝟙_ vectPr)).mapIso (λ_ Y))

theorem rowColIso_naturality (X : vectPr) {Y Y' : vectPr} (f : Y ⟶ Y') :
    (G.obj (𝟙_ vectPr)).map (X ◁ f) ≫ (rowColIso G hG Y').hom.app X =
      (rowColIso G hG Y).hom.app X ≫ (G.obj X).map f := by
  refine hom_ext_elt (rowHom G hG Y).functor fun x => ?_
  let u : 𝟙_ vectPr ⟶ X := elt x
  have h₁ : (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ (rowColIso G hG Y).hom.app X =
      (G.obj (𝟙_ vectPr)).map (λ_ Y).hom ≫ (G.map u).app Y :=
    map_elt_extendApp (rowHom G hG Y).functor (colHom G hG Y).functor _ x
  have h₂ : (G.obj (𝟙_ vectPr)).map (u ▷ Y') ≫ (rowColIso G hG Y').hom.app X =
      (G.obj (𝟙_ vectPr)).map (λ_ Y').hom ≫ (G.map u).app Y' :=
    map_elt_extendApp (rowHom G hG Y').functor (colHom G hG Y').functor _ x
  change (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ ((G.obj (𝟙_ vectPr)).map (X ◁ f) ≫
      (rowColIso G hG Y').hom.app X) =
    (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ ((rowColIso G hG Y).hom.app X ≫ (G.obj X).map f)
  have hx : (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ (G.obj (𝟙_ vectPr)).map (X ◁ f) =
      (G.obj (𝟙_ vectPr)).map (𝟙_ _ ◁ f) ≫ (G.obj (𝟙_ vectPr)).map (u ▷ Y') := by
    rw [← Functor.map_comp, ← Functor.map_comp, whisker_exchange]
  have hy : (G.obj (𝟙_ vectPr)).map (𝟙_ _ ◁ f) ≫ (G.obj (𝟙_ vectPr)).map (λ_ Y').hom =
      (G.obj (𝟙_ vectPr)).map (λ_ Y).hom ≫ (G.obj (𝟙_ vectPr)).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
  refine ((reassoc_of% hx) _).trans ?_
  refine (congrArg (_ ≫ ·) h₂).trans ?_
  refine ((reassoc_of% hy) _).trans ?_
  refine (congrArg (_ ≫ ·) ((G.map u).naturality f)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)

noncomputable def unitHomIso : (precompTensor E).obj (unitHom G hG) ≅ G :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun Y => (rowColIso G hG Y).app X)
      fun f => rowColIso_naturality G hG X f)
    fun f => NatTrans.ext (funext fun Y => (rowColIso G hG Y).hom.naturality f)

end Unit

@[reducible] noncomputable def vectSquare : Pr.DeligneKellyTensor vectPr vectPr where
  pt := vectPr
  ι := curriedTensor vectPr
  isBilinearCocontinuous := isBilinearCocontinuous_tensor_pr
  core_full E := ⟨fun {F G} φ => by
    obtain ⟨ψ, hψ⟩ := precompTensor_iso_surj φ.iso
    exact ⟨⟨ψ⟩, Core.hom_ext hψ⟩⟩
  core_faithful E := ⟨fun {_ _} {ψ ψ'} h =>
    Core.hom_ext (precompTensor_map_injective (congrArg (fun f => f.iso.hom) h))⟩
  exists_iso E G hG := ⟨unitHom G hG, ⟨unitHomIso G hG⟩⟩

end Square


end QT.Witnesses.CategoryTheory.Monoidal.Module.Opposite
