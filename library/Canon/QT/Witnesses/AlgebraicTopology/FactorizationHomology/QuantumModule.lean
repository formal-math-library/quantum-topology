import Canon.AlgebraicTopology.FactorizationHomology.QuantumModule
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.LinearAlgebra.Basis.VectorSpace

universe u

open CategoryTheory Limits MonoidalCategory Opposite Cardinal Module

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.QuantumModule

attribute [local instance] fact_isRegular_aleph0

section Presentable

/-- `Hom(ℚ, -)` is the forgetful functor of `ModuleCat ℚ`. -/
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

/-- `ℚ` is a finitely presentable object of `ModuleCat ℚ`. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

/-- `ℚ` is a strong generator of `ModuleCat ℚ`. -/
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

/-- `Vect_ℚ` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_vect : IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

/-- `Vect_ℚ` is locally presentable. -/
theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

end Presentable

/-- `Vect_ℚ` as an object of `Pr ℚ`. -/
noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk _ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

/-- `vectPr` is locally finitely presentable. -/
instance : IsLocallyFinitelyPresentable.{0} vectPr := isLocallyFinitelyPresentable_vect

/-- The monoidal structure of `vectPr`, that of `ModuleCat ℚ`. -/
noncomputable instance : MonoidalCategory vectPr := inferInstanceAs (MonoidalCategory (ModuleCat ℚ))

section EilenbergWatts

/-- The morphism `ℚ ⟶ X`, `1 ↦ x`. -/
noncomputable def elt {X : ModuleCat.{0} ℚ} (x : X) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)

/-- `elt x ≫ f = elt (f x)`. -/
@[reassoc]
theorem elt_comp {X Y : ModuleCat.{0} ℚ} (x : X) (f : X ⟶ Y) : elt x ≫ f = elt (f x) := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

/-- `elt 1 = 𝟙 ℚ`. -/
theorem elt_one : elt (X := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ) = 𝟙 _ := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

/-- A basis of `X` exhibits `X` as a coproduct of copies of `ℚ`. -/
noncomputable def basisCofan (X : ModuleCat.{0} ℚ) :
    Cofan fun _ : Free.ChooseBasisIndex ℚ X => 𝟙_ (ModuleCat.{0} ℚ) :=
  Cofan.mk X fun i => elt (Free.chooseBasis ℚ X i)

/-- `basisCofan X` is a coproduct. -/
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

/-- `elt x` is the linear combination of the `elt` of the basis vectors. -/
theorem elt_eq_sum {X : ModuleCat.{0} ℚ} (x : X) :
    elt x = ∑ i ∈ ((Free.chooseBasis ℚ X).repr x).support,
      (Free.chooseBasis ℚ X).repr x i • elt (Free.chooseBasis ℚ X i) := by
  ext : 1
  apply LinearMap.ext_ring
  have := (Free.chooseBasis ℚ X).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
  simpa [elt] using this.symm

variable {E : Type u} [Category.{0} E]

/-- Morphisms out of `F X`, `F` cocontinuous, agreeing on every `F (elt x)` are equal. -/
theorem hom_ext_elt (F : ModuleCat.{0} ℚ ⥤ E) [PreservesColimitsOfSize.{0, 0} F]
    {X : ModuleCat.{0} ℚ} {Z : E} {g h : F.obj X ⟶ Z}
    (w : ∀ x : X, F.map (elt x) ≫ g = F.map (elt x) ≫ h) : g = h :=
  Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ _
    fun _ => w _

/-- Natural transformations out of a functor `Vect_ℚ ⥤ Vect_ℚ ⥤ E` cocontinuous in each
variable are equal as soon as their components at `(ℚ, ℚ)` are. -/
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

/-- The extension of `e : F ℚ ⟶ G ℚ` to `F X ⟶ G X`, along a basis of `X`. -/
noncomputable def extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) (X : ModuleCat.{0} ℚ) :
    F.obj X ⟶ G.obj X :=
  Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X))
    fun i => e ≫ G.map (elt (Free.chooseBasis ℚ X i))

/-- `extendApp e` restricts to `e` along every `elt x`. -/
@[reassoc]
theorem map_elt_extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) {X : ModuleCat.{0} ℚ} (x : X) :
    F.map (elt x) ≫ extendApp F G e X = e ≫ G.map (elt x) := by
  rw [elt_eq_sum x, F.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ i

/-- The natural transformation `F ⟶ G` extending `e : F ℚ ⟶ G ℚ` (Eilenberg–Watts). -/
noncomputable def extend (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) : F ⟶ G where
  app := extendApp F G e
  naturality X Y f := hom_ext_elt F fun x => by
    rw [← F.map_comp_assoc, elt_comp, map_elt_extendApp, map_elt_extendApp_assoc, ← G.map_comp,
      elt_comp]

/-- The component of `extend e` at `ℚ` is `e`. -/
theorem extend_app_unit (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) : (extend F G e).app (𝟙_ _) = e := by
  have := map_elt_extendApp F G e (X := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ)
  rwa [elt_one, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at this

/-- `extend` composes. -/
theorem extend_comp [PreservesColimitsOfSize.{0, 0} G] (H : ModuleCat.{0} ℚ ⥤ E) [H.Additive]
    (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _))
    (e' : G.obj (𝟙_ _) ⟶ H.obj (𝟙_ _)) : extend F G e ≫ extend G H e' = extend F H (e ≫ e') := by
  ext X
  refine hom_ext_elt F fun x => ?_
  change F.map (elt x) ≫ extendApp F G e X ≫ extendApp G H e' X =
    F.map (elt x) ≫ extendApp F H (e ≫ e') X
  rw [map_elt_extendApp_assoc, map_elt_extendApp, map_elt_extendApp, Category.assoc]

/-- `extend` of the identity. -/
theorem extend_id : extend F F (𝟙 _) = 𝟙 F := by
  ext X
  refine hom_ext_elt F fun x => ?_
  change F.map (elt x) ≫ extendApp F F (𝟙 _) X = F.map (elt x) ≫ 𝟙 _
  rw [map_elt_extendApp, Category.id_comp, Category.comp_id]

/-- The natural isomorphism `F ≅ G` of cocontinuous functors out of `Vect_ℚ` extending
`e : F ℚ ≅ G ℚ` (Eilenberg–Watts). -/
noncomputable def extendIso [PreservesColimitsOfSize.{0, 0} G] (e : F.obj (𝟙_ _) ≅ G.obj (𝟙_ _)) :
    F ≅ G where
  hom := extend F G e.hom
  inv := extend G F e.inv
  hom_inv_id := by rw [extend_comp, e.hom_inv_id, extend_id]
  inv_hom_id := by rw [extend_comp, e.inv_hom_id, extend_id]

end EilenbergWatts

section Square

/-- `tensorRight Y` is cocontinuous on `Vect_ℚ`. -/
instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- `X ⊗ -` is cocontinuous on `vectPr`. -/
instance (X : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (inferInstance : PreservesColimitsOfSize.{0, 0} (tensorLeft (show ModuleCat.{0} ℚ from X)))

/-- `- ⊗ Y` is cocontinuous on `vectPr`. -/
instance (Y : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  (inferInstance : PreservesColimitsOfSize.{0, 0} (tensorRight (show ModuleCat.{0} ℚ from Y)))

/-- `X ⊗ -` is additive on `vectPr`. -/
instance (X : vectPr) : (tensorLeft X).Additive :=
  (inferInstance : (tensorLeft (show ModuleCat.{0} ℚ from X)).Additive)

/-- `- ⊗ Y` is additive on `vectPr`. -/
instance (Y : vectPr) : (tensorRight Y).Additive :=
  (inferInstance : (tensorRight (show ModuleCat.{0} ℚ from Y)).Additive)

/-- `⊗ : Vect_ℚ × Vect_ℚ → Vect_ℚ` is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_tensor :
    Pr.IsBilinearCocontinuous ℚ (C := vectPr) (D := vectPr) (E := vectPr) (curriedTensor vectPr) :=
  ⟨fun X => ⟨(inferInstance : (tensorLeft (show ModuleCat.{0} ℚ from X)).Additive),
      (inferInstance : (tensorLeft (show ModuleCat.{0} ℚ from X)).Linear ℚ),
      (inferInstance : PreservesColimitsOfSize.{0, 0} (tensorLeft (show ModuleCat.{0} ℚ from X)))⟩,
    fun Y => ⟨(inferInstance : (tensorRight (show ModuleCat.{0} ℚ from Y)).Additive),
      (inferInstance : (tensorRight (show ModuleCat.{0} ℚ from Y)).Linear ℚ),
      (inferInstance :
        PreservesColimitsOfSize.{0, 0} (tensorRight (show ModuleCat.{0} ℚ from Y)))⟩⟩

variable {E : Pr.{0, 0, 1} ℚ}

/-- Precomposition with `⊗`, `F ↦ ((X, Y) ↦ F (X ⊗ Y))`. -/
noncomputable abbrev precompTensor (E : Pr.{0, 0, 1} ℚ) :=
  Pr.precomp (C := vectPr) (D := vectPr) (T := vectPr) (curriedTensor vectPr) E

/-- `Y ↦ F (ℚ ⊗ Y)` is cocontinuous. -/
theorem precompTensor_cocont₁ (F : vectPr ⟶ E) :
    PreservesColimitsOfSize.{0, 0} (((precompTensor E).obj F).obj (𝟙_ _)) :=
  preservesColimits_of_natIso (F := tensorLeft (𝟙_ vectPr) ⋙ F.functor) (Iso.refl _)

/-- `X ↦ F (X ⊗ Y)` is cocontinuous. -/
theorem precompTensor_cocont₂ (F : vectPr ⟶ E) (Y : vectPr) :
    PreservesColimitsOfSize.{0, 0} (((precompTensor E).obj F).flip.obj Y) :=
  preservesColimits_of_natIso (F := tensorRight Y ⋙ F.functor) (Iso.refl _)

/-- `precompTensor` is faithful. -/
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

/-- A 1-morphism out of `vectPr`, as a functor out of `ModuleCat ℚ`, is additive. -/
instance (F : vectPr ⟶ E) :
    @Functor.Additive (ModuleCat.{0} ℚ) E (ModuleCat.moduleCategory ℚ) _ ModuleCat.instPreadditive _
      F.functor :=
  F.additive

/-- A 1-morphism out of `vectPr`, as a functor out of `ModuleCat ℚ`, is cocontinuous. -/
instance (F : vectPr ⟶ E) :
    @PreservesColimitsOfSize.{0, 0} (ModuleCat.{0} ℚ) (ModuleCat.moduleCategory ℚ) E _ F.functor :=
  F.preservesColimits

/-- `precompTensor` is full: every natural transformation
`(X, Y) ↦ F (X ⊗ Y) ⟶ G (X ⊗ Y)`, invertible or not, comes from one `F ⟶ G`. -/
theorem precompTensor_map_surj {F G : vectPr ⟶ E}
    (φ : (precompTensor E).obj F ⟶ (precompTensor E).obj G) :
    ∃ ψ : F ⟶ G, (precompTensor E).map ψ = φ := by
  let e : F.functor.obj (𝟙_ vectPr) ⟶ G.functor.obj (𝟙_ vectPr) :=
    F.functor.map (λ_ _).inv ≫ (φ.app (𝟙_ _)).app (𝟙_ _) ≫ G.functor.map (λ_ _).hom
  let ψ : F.functor ⟶ G.functor := extend F.functor G.functor e
  refine ⟨ψ, natTrans_ext₂ (precompTensor_cocont₁ F) (precompTensor_cocont₂ F) ?_⟩
  have h := ψ.naturality (λ_ (𝟙_ vectPr)).hom
  have h1 : ψ.app (𝟙_ vectPr) = e := extend_app_unit _ _ _
  rw [h1] at h
  change ψ.app ((𝟙_ vectPr) ⊗ 𝟙_ vectPr) = (φ.app (𝟙_ vectPr)).app (𝟙_ vectPr)
  apply (cancel_mono (G.functor.map (λ_ (𝟙_ vectPr)).hom)).1
  refine h.symm.trans ?_
  exact (F.functor.mapIso (λ_ (𝟙_ vectPr))).hom_inv_id_assoc _

section Unit

variable (G : vectPr ⥤ vectPr ⥤ E)
  (hG : Pr.IsBilinearCocontinuous ℚ (C := vectPr) (D := vectPr) (E := E) G)

/-- The 1-morphism `Y ↦ G(ℚ, Y)`. -/
noncomputable def unitHom : vectPr ⟶ E where
  functor := G.obj (𝟙_ _)
  additive := (hG.1 _).fst
  linear := (hG.1 _).snd.1
  preservesColimits := (hG.1 _).snd.2

/-- The 1-morphism `X ↦ G(ℚ, X ⊗ Y)`. -/
noncomputable def rowHom (Y : vectPr) : vectPr ⟶ E where
  functor := tensorRight Y ⋙ G.obj (𝟙_ _)
  additive := by have := (hG.1 (𝟙_ vectPr)).fst; infer_instance
  linear := by have := (hG.1 (𝟙_ vectPr)).fst; infer_instance
  preservesColimits := by have := (hG.1 (𝟙_ vectPr)).snd.2; infer_instance

/-- The 1-morphism `X ↦ G(X, Y)`. -/
noncomputable def colHom (Y : vectPr) : vectPr ⟶ E where
  functor := G.flip.obj Y
  additive := (hG.2 Y).fst
  linear := (hG.2 Y).snd.1
  preservesColimits := (hG.2 Y).snd.2

/-- `G(ℚ, X ⊗ Y) ≅ G(X, Y)`, natural in `X`, extending `G(ℚ, λ_Y)`. -/
noncomputable def rowColIso (Y : vectPr) : (rowHom G hG Y).functor ≅ (colHom G hG Y).functor :=
  extendIso _ _ ((G.obj (𝟙_ vectPr)).mapIso (λ_ Y))

/-- `rowColIso` is natural in `Y`. -/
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

/-- `G(ℚ, X ⊗ Y) ≅ G(X, Y)`, natural in `X` and `Y`. -/
noncomputable def unitHomIso : (precompTensor E).obj (unitHom G hG) ≅ G :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun Y => (rowColIso G hG Y).app X)
      fun f => rowColIso_naturality G hG X f)
    fun f => NatTrans.ext (funext fun Y => (rowColIso G hG Y).hom.naturality f)

end Unit

/-- `Vect_ℚ ⊠ Vect_ℚ = Vect_ℚ` in `LFP_ℚ` (Cooke's Kelly–Deligne tensor product), with universal
functor `ι(X, Y) = X ⊗ Y`: `Vect_ℚ` is locally finitely presentable, and for every locally
finitely presentable `E`, precomposition with `⊗` is an equivalence of categories
`Cocont(Vect_ℚ, E) ≃ Cocont(Vect_ℚ, Vect_ℚ; E)` — full and faithful on all natural
transformations, essentially surjective by Eilenberg–Watts (`extendIso`). The unit object of
`(LFP_ℚ, ⊠)` tensored with itself.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.7.
Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
noncomputable def vectSquare : Pr.KellyDeligneTensor vectPr vectPr where
  pt := vectPr
  ι := curriedTensor vectPr
  isBilinearCocontinuous := isBilinearCocontinuous_tensor
  full _ _ := ⟨fun {_ _} φ => precompTensor_map_surj φ⟩
  faithful _ _ := ⟨fun {_ _} {_ _} h => precompTensor_map_injective h⟩
  exists_iso _ _ G hG :=⟨unitHom G hG, ⟨unitHomIso G hG⟩⟩

end Square

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.QuantumModule

