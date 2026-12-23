/-
The two outer actions on a category of cocontinuous module functors, after Douglas,
Schommer-Pries and Snyder, Dualizable tensor categories.
-/
import Canon.Lemmas.Published5.MiddleLineator
import Canon.Published5.CocontinuousModuleFunctor.Category

/-!
# Categories of module functors as bimodule categories

Let `M` be a `C`–`D`-bimodule category and `N` a `C`–`E`-bimodule category in the presentable
setting. The right actions of `D` on `M` and of `E` on `N` commute with the left actions of `C`,
so that `m ↦ m ⊙ᵣ d` and `n ↦ n ⊙ᵣ e` are `C`-module functors. Composition with them turns the
category `Fun_C(M, N)` of cocontinuous `C`-module functors into a `D`–`E`-bimodule category.

## Main definitions

* `Published5.CocontinuousModuleFunctor.comp F G`: the composite of `F : M → N` and `G : N → P`.
* `Published5.CocontinuousModuleFunctor.actionRight M d`: the module functor `m ↦ m ⊙ᵣ d`.
* `Published5.CocontinuousModuleFunctor.leftAction M N`: the left action of `D` on `Fun_C(M, N)`,
  with `(d ⊙ₗ F) m = F (m ⊙ᵣ d)`.
* `Published5.CocontinuousModuleFunctor.rightAction M N`: the right action of `E` on `Fun_C(M, N)`,
  with `(F ⊙ᵣ e) m = F m ⊙ᵣ e`.
* `Published5.CocontinuousModuleFunctor.bimoduleCategory M N`: the category `Fun_C(M, N)` as a
  `D`–`E`-bimodule category.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

namespace CocontinuousModuleFunctor

variable {M : BimodCatB C D} {N : BimodCatB C E}

section Composition

variable {E' : TensCat k} {P : BimodCatB C E'}

/-- The composite of two cocontinuous module functors, the first one applied first. -/
def comp (F : CocontinuousModuleFunctor M N) (G : CocontinuousModuleFunctor N P) :
    CocontinuousModuleFunctor M P where
  functor := F.functor ⋙ G.functor
  leftLinear := TensorCat.leftLinearComp F.functor G.functor
  isCocontinuousLinear := F.isCocontinuousLinear.comp k G.isCocontinuousLinear

/-- A composite of module functors on objects. -/
@[simp]
theorem comp_obj (F : CocontinuousModuleFunctor M N) (G : CocontinuousModuleFunctor N P)
    (m : M.carrier) : (F.comp G).functor.obj m = G.functor.obj (F.functor.obj m) :=
  rfl

/-- A composite of module functors on morphisms. -/
@[simp]
theorem comp_map (F : CocontinuousModuleFunctor M N) (G : CocontinuousModuleFunctor N P)
    {m m' : M.carrier} (f : m ⟶ m') :
    (F.comp G).functor.map f = G.functor.map (F.functor.map f) :=
  rfl

/-- The isomorphisms `G (F (c ⊙ₗ m)) ≅ c ⊙ₗ G (F m)` of a composite of module functors. -/
@[simp]
theorem comp_δₗ (F : CocontinuousModuleFunctor M N) (G : CocontinuousModuleFunctor N P)
    (c : C.carrier) (m : M.carrier) :
    δₗ (F.comp G).functor c m =
      G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c (F.functor.obj m) :=
  rfl

/-- A morphism `G ⟶ H` gives a morphism between the composites with a module functor that is
applied first. -/
noncomputable def whiskerLeft (F : CocontinuousModuleFunctor M N)
    {G H : CocontinuousModuleFunctor N P} (η : G ⟶ H) : F.comp G ⟶ F.comp H :=
  homMk (Functor.whiskerLeft F.functor (natTrans η))
    (isLeftModuleTransformation_whiskerLeft F.functor (isLeftModuleTransformation η))

/-- A morphism `F ⟶ G` gives a morphism between the composites with a module functor that is
applied afterwards. -/
noncomputable def whiskerRight {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G)
    (H : CocontinuousModuleFunctor N P) : F.comp H ⟶ G.comp H :=
  homMk (Functor.whiskerRight (natTrans η) H.functor)
    (isLeftModuleTransformation_whiskerRight (isLeftModuleTransformation η) H.functor)

/-- The components of a morphism composed with a module functor that is applied first. -/
@[simp]
theorem natTrans_whiskerLeft_app (F : CocontinuousModuleFunctor M N)
    {G H : CocontinuousModuleFunctor N P} (η : G ⟶ H) (m : M.carrier) :
    (natTrans (F.whiskerLeft η)).app m = (natTrans η).app (F.functor.obj m) :=
  NatTrans.congr_app (natTrans_homMk (F := F.comp G) (G := F.comp H) _ _) m

/-- The components of a morphism composed with a module functor that is applied afterwards. -/
@[simp]
theorem natTrans_whiskerRight_app {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G)
    (H : CocontinuousModuleFunctor N P) (m : M.carrier) :
    (natTrans (whiskerRight η H)).app m = H.functor.map ((natTrans η).app m) :=
  NatTrans.congr_app (natTrans_homMk (F := F.comp H) (G := G.comp H) _ _) m

/-- An isomorphism `G ≅ H` gives an isomorphism between the composites with a module functor that
is applied first. -/
@[simps]
noncomputable def whiskerLeftIso (F : CocontinuousModuleFunctor M N)
    {G H : CocontinuousModuleFunctor N P} (e : G ≅ H) : F.comp G ≅ F.comp H where
  hom := F.whiskerLeft e.hom
  inv := F.whiskerLeft e.inv
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- An isomorphism `F ≅ G` gives an isomorphism between the composites with a module functor that
is applied afterwards. -/
@[simps]
noncomputable def whiskerRightIso {F G : CocontinuousModuleFunctor M N} (e : F ≅ G)
    (H : CocontinuousModuleFunctor N P) : F.comp H ≅ G.comp H where
  hom := whiskerRight e.hom H
  inv := whiskerRight e.inv H
  hom_inv_id := by ext; simp [← Functor.map_comp]
  inv_hom_id := by ext; simp [← Functor.map_comp]

variable (M) in
/-- The identity functor, with the identities as isomorphisms `c ⊙ₗ m ≅ c ⊙ₗ m`. -/
def id : CocontinuousModuleFunctor M M where
  functor := 𝟭 M.carrier
  leftLinear := TensorCat.leftLinearId
  isCocontinuousLinear := isCocontinuousLinear_id k

/-- The identity module functor on objects. -/
@[simp]
theorem id_obj (m : M.carrier) : (id M).functor.obj m = m :=
  rfl

/-- The identity module functor on morphisms. -/
@[simp]
theorem id_map {m m' : M.carrier} (f : m ⟶ m') : (id M).functor.map f = f :=
  rfl

/-- The isomorphisms `c ⊙ₗ m ≅ c ⊙ₗ m` of the identity module functor are identities. -/
@[simp]
theorem id_δₗ (c : C.carrier) (m : M.carrier) : δₗ (id M).functor c m = 𝟙 (c ⊙ₗ m) :=
  rfl

variable {E'' : TensCat k} {Q : BimodCatB C E''}

/-- Composition of module functors is associative. The components of the isomorphism are
identities. -/
noncomputable def associator (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (H : CocontinuousModuleFunctor P Q) :
    (F.comp G).comp H ≅ F.comp (G.comp H) :=
  isoMk (Functor.associator F.functor G.functor H.functor) fun c m => by
    change (H.functor.map (G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c _) ≫
        δₗ H.functor c _) ≫ c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ H.functor.map (G.functor.map (δₗ F.functor c m)) ≫
        H.functor.map (δₗ G.functor c _) ≫ δₗ H.functor c _
    simp

/-- The components of the associator of module functors are identities. -/
@[simp]
theorem natTrans_associator_hom_app (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (H : CocontinuousModuleFunctor P Q) (m : M.carrier) :
    (natTrans (associator F G H).hom).app m =
      𝟙 (H.functor.obj (G.functor.obj (F.functor.obj m))) :=
  NatTrans.congr_app
    (natTrans_homMk (F := (F.comp G).comp H) (G := F.comp (G.comp H)) _ _) m

/-- The components of the inverse of the associator of module functors are identities. -/
@[simp]
theorem natTrans_associator_inv_app (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (H : CocontinuousModuleFunctor P Q) (m : M.carrier) :
    (natTrans (associator F G H).inv).app m =
      𝟙 (H.functor.obj (G.functor.obj (F.functor.obj m))) :=
  NatTrans.congr_app
    (natTrans_homMk (F := F.comp (G.comp H)) (G := (F.comp G).comp H) _ _) m

/-- The identity functor is a left unit for the composition of module functors. The components of
the isomorphism are identities. -/
noncomputable def leftUnitor (F : CocontinuousModuleFunctor M N) : (id M).comp F ≅ F :=
  isoMk (Functor.leftUnitor F.functor) fun c m => by
    change (F.functor.map (𝟙 (c ⊙ₗ m)) ≫ δₗ F.functor c m) ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.functor c m
    simp

/-- The identity functor is a right unit for the composition of module functors. The components of
the isomorphism are identities. -/
noncomputable def rightUnitor (F : CocontinuousModuleFunctor M N) : F.comp (id N) ≅ F :=
  isoMk (Functor.rightUnitor F.functor) fun c m => by
    change (δₗ F.functor c m ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.functor c m
    simp

/-- The components of the left unitor of module functors are identities. -/
@[simp]
theorem natTrans_leftUnitor_hom_app (F : CocontinuousModuleFunctor M N) (m : M.carrier) :
    (natTrans (leftUnitor F).hom).app m = 𝟙 (F.functor.obj m) :=
  NatTrans.congr_app (natTrans_homMk (F := (id M).comp F) (G := F) _ _) m

/-- The components of the inverse of the left unitor of module functors are identities. -/
@[simp]
theorem natTrans_leftUnitor_inv_app (F : CocontinuousModuleFunctor M N) (m : M.carrier) :
    (natTrans (leftUnitor F).inv).app m = 𝟙 (F.functor.obj m) :=
  NatTrans.congr_app (natTrans_homMk (F := F) (G := (id M).comp F) _ _) m

/-- The components of the right unitor of module functors are identities. -/
@[simp]
theorem natTrans_rightUnitor_hom_app (F : CocontinuousModuleFunctor M N) (m : M.carrier) :
    (natTrans (rightUnitor F).hom).app m = 𝟙 (F.functor.obj m) :=
  NatTrans.congr_app (natTrans_homMk (F := F.comp (id N)) (G := F) _ _) m

/-- The components of the inverse of the right unitor of module functors are identities. -/
@[simp]
theorem natTrans_rightUnitor_inv_app (F : CocontinuousModuleFunctor M N) (m : M.carrier) :
    (natTrans (rightUnitor F).inv).app m = 𝟙 (F.functor.obj m) :=
  NatTrans.congr_app (natTrans_homMk (F := F) (G := F.comp (id N)) _ _) m

end Composition

section ActionRight

/-- The cocontinuous `C`-module functor `m ↦ m ⊙ᵣ d` on a `C`–`D`-bimodule category. Its
isomorphisms `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` are the middle associators. -/
def actionRight (M : BimodCatB C D) (d : D.carrier) : CocontinuousModuleFunctor M M where
  functor := MonoidalRightAction.actionRight M.carrier d
  leftLinear := leftLinearActionRight d
  isCocontinuousLinear := M.rightAction_bilinear.1 d

/-- The module functor `m ↦ m ⊙ᵣ d` on objects. -/
@[simp]
theorem actionRight_obj (d : D.carrier) (m : M.carrier) :
    (actionRight M d).functor.obj m = m ⊙ᵣ d :=
  rfl

/-- The module functor `m ↦ m ⊙ᵣ d` on morphisms. -/
@[simp]
theorem actionRight_map (d : D.carrier) {m m' : M.carrier} (f : m ⟶ m') :
    (actionRight M d).functor.map f = f ⊵ᵣ d :=
  rfl

/-- The isomorphisms of the module functor `m ↦ m ⊙ᵣ d` are the middle associators. -/
@[simp]
theorem actionRight_δₗ (d : D.carrier) (c : C.carrier) (m : M.carrier) :
    δₗ (actionRight M d).functor c m = (TensorCat.BimoduleCategory.middleAssocIso c m d).hom :=
  rfl

/-- The morphism of module functors `m ⊙ᵣ d ⟶ m ⊙ᵣ d'` given by a morphism `d ⟶ d'`. -/
noncomputable def actionRightMap (M : BimodCatB C D) {d d' : D.carrier} (f : d ⟶ d') :
    actionRight M d ⟶ actionRight M d' :=
  homMk ((MonoidalRightAction.curriedAction D.carrier M.carrier).map f)
    (isLeftModuleTransformation_map f)

/-- The components of the morphism of module functors given by a morphism `d ⟶ d'`. -/
@[simp]
theorem natTrans_actionRightMap_app {d d' : D.carrier} (f : d ⟶ d') (m : M.carrier) :
    (natTrans (actionRightMap M f)).app m = m ⊴ᵣ f :=
  NatTrans.congr_app (natTrans_homMk (F := actionRight M d) (G := actionRight M d') _ _) m

/-- Acting with `d ⊗ d'` is acting with `d` and then with `d'`. The components of the isomorphism
are the associators of the right action. -/
noncomputable def actionRightTensor (M : BimodCatB C D) (d d' : D.carrier) :
    actionRight M (d ⊗ d') ≅ (actionRight M d).comp (actionRight M d') :=
  isoMk (actionRightTensorIso M.carrier d d') (isLeftModuleTransformation_tensor d d')

/-- Acting with the unit object is the identity. The components of the isomorphism are the unitors
of the right action. -/
noncomputable def actionRightUnit (M : BimodCatB C D) : actionRight M (𝟙_ D.carrier) ≅ id M :=
  isoMk (MonoidalRightAction.actionUnitNatIso D.carrier M.carrier)
    isLeftModuleTransformation_unit

/-- The components of `actionRightTensor` are the associators of the right action. -/
@[simp]
theorem natTrans_actionRightTensor_hom_app (d d' : D.carrier) (m : M.carrier) :
    (natTrans (actionRightTensor M d d').hom).app m = (αᵣ m d d').hom :=
  NatTrans.congr_app (natTrans_homMk (F := actionRight M (d ⊗ d'))
    (G := (actionRight M d).comp (actionRight M d')) _ _) m

/-- The components of the inverse of `actionRightTensor` are the inverse associators of the right
action. -/
@[simp]
theorem natTrans_actionRightTensor_inv_app (d d' : D.carrier) (m : M.carrier) :
    (natTrans (actionRightTensor M d d').inv).app m = (αᵣ m d d').inv :=
  NatTrans.congr_app (natTrans_homMk (F := (actionRight M d).comp (actionRight M d'))
    (G := actionRight M (d ⊗ d')) _ _) m

/-- The components of `actionRightUnit` are the unitors of the right action. -/
@[simp]
theorem natTrans_actionRightUnit_hom_app (m : M.carrier) :
    (natTrans (actionRightUnit M).hom).app m = (ρᵣ m).hom :=
  NatTrans.congr_app (natTrans_homMk (F := actionRight M (𝟙_ D.carrier)) (G := id M) _ _) m

/-- The components of the inverse of `actionRightUnit` are the inverse unitors of the right
action. -/
@[simp]
theorem natTrans_actionRightUnit_inv_app (m : M.carrier) :
    (natTrans (actionRightUnit M).inv).app m = (ρᵣ m).inv :=
  NatTrans.congr_app (natTrans_homMk (F := id M) (G := actionRight M (𝟙_ D.carrier)) _ _) m

end ActionRight

/-- The left action of `D` on `Fun_C(M, N)`: first `d` acts on `M` from the right, then `F` is
applied, so that `(d ⊙ₗ F) m = F (m ⊙ᵣ d)`. The associators and the unitors are the images under `F`
of those of the right action on `M`.

See more: dsps-dualizable-tensor-categories p.50
See more: dsps-dualizable-tensor-categories p.70 -/
noncomputable instance leftAction (M : BimodCatB C D) (N : BimodCatB C E) :
    MonoidalLeftAction D.carrier (CocontinuousModuleFunctor M N) where
  actionObj d F := (actionRight M d).comp F
  actionHomLeft f F := whiskerRight (actionRightMap M f) F
  actionHomRight d _ _ η := (actionRight M d).whiskerLeft η
  actionAssocIso d d' F := whiskerRightIso (actionRightTensor M d d') F ≪≫ associator _ _ _
  actionUnitIso F := whiskerRightIso (actionRightUnit M) F ≪≫ leftUnitor F
  actionHom_def f g := rfl
  id_actionHomLeft d F := by ext; simp
  actionHomRight_id d F := by ext; simp
  actionHom_comp f₁ f₂ g₁ g₂ := by ext; simp
  actionAssocIso_hom_naturality f g h := by
    ext
    simp [tensorHom_def, ← Functor.map_comp]
  actionUnitIso_hom_naturality η := by ext; simp
  whiskerLeft_actionHomLeft d _ _ f F := by ext; simp
  associator_actionHom d₁ d₂ d₃ F := by ext; simp [← Functor.map_comp]
  leftUnitor_actionHom d F := by ext; simp
  rightUnitor_actionHom d F := by ext; simp
  whiskerRight_actionHomLeft d f F := by ext; simp

section LeftActionValues

variable (d d' : D.carrier) (F : CocontinuousModuleFunctor M N) (m : M.carrier)

/-- The module functor `d ⊙ₗ F` on objects. -/
@[simp]
theorem leftAction_obj : (d ⊙ₗ F).functor.obj m = F.functor.obj (m ⊙ᵣ d) :=
  rfl

/-- The module functor `d ⊙ₗ F` on morphisms. -/
@[simp]
theorem leftAction_map {m m' : M.carrier} (f : m ⟶ m') :
    (d ⊙ₗ F).functor.map f = F.functor.map (f ⊵ᵣ d) :=
  rfl

/-- The isomorphisms `F ((c ⊙ₗ m) ⊙ᵣ d) ≅ c ⊙ₗ F (m ⊙ᵣ d)` of the module functor `d ⊙ₗ F`. -/
@[simp]
theorem leftAction_δₗ (c : C.carrier) :
    δₗ (d ⊙ₗ F).functor c m =
      F.functor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫
        δₗ F.functor c (m ⊙ᵣ d) :=
  rfl

/-- The left action of an object on a morphism of `Fun_C(M, N)`, on components. -/
@[simp]
theorem natTrans_actionHomRight_app {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G) :
    (natTrans (d ⊴ₗ η)).app m = (natTrans η).app (m ⊙ᵣ d) :=
  natTrans_whiskerLeft_app _ _ _

variable {d d'} in
/-- The left action of a morphism on an object of `Fun_C(M, N)`, on components. -/
@[simp]
theorem natTrans_actionHomLeft_app (f : d ⟶ d') :
    (natTrans (f ⊵ₗ F)).app m = F.functor.map (m ⊴ᵣ f) :=
  (natTrans_whiskerRight_app _ _ _).trans (by simp)

/-- The components of the associators of the left action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_actionAssocIso_hom_app :
    (natTrans (αₗ d d' F).hom).app m = F.functor.map (αᵣ m d d').hom := by
  change (natTrans (whiskerRight _ _ ≫ (associator _ _ _).hom)).app m = _
  simp

/-- The components of the inverse associators of the left action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_actionAssocIso_inv_app :
    (natTrans (αₗ d d' F).inv).app m = F.functor.map (αᵣ m d d').inv := by
  change (natTrans ((associator _ _ _).inv ≫ whiskerRight _ _)).app m = _
  simp

/-- The components of the unitors of the left action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_actionUnitIso_hom_app :
    (natTrans (λₗ[D.carrier] F).hom).app m = F.functor.map (ρᵣ m).hom := by
  change (natTrans (whiskerRight _ _ ≫ (leftUnitor _).hom)).app m = _
  simp

/-- The components of the inverse unitors of the left action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_actionUnitIso_inv_app :
    (natTrans (λₗ[D.carrier] F).inv).app m = F.functor.map (ρᵣ m).inv := by
  change (natTrans ((leftUnitor _).inv ≫ whiskerRight _ _)).app m = _
  simp

end LeftActionValues

/-- The right action of `E` on `Fun_C(M, N)`: first `F` is applied, then `e` acts on `N` from the
right, so that `(F ⊙ᵣ e) m = F m ⊙ᵣ e`. The associators and the unitors are those of the right
action on `N`.

See more: dsps-dualizable-tensor-categories p.50
See more: dsps-dualizable-tensor-categories p.70 -/
noncomputable instance rightAction (M : BimodCatB C D) (N : BimodCatB C E) :
    MonoidalRightAction E.carrier (CocontinuousModuleFunctor M N) where
  actionObj F e := F.comp (actionRight N e)
  actionHomLeft η e := whiskerRight η (actionRight N e)
  actionHomRight F _ _ g := F.whiskerLeft (actionRightMap N g)
  actionAssocIso F e e' :=
    F.whiskerLeftIso (actionRightTensor N e e') ≪≫ (associator _ _ _).symm
  actionUnitIso F := F.whiskerLeftIso (actionRightUnit N) ≪≫ rightUnitor F
  actionHom_def f g := rfl
  actionHomRight_id e F := by ext; simp
  id_actionHomLeft e F := by ext; simp
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext
    simp [MonoidalRightAction.action_exchange_assoc]
  actionAssocIso_hom_naturality f g h := by
    ext
    simp [tensorHom_def]
  actionUnitIso_hom_naturality η := by ext; simp
  actionHomRight_whiskerRight f e F := by ext; simp
  whiskerRight_actionHomLeft e _ _ f F := by ext; simp
  actionHom_associator e₁ e₂ e₃ F := by ext; simp
  actionHom_leftUnitor e F := by ext; simp
  actionHom_rightUnitor e F := by ext; simp

section RightActionValues

variable (F : CocontinuousModuleFunctor M N) (e e' : E.carrier) (m : M.carrier)

/-- The module functor `F ⊙ᵣ e` on objects. -/
@[simp]
theorem rightAction_obj : (F ⊙ᵣ e).functor.obj m = F.functor.obj m ⊙ᵣ e :=
  rfl

/-- The module functor `F ⊙ᵣ e` on morphisms. -/
@[simp]
theorem rightAction_map {m m' : M.carrier} (f : m ⟶ m') :
    (F ⊙ᵣ e).functor.map f = F.functor.map f ⊵ᵣ e :=
  rfl

/-- The isomorphisms `F (c ⊙ₗ m) ⊙ᵣ e ≅ c ⊙ₗ (F m ⊙ᵣ e)` of the module functor `F ⊙ᵣ e`. -/
@[simp]
theorem rightAction_δₗ (c : C.carrier) :
    δₗ (F ⊙ᵣ e).functor c m =
      δₗ F.functor c m ⊵ᵣ e ≫
        (TensorCat.BimoduleCategory.middleAssocIso c (F.functor.obj m) e).hom :=
  rfl

/-- The right action of an object on a morphism of `Fun_C(M, N)`, on components. -/
@[simp]
theorem natTrans_rightActionHomLeft_app {F G : CocontinuousModuleFunctor M N} (η : F ⟶ G) :
    (natTrans (η ⊵ᵣ e)).app m = (natTrans η).app m ⊵ᵣ e :=
  natTrans_whiskerRight_app _ _ _

variable {e e'} in
/-- The right action of a morphism on an object of `Fun_C(M, N)`, on components. -/
@[simp]
theorem natTrans_rightActionHomRight_app (f : e ⟶ e') :
    (natTrans (F ⊴ᵣ f)).app m = F.functor.obj m ⊴ᵣ f :=
  (natTrans_whiskerLeft_app _ _ _).trans (by simp)

/-- The components of the associators of the right action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_rightActionAssocIso_hom_app :
    (natTrans (αᵣ F e e').hom).app m = (αᵣ (F.functor.obj m) e e').hom := by
  change (natTrans (whiskerLeft _ _ ≫ (associator _ _ _).inv)).app m = _
  simp

/-- The components of the inverse associators of the right action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_rightActionAssocIso_inv_app :
    (natTrans (αᵣ F e e').inv).app m = (αᵣ (F.functor.obj m) e e').inv := by
  change (natTrans ((associator _ _ _).hom ≫ whiskerLeft _ _)).app m = _
  simp

/-- The components of the unitors of the right action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_rightActionUnitIso_hom_app :
    (natTrans (ρᵣ[E.carrier] F).hom).app m = (ρᵣ (F.functor.obj m)).hom := by
  change (natTrans (whiskerLeft _ _ ≫ (rightUnitor _).hom)).app m = _
  simp

/-- The components of the inverse unitors of the right action on `Fun_C(M, N)`. -/
@[simp]
theorem natTrans_rightActionUnitIso_inv_app :
    (natTrans (ρᵣ[E.carrier] F).inv).app m = (ρᵣ (F.functor.obj m)).inv := by
  change (natTrans ((rightUnitor _).inv ≫ whiskerLeft _ _)).app m = _
  simp

end RightActionValues

/-- The category `Fun_C(M, N)` of cocontinuous `C`-module functors from a `C`–`D`-bimodule
category `M` to a `C`–`E`-bimodule category `N` is a `D`–`E`-bimodule category: `D` acts on the
left by `(d ⊙ₗ F) m = F (m ⊙ᵣ d)`, and `E` acts on the right by `(F ⊙ᵣ e) m = F m ⊙ᵣ e`. The middle
associator `(d ⊙ₗ F) ⊙ᵣ e ≅ d ⊙ₗ (F ⊙ᵣ e)` has identity components, since both sides send `m` to
`F (m ⊙ᵣ d) ⊙ᵣ e`.

See more: dsps-dualizable-tensor-categories p.50
See more: dsps-dualizable-tensor-categories p.70
See more: brochier-jordan-snyder-dualizability p.52 -/
noncomputable instance bimoduleCategory (M : BimodCatB C D) (N : BimodCatB C E) :
    TensorCat.BimoduleCategory D.carrier E.carrier (CocontinuousModuleFunctor M N) where
  middleAssocIso d F e := associator (actionRight M d) F (actionRight N e)
  middleAssocIso_hom_naturality f η g := by
    ext
    simp [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
  pentagon_left d d' F e := by ext; simp
  pentagon_right d F e e' := by ext; simp
  triangle_left F e := by ext; simp
  triangle_right d F := by ext; simp

/-- The components of the middle associators of `Fun_C(M, N)` are identities. -/
@[simp]
theorem natTrans_middleAssocIso_hom_app (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (e : E.carrier) (m : M.carrier) :
    (natTrans (TensorCat.BimoduleCategory.middleAssocIso d F e).hom).app m =
      𝟙 (F.functor.obj (m ⊙ᵣ d) ⊙ᵣ e) :=
  natTrans_associator_hom_app _ _ _ _

/-- The components of the inverse middle associators of `Fun_C(M, N)` are identities. -/
@[simp]
theorem natTrans_middleAssocIso_inv_app (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (e : E.carrier) (m : M.carrier) :
    (natTrans (TensorCat.BimoduleCategory.middleAssocIso d F e).inv).app m =
      𝟙 (F.functor.obj (m ⊙ᵣ d) ⊙ᵣ e) :=
  natTrans_associator_inv_app _ _ _ _

end CocontinuousModuleFunctor

end Published5
