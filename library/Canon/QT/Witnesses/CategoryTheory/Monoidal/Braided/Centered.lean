import Canon.CategoryTheory.Monoidal.Braided.Centered
import Canon.CategoryTheory.Monoidal.Braided.Centered.Sanity
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Ring.PUnit
import Mathlib.CategoryTheory.Presentable.StrongGenerator


noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Braided.Centered

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction
  _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.Functor.OplaxMonoidal
  _root_.CategoryTheory.Functor.LaxLeftLinear _root_.CategoryTheory.Functor.LaxRightLinear
  _root_.CategoryTheory.Pr Opposite

universe w v u u₁ v₁


section ModuleCat

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

theorem isSeparating_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsSeparating := by
  intro X Y f g hfg
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : f.hom (LinearMap.toSpanSingleton k X x 1) =
      g.hom (LinearMap.toSpanSingleton k X x 1) :=
    congrArg (fun h : ModuleCat.of k k ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)))
  rwa [LinearMap.toSpanSingleton_apply_one] at h1

theorem isStrongGenerator_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_singleton_self k, fun X Y i _ hi => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
  obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y))
  refine ⟨f.hom 1, ?_⟩
  show i.hom (f.hom 1) = y
  exact (congrArg (fun g : ModuleCat.of k k ⟶ Y => g.hom 1) hf).trans
    (LinearMap.toSpanSingleton_apply_one k Y y)

theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

instance moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩

abbrev vect : Pr.{u, u, u + 1} k := ⟨ModuleCat.{u} k⟩

instance vect_isTensorCategory : IsTensorCategory k (vect k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end ModuleCat


section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

theorem tensorμ_braiding (a b a' b' : C) :
    tensorμ a b a' b' ≫ ((β_ a a').hom ⊗ₘ (β_ b b').hom) =
      (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
  calc tensorμ a b a' b' ≫ ((β_ a a').hom ⊗ₘ (β_ b b').hom)
      = 𝟙 _ ⊗≫ a ◁ (β_ b a').hom ▷ b' ⊗≫ a ◁ a' ◁ (β_ b b').hom ⊗≫
          (β_ a a').hom ▷ b' ▷ b ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']; dsimp only [tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b a').hom ▷ b' ⊗≫ a ◁ a' ◁ (β_ b b').hom ⊗≫
          (β_ a a').hom ▷ b' ▷ b ⊗≫ (a' ◁ ((β_ a b').hom ≫ (β_ b' a).hom)) ▷ b ⊗≫ 𝟙 _ := by
        simp only [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.id_whiskerRight]
        monoidal
    _ = (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
        first
        | (rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
             BraidedCategory.braiding_tensor_right_hom]
           dsimp only [tensorμ]; monoidal)
        | (simp only [BraidedCategory.braiding_tensor_left_hom,
             BraidedCategory.braiding_tensor_right_hom, tensorμ]
           monoidal)
        | (simp only [BraidedCategory.braiding_tensor_left_hom,
             BraidedCategory.braiding_tensor_right_hom, tensorμ, Category.assoc,
             MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
             MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.comp_whiskerRight_assoc]
           monoidal)

theorem tensorμ_braiding_inv (a b a' b' : C) :
    ((β_ a a').hom ⊗ₘ (β_ b' b).inv) =
      tensorδ a b a' b' ≫ (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, ← tensorμ_braiding,
    tensorδ_tensorμ_assoc]

end Symmetric


section CenterLemmas

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

theorem center_braiding_eq (X Y : Center C) : β_ X Y = Center.braiding X Y := rfl

theorem center_braiding_hom_f (X Y : Center C) : (β_ X Y).hom.f = (X.2.β Y.1).hom := by
  rw [center_braiding_eq]
  first
  | exact Center.braiding_hom_f X Y
  | simp only [Center.braiding, Center.isoMk]
  | rfl

end CenterLemmas


section Central

variable (k : Type u) [CommRing k]

abbrev centralFunctor : ModuleCat.{u} k × ModuleCat.{u} k ⥤ Center (ModuleCat.{u} k) :=
  tensor (ModuleCat.{u} k) ⋙ Center.ofBraided (ModuleCat.{u} k)

def curryCentralIsoLeft (a : ModuleCat.{u} k) :
    (Functor.curryObj (centralFunctor k ⋙ Center.forget _)).obj a ≅ tensorLeft a :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} g => by
    first
    | (change (𝟙 a ⊗ₘ g) ≫ 𝟙 _ = 𝟙 _ ≫ a ◁ g; simp)
    | simp [Functor.curryObj, Center.forget])

def curryCentralIsoRight (b : ModuleCat.{u} k) :
    (Functor.curryObj (centralFunctor k ⋙ Center.forget _)).flip.obj b ≅ tensorRight b :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} f => by
    first
    | (change (f ⊗ₘ 𝟙 b) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ b; simp)
    | simp [Functor.curryObj, Center.forget])

def tensorCentral : CentralStructure (vect k) (vect k) (vect k) where
  functor := centralFunctor k
  monoidal := inferInstance
  map_braiding x y := by
    ext
    first
    | simp only [Functor.comp_map, Center.comp_f, Functor.OplaxMonoidal.comp_δ,
        Functor.LaxMonoidal.comp_μ, Center.ofBraided_map_f, Center.ofBraided_δ_f,
        Center.ofBraided_μ_f, tensor_map, tensor_δ, tensor_μ, center_braiding_hom_f]
    | simp only [Functor.comp_map, Center.comp_f, Functor.OplaxMonoidal.comp_δ,
        Functor.LaxMonoidal.comp_μ, Center.ofBraided_δ_f, Center.ofBraided_μ_f, tensor_δ,
        tensor_μ, Category.comp_id, Category.id_comp, center_braiding_hom_f]
    first
    | exact tensorμ_braiding_inv x.1 x.2 y.1 y.2
    | (rw [tensorμ_braiding_inv x.1 x.2 y.1 y.2]; rfl)
    | (simp only [Functor.comp_obj, Center.ofBraided_obj, Center.ofBraidedObj_fst,
         Center.ofBraidedObj_snd_β, tensor_obj]
       exact tensorμ_braiding_inv x.1 x.2 y.1 y.2)
  isBilinearCocontinuous :=
    ⟨fun a => ⟨Functor.additive_of_iso (curryCentralIsoLeft k a).symm,
        Functor.linear_of_iso (R := k) (curryCentralIsoLeft k a).symm,
        preservesColimits_of_natIso (curryCentralIsoLeft k a).symm⟩,
      fun b => ⟨Functor.additive_of_iso (curryCentralIsoRight k b).symm,
        Functor.linear_of_iso (R := k) (curryCentralIsoRight k b).symm,
        preservesColimits_of_natIso ((BraidedCategory.tensorLeftIsoTensorRight b).trans
          (curryCentralIsoRight k b).symm)⟩⟩

instance tensorCentral_functor_monoidal : (tensorCentral k).functor.Monoidal :=
  (tensorCentral k).monoidal

theorem tensorCentral_functor_obj_fst (x y : ModuleCat.{u} k) :
    ((tensorCentral k).functor.obj (x, y)).1 = x ⊗ y :=
  rfl

end Central


section Regular

variable {k : Type w} [CommRing k] {A B C : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory B] [BraidedCategory B]
  [IsTensorCategory k B] [MonoidalCategory C] [IsTensorCategory k C]

abbrev regularBimodule : BimoduleCategory C C C where
  isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
  isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor
  middleAssoc := fun a m b => α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

attribute [local instance] regularBimodule

def regularCentered (σ : CentralStructure A B C) : CenteredStructure σ.functor σ.functor C where
  η x c := (σ.functor.obj x).2.β c
  naturality_left f m := (σ.functor.map f).comm m
  naturality_right x _ _ g := (σ.functor.obj x).2.naturality g
  action_left x c m := (σ.functor.obj x).2.monoidal c m
  action_right x m d := (σ.functor.obj x).2.monoidal m d
  tensor x y c := by
    change ((σ.functor.obj (x ⊗ y)).2.β c).hom = (δ σ.functor x y).f ▷ c ≫
      (α_ (σ.functor.obj x).1 (σ.functor.obj y).1 c).hom ≫
      (σ.functor.obj x).1 ◁ ((σ.functor.obj y).2.β c).hom ≫
      (α_ (σ.functor.obj x).1 c (σ.functor.obj y).1).inv ≫
      ((σ.functor.obj x).2.β c).hom ▷ (σ.functor.obj y).1 ≫
      (α_ c (σ.functor.obj x).1 (σ.functor.obj y).1).hom ≫ c ◁ (μ σ.functor x y).f
    have h1 := (δ σ.functor x y).comm c
    have h2 : (δ σ.functor x y).f ≫ (μ σ.functor x y).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
    calc ((σ.functor.obj (x ⊗ y)).2.β c).hom
        = ((σ.functor.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ σ.functor x y).f ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
      _ = (δ σ.functor x y).f ▷ c ≫ ((σ.functor.obj x ⊗ σ.functor.obj y).2.β c).hom ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← reassoc_of% h1]
      _ = _ := by simp [Center.tensor_β]

end Regular


section CentralAlgebra

variable {k : Type w} [CommRing k] {A : Pr.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [IsTensorCategory k A]

def regularCentralAlgebra : CentralAlgebraStructure A A where
  functor := Center.ofBraided A
  map_braiding a b := by
    ext
    change (β_ a b).hom = 𝟙 _ ≫ (β_ a b).hom ≫ 𝟙 _
    simp
  additive := inferInstanceAs (𝟭 A).Additive
  linear := inferInstanceAs ((𝟭 A).Linear k)
  preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 A))

end CentralAlgebra


section Rat

attribute [local instance] regularBimodule

abbrev vectRat : Pr.{0, 0, 1} ℚ := vect ℚ

abbrev plane : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

def vectCentralAlgebra : CentralAlgebraStructure vectRat vectRat :=
  regularCentralAlgebra

instance vectCentralAlgebra_functor_monoidal : vectCentralAlgebra.functor.Monoidal :=
  vectCentralAlgebra.monoidal

theorem vectCentralAlgebra_functor_obj_fst (x : ModuleCat.{0} ℚ) :
    (vectCentralAlgebra.functor.obj x).1 = x :=
  rfl

theorem vectCentralAlgebra_halfBraiding (x y : ModuleCat.{0} ℚ) :
    ((vectCentralAlgebra.functor.obj x).2.β y).hom = (β_ x y).hom :=
  rfl

theorem plane_braiding_apply (x y : Fin 2 → ℚ) :
    (β_ plane plane).hom.hom (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] x := by
  first
  | rfl
  | exact ModuleCat.MonoidalCategory.braiding_hom_apply x y
  | simp

def planePairing : TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    ((LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight (LinearMap.proj (0 : Fin 2)))

theorem plane_halfBraiding_ne_id :
    ((vectCentralAlgebra.functor.obj plane).2.β plane).hom ≠ 𝟙 (plane ⊗ plane) := by
  intro h
  have h1 : planePairing ((β_ plane plane).hom.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1)) =
      planePairing ((𝟙 (plane ⊗ plane) : plane ⊗ plane ⟶ plane ⊗ plane).hom
        (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1)) :=
    congrArg (fun f : plane ⊗ plane ⟶ plane ⊗ plane =>
      planePairing (f.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1))) h
  rw [plane_braiding_apply] at h1
  first
  | (simp [planePairing, ModuleCat.hom_id] at h1)
  | (norm_num [planePairing, Pi.single_apply, ModuleCat.hom_id] at h1)
  | (simp only [planePairing, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
       LinearMap.proj_apply, Pi.single_eq_same, ModuleCat.hom_id, LinearMap.id_apply,
       smul_eq_mul, mul_one, one_mul] at h1
     rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)] at h1
     norm_num at h1)

def vectCentral : CentralStructure vectRat vectRat vectRat :=
  tensorCentral ℚ

instance vectCentral_functor_monoidal : vectCentral.functor.Monoidal :=
  vectCentral.monoidal

end Rat


section Zero

abbrev vectZero : Pr.{0, 0, 1} PUnit := vect PUnit

theorem isZero_vectZero (X : ModuleCat.{0} PUnit) : IsZero X := by
  have : Subsingleton X := Module.subsingleton PUnit X
  exact ModuleCat.isZero_of_subsingleton X

abbrev zeroF : vectZero ⥤ Center vectZero := Center.ofBraided vectZero

section CentralModuleActions

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]

abbrev rightActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalRightAction A (centralModule C F) :=
  inferInstance

abbrev leftActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalLeftAction A (centralModule C F) :=
  inferInstance

end CentralModuleActions

instance zeroCentralModule_rightAction :
    MonoidalRightAction vectZero (centralModule vectZero zeroF) :=
  rightActionOfCentral zeroF

instance zeroCentralModule_leftAction :
    MonoidalLeftAction vectZero (centralModule vectZero zeroF) :=
  leftActionOfCentral zeroF

theorem isZero_centralModule (X : centralModule vectZero zeroF) : IsZero X := by
  first
  | exact isZero_vectZero X
  | exact isZero_vectZero (X : ModuleCat.{0} PUnit)

def isColimitOfIsZero {J : Type u₁} [Category.{v₁} J] {B : Type u} [Category.{v} B] {K : J ⥤ B}
    (c : Cocone K) (hK : ∀ j, IsZero (K.obj j)) (hc : IsZero c.pt) : IsColimit c where
  desc s := hc.to_ s.pt
  fac _ j := (hK j).eq_of_src _ _
  uniq _ _ _ := hc.eq_of_src _ _

section IntoZero

variable {E : Pr.{0, 0, 1} PUnit}

theorem additive_of_isZero (hE : ∀ e : E, IsZero e) {X : Type u₁} [Category.{v₁} X]
    [Preadditive X] (Φ : X ⥤ E) : Φ.Additive :=
  ⟨fun {x _ _ _} => (hE (Φ.obj x)).eq_of_src _ _⟩

theorem linear_of_isZero (hE : ∀ e : E, IsZero e) {X : Type u₁} [Category.{v₁} X]
    [Preadditive X] [Linear PUnit X] (Φ : X ⥤ E) : Φ.Linear PUnit :=
  ⟨fun {x _} _ _ => (hE (Φ.obj x)).eq_of_src _ _⟩

theorem preservesColimits_of_isZero (hE : ∀ e : E, IsZero e) {X : Type u₁} [Category.{v₁} X]
    (Φ : X ⥤ E) : PreservesColimitsOfSize.{0, 0} Φ :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun {c} _ =>
    ⟨isColimitOfIsZero _ (fun _ => hE _) (hE (Φ.obj c.pt))⟩⟩⟩⟩

theorem isBilinearCocontinuous_of_isZero (hE : ∀ e : E, IsZero e) {M N : Pr.{0, 0, 1} PUnit}
    (Φ : M ⥤ N ⥤ E) : IsBilinearCocontinuous PUnit Φ :=
  ⟨fun _ => ⟨additive_of_isZero hE _, linear_of_isZero hE _, preservesColimits_of_isZero hE _⟩,
    fun _ => ⟨additive_of_isZero hE _, linear_of_isZero hE _, preservesColimits_of_isZero hE _⟩⟩

def homOfIsZero (Φ : vectZero ⥤ E) (hΦ : ∀ X, IsZero (Φ.obj X)) : vectZero ⟶ E where
  functor := Φ
  additive := ⟨fun {X _ _ _} => (hΦ X).eq_of_src _ _⟩
  linear := ⟨fun {X _} _ _ => (hΦ X).eq_of_src _ _⟩
  preservesColimits :=
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {c} _ =>
      ⟨isColimitOfIsZero _ (fun _ => hΦ _) (hΦ c.pt)⟩⟩⟩⟩

end IntoZero

instance : IsRightModuleCategory PUnit vectZero (centralModule vectZero zeroF) :=
  ⟨isBilinearCocontinuous_of_isZero isZero_centralModule _⟩

instance : IsLeftModuleCategory PUnit vectZero (centralModule vectZero zeroF) :=
  ⟨isBilinearCocontinuous_of_isZero isZero_centralModule _⟩

theorem isZero_hom_obj {E : Pr.{0, 0, 1} PUnit} (F : vectZero ⟶ E) (X : ModuleCat.{0} PUnit) :
    IsZero (F.functor.obj X) := by
  have := F.additive
  first
  | exact F.functor.map_isZero (isZero_vectZero X)
  | exact @Functor.map_isZero _ _ _ _ _ _ F.functor
      (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ F.functor inferInstance) _
      (isZero_vectZero X)

theorem isZero_balanced_obj {E : Pr.{0, 0, 1} PUnit}
    (G : BalancedFunctor vectZero (centralModule vectZero zeroF) (centralModule vectZero zeroF) E)
    (m n : centralModule vectZero zeroF) : IsZero ((G.functor.obj m).obj n) := by
  obtain ⟨_, _, _⟩ := G.isBilinearCocontinuous.1 m
  exact (G.functor.obj m).map_isZero (isZero_centralModule n)

def zeroBalanced :
    BalancedFunctor vectZero (centralModule vectZero zeroF) (centralModule vectZero zeroF)
      vectZero where
  functor := curriedTensor (ModuleCat.{0} PUnit)
  isBilinearCocontinuous := isBilinearCocontinuous_of_isZero isZero_vectZero _
  balancing _ _ _ := (isZero_vectZero _).iso (isZero_vectZero _)
  naturality_left := by intros; exact (isZero_vectZero _).eq_of_src _ _
  naturality_mid := by intros; exact (isZero_vectZero _).eq_of_src _ _
  naturality_right := by intros; exact (isZero_vectZero _).eq_of_src _ _
  balancing_assoc := by intros; exact (isZero_vectZero _).eq_of_src _ _
  balancing_unit := by intros; exact (isZero_vectZero _).eq_of_src _ _

abbrev zeroRelTensor :
    RelativeDeligneKellyTensor vectZero (centralModule vectZero zeroF)
      (centralModule vectZero zeroF) where
  pt := vectZero
  ι := zeroBalanced
  existsUnique_hom _ F F' _ _ :=
    ⟨{ app := fun m => ((isZero_hom_obj F m).iso (isZero_hom_obj F' m)).hom
       naturality := fun _ _ _ => (isZero_hom_obj F _).eq_of_src _ _ },
      NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
        (isZero_hom_obj F _).eq_of_src _ _)),
      fun _ _ => NatTrans.ext (funext fun _ => (isZero_hom_obj F _).eq_of_src _ _)⟩
  exists_iso _ G :=
    ⟨homOfIsZero (G.functor.obj (ModuleCat.of PUnit PUnit))
        (fun n => isZero_balanced_obj G (ModuleCat.of PUnit PUnit) n),
      NatIso.ofComponents (fun m => NatIso.ofComponents
        (fun n => (isZero_balanced_obj G _ _).iso (isZero_balanced_obj G m n))
        (fun _ => (isZero_balanced_obj G _ _).eq_of_src _ _))
        (fun _ => NatTrans.ext (funext fun _ => (isZero_balanced_obj G _ _).eq_of_src _ _)),
      fun _ _ _ => (isZero_balanced_obj G _ _).eq_of_src _ _⟩

def coreMonoidalIntoZero {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    (Φ : X ⥤ vectZero) : Φ.CoreMonoidal where
  εIso := (isZero_vectZero _).iso (isZero_vectZero _)
  μIso _ _ := (isZero_vectZero _).iso (isZero_vectZero _)
  μIso_hom_natural_left := by intros; exact (isZero_vectZero _).eq_of_src _ _
  μIso_hom_natural_right := by intros; exact (isZero_vectZero _).eq_of_src _ _
  associativity := by intros; exact (isZero_vectZero _).eq_of_src _ _
  left_unitality := by intros; exact (isZero_vectZero _).eq_of_src _ _
  right_unitality := by intros; exact (isZero_vectZero _).eq_of_src _ _

def zeroBalancedTensorStructure : BalancedTensorStructure zeroF zeroF where
  tensor := zeroRelTensor
  monoidal := inferInstanceAs (MonoidalCategory (ModuleCat.{0} PUnit))
  isTensorCategory := inferInstanceAs (IsTensorCategory PUnit (vect PUnit))
  ιMonoidal := (coreMonoidalIntoZero _).toMonoidal
  μ_balancing_left := by intros; exact (isZero_vectZero _).eq_of_src _ _
  μ_balancing_right := by intros; exact (isZero_vectZero _).eq_of_src _ _

end Zero



section SymmetricCoherence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

theorem tensorμ_balancing_left (c₁ a d₁ c₂ d₂ : C) :
    (α_ c₁ a d₁).hom ▷ (c₂ ⊗ d₂) ≫ tensorμ c₁ (a ⊗ d₁) c₂ d₂ =
      tensorμ (c₁ ⊗ a) d₁ c₂ d₂ ≫
        ((α_ c₁ a c₂).hom ≫ c₁ ◁ (β_ a c₂).hom ≫ (α_ c₁ c₂ a).inv) ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (c₁ ⊗ c₂) ◁ (α_ a d₁ d₂).inv := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]
  monoidal

theorem tensorμ_balancing_right (c₁ d₁ c₂ a d₂ : C) :
    (c₁ ⊗ d₁) ◁ (α_ c₂ a d₂).hom ≫ tensorμ c₁ d₁ c₂ (a ⊗ d₂) =
      tensorμ c₁ d₁ (c₂ ⊗ a) d₂ ≫ (α_ c₁ c₂ a).inv ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (c₁ ⊗ c₂) ◁ ((α_ a d₁ d₂).inv ≫ (β_ a d₁).hom ▷ d₂ ≫ (α_ d₁ a d₂).hom) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ c₁ ◁ (β_ d₁ c₂).hom ▷ a ▷ d₂ ⊗≫
        c₁ ◁ c₂ ◁ ((β_ d₁ a).hom ≫ (β_ a d₁).hom) ▷ d₂ ⊗≫ 𝟙 _ := by
          simp only [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
            MonoidalCategory.id_whiskerRight]
          monoidal
    _ = _ := by monoidal

end SymmetricCoherence

section RatModel

attribute [local instance] endofunctorMonoidalCategory

abbrev ratF : vectRat ⥤ Center vectRat := Center.ofBraided vectRat

abbrev ratModule : Pr.{0, 0, 1} ℚ := centralModule vectRat ratF

instance ratModule_rightAction : MonoidalRightAction vectRat ratModule :=
  rightActionOfCentral ratF

instance ratModule_leftAction : MonoidalLeftAction vectRat ratModule :=
  leftActionOfCentral ratF

theorem ratModule_actionObj_right (m a : ratModule) :
    m ⊙ᵣ a = (m ⊗ a : ModuleCat.{0} ℚ) := rfl

theorem ratModule_actionObj_left (a m : ratModule) :
    a ⊙ₗ m = (a ⊗ m : ModuleCat.{0} ℚ) := rfl

theorem ratModule_rightUnitor (m : ratModule) :
    (MonoidalRightAction.actionUnitIso (C := vectRat) m).hom = (ρ_ (m : ModuleCat.{0} ℚ)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl)

theorem ratModule_leftUnitor (m : ratModule) :
    (MonoidalLeftAction.actionUnitIso (C := vectRat) m).hom = (λ_ (m : ModuleCat.{0} ℚ)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl)

theorem ratModule_rightAssoc (m a a' : ratModule) :
    (MonoidalRightAction.actionAssocIso (C := vectRat) m a a').hom =
      (α_ (m : ModuleCat.{0} ℚ) a a').inv :=
  ModuleCat.MonoidalCategory.tensor_ext₃ (fun _ _ _ => rfl)

theorem ratModule_leftAssoc (a a' m : ratModule) :
    (MonoidalLeftAction.actionAssocIso (C := vectRat) a a' m).hom =
      (α_ (a : ModuleCat.{0} ℚ) a' m).hom :=
  ModuleCat.MonoidalCategory.tensor_ext₃' (fun _ _ _ => rfl)

theorem ratModule_actionHomLeft_right {m m' : ratModule} (f : m ⟶ m') (a : ratModule) :
    MonoidalRightAction.actionHomLeft (C := vectRat) f a =
      (f ▷ a : (m : ModuleCat.{0} ℚ) ⊗ a ⟶ m' ⊗ a) :=
  rfl

theorem ratModule_actionHomRight_right (m : ratModule) {a a' : ratModule} (g : a ⟶ a') :
    MonoidalRightAction.actionHomRight (C := vectRat) m g =
      ((m : ModuleCat.{0} ℚ) ◁ g : (m : ModuleCat.{0} ℚ) ⊗ a ⟶ m ⊗ a') :=
  rfl

theorem ratModule_actionHomLeft_left {a a' : ratModule} (g : a ⟶ a') (n : ratModule) :
    MonoidalLeftAction.actionHomLeft (C := vectRat) g n =
      (g ▷ n : (a : ModuleCat.{0} ℚ) ⊗ n ⟶ a' ⊗ n) :=
  rfl

theorem ratModule_actionHomRight_left (a : ratModule) {n n' : ratModule} (h : n ⟶ n') :
    MonoidalLeftAction.actionHomRight (C := vectRat) a h =
      ((a : ModuleCat.{0} ℚ) ◁ h : (a : ModuleCat.{0} ℚ) ⊗ n ⟶ a ⊗ n') :=
  rfl

instance ratModule_isRightModuleCategory : IsRightModuleCategory ℚ vectRat ratModule :=
  ⟨(vect_isTensorCategory ℚ).isBilinearCocontinuous_tensor⟩

instance ratModule_isLeftModuleCategory : IsLeftModuleCategory ℚ vectRat ratModule :=
  ⟨(vect_isTensorCategory ℚ).isBilinearCocontinuous_tensor⟩

theorem ratBalancing_assoc (m a a' n : ModuleCat.{0} ℚ) (x : m ⊗ (a ⊗ a') ⟶ (m ⊗ a) ⊗ a')
    (y : (a ⊗ a') ⊗ n ⟶ a ⊗ (a' ⊗ n)) (hx : x = (α_ m a a').inv) (hy : y = (α_ a a' n).hom) :
    (α_ m (a ⊗ a') n).hom ≫ m ◁ y = x ▷ n ≫ (α_ (m ⊗ a) a' n).hom ≫ (α_ m a (a' ⊗ n)).hom := by
  subst hx hy
  monoidal

theorem ratBalancing_unit (m n : ModuleCat.{0} ℚ) (x : m ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ m)
    (y : 𝟙_ (ModuleCat.{0} ℚ) ⊗ n ⟶ n) (hx : x = (ρ_ m).hom) (hy : y = (λ_ n).hom) :
    (α_ m (𝟙_ _) n).hom ≫ m ◁ y = x ▷ n := by
  subst hx hy
  monoidal

def ratBalanced : BalancedFunctor vectRat ratModule ratModule vectRat where
  functor := curriedTensor (ModuleCat.{0} ℚ)
  isBilinearCocontinuous := (vect_isTensorCategory ℚ).isBilinearCocontinuous_tensor
  balancing m a n :=
    α_ (show ModuleCat.{0} ℚ from m) (show ModuleCat.{0} ℚ from a) (show ModuleCat.{0} ℚ from n)
  naturality_left f a n := associator_naturality_left (C := ModuleCat.{0} ℚ) f a n
  naturality_mid m _ _ g n := associator_naturality_middle (C := ModuleCat.{0} ℚ) m g n
  naturality_right m a _ _ h := associator_naturality_right (C := ModuleCat.{0} ℚ) m a h
  balancing_assoc m a a' n :=
    ratBalancing_assoc m a a' n _ _ (ratModule_rightAssoc m a a') (ratModule_leftAssoc a a' n)
  balancing_unit m n :=
    ratBalancing_unit m n _ _ (ratModule_rightUnitor m) (ratModule_leftUnitor n)

section Ladders

variable {E : Type u₁} [Category.{v₁} E]

theorem ladder3 {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : E} {x : A₀ ⟶ B₀} {y₁ : B₀ ⟶ B₁} {y₂ : B₁ ⟶ B₂}
    {y₃ : B₂ ⟶ B₃} {z₁ : A₀ ⟶ A₁} {z₂ : A₁ ⟶ A₂} {z₃ : A₂ ⟶ A₃} {w : A₃ ⟶ B₃} {u : A₁ ⟶ B₁}
    {v : A₂ ⟶ B₂} (h₁ : x ≫ y₁ = z₁ ≫ u) (h₂ : u ≫ y₂ = z₂ ≫ v) (h₃ : v ≫ y₃ = z₃ ≫ w) :
    x ≫ y₁ ≫ y₂ ≫ y₃ = (z₁ ≫ z₂ ≫ z₃) ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

theorem descent_fac {P Q R S T U : E} {p : P ⟶ Q} {q : Q ⟶ R} {r : R ⟶ S} {t : P ⟶ S}
    {a : R ⟶ T} {b : T ⟶ S} {c : Q ⟶ U} {d : U ⟶ T} {e : U ⟶ P}
    (hr : r = a ≫ b) (hq : q ≫ a = c ≫ d) (ht : e ≫ t = d ≫ b) (hp : p ≫ c ≫ e = 𝟙 P) :
    p ≫ q ≫ r = t := by
  rw [hr, reassoc_of% hq, ← ht, reassoc_of% hp]

theorem descent_unique {P Q R S : E} {t : P ⟶ S} {p : P ⟶ Q} {q : Q ⟶ R} {r : R ⟶ S}
    {a : Q ⟶ P} (h : a ≫ t = q ≫ r) (hp : p ≫ a = 𝟙 P) : t = p ≫ q ≫ r := by
  rw [← h, reassoc_of% hp]

theorem map_square {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X Y Z : D} {f : W ⟶ X}
    {g : X ⟶ Z} {h : W ⟶ Y} {k : Y ⟶ Z} (w : f ≫ g = h ≫ k) :
    G.map f ≫ G.map g = G.map h ≫ G.map k := by
  rw [← G.map_comp, w, G.map_comp]

theorem map_factor {D : Type u} [Category.{v} D] (G : D ⥤ E) {X Y Z : D} {f : X ⟶ Z}
    {g : X ⟶ Y} {h : Y ⟶ Z} (w : f = g ≫ h) : G.map f = G.map g ≫ G.map h := by
  rw [w, G.map_comp]

theorem map_comp₃_eq_id {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X Y : D} {f : W ⟶ X}
    {g : X ⟶ Y} {h : Y ⟶ W} (w : f ≫ g ≫ h = 𝟙 W) :
    G.map f ≫ G.map g ≫ G.map h = 𝟙 (G.obj W) := by
  rw [← G.map_comp, ← G.map_comp, w, G.map_id]

theorem map_comp₂_eq_id {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X : D} {f : W ⟶ X}
    {g : X ⟶ W} (w : f ≫ g = 𝟙 W) : G.map f ≫ G.map g = 𝟙 (G.obj W) := by
  rw [← G.map_comp, w, G.map_id]

theorem balancing_ladder {X₀ X₁ Y Y' Z W V : E} {A₁ : X₀ ⟶ X₁} {A₁' : X₁ ⟶ X₀} {B : X₁ ⟶ Y}
    {L : Y ⟶ Y'} {R : Y' ⟶ Z} {M : Y ⟶ Z} {C₁ : X₀ ⟶ W} {D : W ⟶ Y'} {K : W ⟶ V} {Bm : V ⟶ Z}
    (hM : M = L ≫ R) (hA : A₁ ≫ A₁' = 𝟙 X₀) (hassoc : B ≫ L = A₁' ≫ C₁ ≫ D)
    (hright : K ≫ Bm = D ≫ R) : A₁ ≫ B ≫ M = (C₁ ≫ K) ≫ Bm := by
  rw [hM, reassoc_of% hassoc, reassoc_of% hA, Category.assoc, hright]

theorem ladder2 {A₀ A₁ A₂ B₀ B₁ B₂ : E} {x : A₀ ⟶ B₀} {y₁ : B₀ ⟶ B₁} {y₂ : B₁ ⟶ B₂}
    {z₁ : A₀ ⟶ A₁} {z₂ : A₁ ⟶ A₂} {w : A₂ ⟶ B₂} {u : A₁ ⟶ B₁}
    (h₁ : x ≫ y₁ = z₁ ≫ u) (h₂ : u ≫ y₂ = z₂ ≫ w) : x ≫ y₁ ≫ y₂ = (z₁ ≫ z₂) ≫ w := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

theorem app_map_inv_cancel {D D' : Type u} [Category.{v} D] [Category.{v} D'] (G : D ⥤ D' ⥤ E)
    {X Y : D} (i : X ≅ Y) (g : Y ⟶ X) (hg : g = i.inv) (u : D') :
    (G.map i.hom).app u ≫ (G.map g).app u = 𝟙 _ := by
  rw [hg, ← NatTrans.comp_app, ← G.map_comp, Iso.hom_inv_id, G.map_id, NatTrans.id_app]

end Ladders

section Universal

variable {E : Pr.{0, 0, 1} ℚ} (F F' : vectRat ⟶ E)

abbrev ratPrecomp (E : Pr.{0, 0, 1} ℚ) : (vectRat ⟶ E) ⥤ (vectRat ⥤ vectRat ⥤ E) :=
  precomp (C := vectRat) (D := vectRat) (T := vectRat) (curriedTensor (ModuleCat.{0} ℚ)) E

variable {F F'}

def ratDesc (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F') : F ⟶ F' where
  app X := F.functor.map (ρ_ (X : ModuleCat.{0} ℚ)).inv ≫ (η.app X).app (𝟙_ (ModuleCat.{0} ℚ)) ≫
    F'.functor.map (ρ_ X).hom
  naturality X Y f := by
    refine ladder3 (u := F.functor.map (f ▷ 𝟙_ (ModuleCat.{0} ℚ)))
      (v := F'.functor.map (f ▷ 𝟙_ (ModuleCat.{0} ℚ))) ?_
      (congr_app (η.naturality f) (𝟙_ (ModuleCat.{0} ℚ))) ?_
    · exact map_square F.functor (rightUnitor_inv_naturality (C := ModuleCat.{0} ℚ) f)
    · exact map_square F'.functor (rightUnitor_naturality (C := ModuleCat.{0} ℚ) f)

theorem ratDesc_fac (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F')
    (hη : ∀ m a n : ModuleCat.{0} ℚ, F.functor.map (α_ m a n).hom ≫ (η.app m).app (a ⊗ n) =
      (η.app (m ⊗ a)).app n ≫ F'.functor.map (α_ m a n).hom)
    (m n : ModuleCat.{0} ℚ) : (ratDesc η).app (m ⊗ n) = (η.app m).app n := by
  refine descent_fac (a := F'.functor.map (α_ m n (𝟙_ _)).hom)
    (b := F'.functor.map (m ◁ (ρ_ n).hom)) (c := F.functor.map (α_ m n (𝟙_ _)).hom)
    (d := (η.app m).app (n ⊗ 𝟙_ _)) (e := F.functor.map (m ◁ (ρ_ n).hom)) ?_
    (hη m n (𝟙_ _)).symm ((η.app m).naturality (ρ_ n).hom) ?_
  · exact map_factor F'.functor (rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) m n)
  · refine map_comp₃_eq_id F.functor ?_
    rw [← rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) m n]
    exact Iso.inv_hom_id _

theorem ratDesc_unique (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F') (θ : F ⟶ F')
    (hθ : (ratPrecomp E).map θ = η) : θ = ratDesc η := by
  subst hθ
  refine NatTrans.ext (funext fun X => ?_)
  refine descent_unique (a := F.functor.map (ρ_ (X : ModuleCat.{0} ℚ)).hom)
    (θ.naturality (ρ_ (X : ModuleCat.{0} ℚ)).hom) ?_
  exact map_comp₂_eq_id F.functor (Iso.inv_hom_id _)

end Universal

section Exists

variable {E : Pr.{0, 0, 1} ℚ} (G : BalancedFunctor vectRat ratModule ratModule E)

abbrev ratUnit : ratModule := 𝟙_ (ModuleCat.{0} ℚ)

def ratRho (n : ModuleCat.{0} ℚ) : n ⊗ 𝟙_ (ModuleCat.{0} ℚ) ≅ n := ρ_ n

def ratAlpha (m a n : ModuleCat.{0} ℚ) : (m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n) := α_ m a n

def ratLift : vectRat ⟶ E :=
  @Hom.mk _ _ vectRat E (G.functor.flip.obj ratUnit) (G.isBilinearCocontinuous.2 ratUnit).fst
    (G.isBilinearCocontinuous.2 ratUnit).snd.1 (G.isBilinearCocontinuous.2 ratUnit).snd.2

def ratLiftIso : (precomp ratBalanced.functor E).obj (ratLift G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => G.balancing m n ratUnit ≪≫
        (G.functor.obj m).mapIso (ratRho n))
      (fun h => ladder2 (G.naturality_mid m h ratUnit)
        (map_square (G.functor.obj m) (rightUnitor_naturality (C := ModuleCat.{0} ℚ) h))))
    (fun f => NatTrans.ext (funext fun n => ladder2 (G.naturality_left f n ratUnit)
      ((G.functor.map f).naturality (ratRho n).hom).symm))

theorem ratLiftIso_balanced :
    IsBalancedNatTrans vectRat (ratLiftIso G).hom
      (fun m a n => (ratLift G).functor.mapIso (ratBalanced.balancing m a n)) G.balancing :=
  fun m a n => balancing_ladder
    (map_factor (G.functor.obj m)
      ((rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) a n).trans
        (eq_whisker (ratModule_leftAssoc a n ratUnit).symm _)))
    (app_map_inv_cancel G.functor (ratAlpha m a n) _ (ratModule_rightAssoc m a n) ratUnit)
    (G.balancing_assoc m a n ratUnit)
    (G.naturality_right m a (ratRho n).hom)

end Exists

def ratRelTensor : RelativeDeligneKellyTensor vectRat ratModule ratModule where
  pt := vectRat
  ι := ratBalanced
  existsUnique_hom _ _ _ η hη :=
    ⟨ratDesc η, NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
        ratDesc_fac η (fun m a n => hη m a n) m n)),
      fun θ hθ => ratDesc_unique η θ hθ⟩
  exists_iso _ G := ⟨ratLift G, ratLiftIso G, ratLiftIso_balanced G⟩

def ratUncurryIso :
    tensor (ModuleCat.{0} ℚ) ≅ Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    simp [tensorHom_def])

instance ratUncurryMonoidal : (Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ))).Monoidal :=
  Functor.Monoidal.transport ratUncurryIso

theorem ratUncurry_μ (X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    μ (Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ))) X Y = tensorμ X.1 X.2 Y.1 Y.2 := by
  change (ratUncurryIso.inv.app X ⊗ₘ ratUncurryIso.inv.app Y) ≫ μ (tensor _) X Y ≫
    ratUncurryIso.hom.app (X ⊗ Y) = _
  simp [ratUncurryIso]

theorem ratμ_balancing_left (c₁ a d₁ c₂ d₂ : ModuleCat.{0} ℚ) (x y : _)
    (hx : x = tensorμ c₁ (a ⊗ d₁) c₂ d₂) (hy : y = tensorμ (c₁ ⊗ a) d₁ c₂ d₂) :
    (α_ c₁ a d₁).hom ▷ (c₂ ⊗ d₂) ≫ x =
      y ≫ ((α_ c₁ a c₂).hom ≫ c₁ ◁ (β_ a c₂).hom ≫ (α_ c₁ c₂ a).inv) ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (c₁ ⊗ c₂) ◁ (α_ a d₁ d₂).inv := by
  subst hx hy
  exact tensorμ_balancing_left c₁ a d₁ c₂ d₂

theorem ratμ_balancing_right (c₁ d₁ c₂ a d₂ : ModuleCat.{0} ℚ) (x y : _)
    (hx : x = tensorμ c₁ d₁ c₂ (a ⊗ d₂)) (hy : y = tensorμ c₁ d₁ (c₂ ⊗ a) d₂) :
    (c₁ ⊗ d₁) ◁ (α_ c₂ a d₂).hom ≫ x =
      y ≫ (α_ c₁ c₂ a).inv ▷ (d₁ ⊗ d₂) ≫ (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (c₁ ⊗ c₂) ◁ ((α_ a d₁ d₂).inv ≫ (β_ a d₁).hom ▷ d₂ ≫ (α_ d₁ a d₂).hom) := by
  subst hx hy
  exact tensorμ_balancing_right c₁ d₁ c₂ a d₂

def ratBalancedTensorStructure : BalancedTensorStructure ratF ratF where
  tensor := ratRelTensor
  monoidal := inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))
  isTensorCategory := vect_isTensorCategory ℚ
  ιMonoidal := ratUncurryMonoidal
  μ_balancing_left c₁ a d₁ c₂ d₂ :=
    ratμ_balancing_left c₁ a d₁ c₂ d₂ _ _ (ratUncurry_μ _ _) (ratUncurry_μ _ _)
  μ_balancing_right c₁ d₁ c₂ a d₂ :=
    ratμ_balancing_right c₁ d₁ c₂ a d₂ _ _ (ratUncurry_μ _ _) (ratUncurry_μ _ _)

theorem ratBalancedTensorStructure_pt : ratBalancedTensorStructure.tensor.pt = vectRat :=
  rfl

theorem ratBalancedTensorStructure_ι_plane :
    (ratBalancedTensorStructure.tensor.ι.functor.obj plane).obj plane = (plane ⊗ plane) :=
  rfl

end RatModel


end QT.Witnesses.CategoryTheory.Monoidal.Braided.Centered
