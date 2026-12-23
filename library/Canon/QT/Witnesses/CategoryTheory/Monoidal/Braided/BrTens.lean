import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Canon.CategoryTheory.Monoidal.Braided.BrTens.Sanity
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Ring.PUnit
import Mathlib.CategoryTheory.Presentable.StrongGenerator


noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Braided.BrTens

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction
  _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.Functor.OplaxMonoidal
  _root_.CategoryTheory.Functor.LaxLeftLinear _root_.CategoryTheory.Functor.LaxRightLinear
  _root_.CategoryTheory.Pr _root_.CategoryTheory.BrTensSanity Opposite

attribute [local instance] _root_.CategoryTheory.BrTensSanity.selfBimodule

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

section Rat

abbrev vectRat : Pr.{0, 0, 1} ℚ := vect ℚ

def vectCentral : CentralStructure vectRat vectRat vectRat :=
  tensorCentral ℚ

instance vectCentral_functor_monoidal : vectCentral.functor.Monoidal :=
  vectCentral.monoidal

theorem vectCentral_functor_obj_fst (x y : ModuleCat.{0} ℚ) :
    (vectCentral.functor.obj (x, y)).1 = x ⊗ y :=
  rfl

def vectCentered : CenteredStructure vectCentral.functor vectCentral.functor vectRat :=
  regularCentered vectCentral

theorem vectCentered_η (x : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) (m : ModuleCat.{0} ℚ) :
    vectCentered.η x m = (vectCentral.functor.obj x).2.β m :=
  rfl

end Rat


section Zero

abbrev vectZero : Pr.{0, 0, 1} PUnit := vect PUnit

theorem isZero_vectZero (X : ModuleCat.{0} PUnit) : IsZero X := by
  have : Subsingleton X := Module.subsingleton PUnit X
  exact ModuleCat.isZero_of_subsingleton X

instance : IsLeftModuleCategory PUnit vectZero vectZero :=
  (selfBimodule : BimoduleCategory vectZero vectZero vectZero).toIsLeftModuleCategory

instance : IsRightModuleCategory PUnit vectZero vectZero :=
  (selfBimodule : BimoduleCategory vectZero vectZero vectZero).toIsRightModuleCategory

def isColimitOfIsZero {J : Type u₁} [Category.{v₁} J] {B : Type u} [Category.{v} B] {K : J ⥤ B}
    (c : Cocone K) (hK : ∀ j, IsZero (K.obj j)) (hc : IsZero c.pt) : IsColimit c where
  desc s := hc.to_ s.pt
  fac _ j := (hK j).eq_of_src _ _
  uniq _ _ _ := hc.eq_of_src _ _

def homOfIsZero {E : Pr.{0, 0, 1} PUnit} (Φ : vectZero ⥤ E) (hΦ : ∀ X, IsZero (Φ.obj X)) :
    vectZero ⟶ E where
  functor := Φ
  additive := ⟨fun {X _ _ _} => (hΦ X).eq_of_src _ _⟩
  linear := ⟨fun {X _} _ _ => (hΦ X).eq_of_src _ _⟩
  preservesColimits :=
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {c} _ =>
      ⟨isColimitOfIsZero _ (fun _ => hΦ _) (hΦ c.pt)⟩⟩⟩⟩

theorem isZero_hom_obj {E : Pr.{0, 0, 1} PUnit} (F : vectZero ⟶ E) (X : ModuleCat.{0} PUnit) :
    IsZero (F.functor.obj X) := by
  haveI := F.additive
  first
  | exact F.functor.map_isZero (isZero_vectZero X)
  | exact @Functor.map_isZero _ _ _ _ _ _ F.functor
      (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ F.functor inferInstance) _
      (isZero_vectZero X)

theorem isZero_balanced_obj {E : Pr.{0, 0, 1} PUnit}
    (G : BalancedFunctor vectZero vectZero vectZero E) (m n : ModuleCat.{0} PUnit) :
    IsZero ((G.functor.obj m).obj n) := by
  obtain ⟨_, _, _⟩ := G.isBilinearCocontinuous.1 m
  exact (G.functor.obj m).map_isZero (isZero_vectZero n)

def zeroBalanced : BalancedFunctor vectZero vectZero vectZero vectZero where
  functor := curriedTensor (ModuleCat.{0} PUnit)
  isBilinearCocontinuous := IsTensorCategory.isBilinearCocontinuous_tensor
  balancing _ _ _ := (isZero_vectZero _).iso (isZero_vectZero _)
  naturality_left := by intros; exact (isZero_vectZero _).eq_of_src _ _
  naturality_mid := by intros; exact (isZero_vectZero _).eq_of_src _ _
  naturality_right := by intros; exact (isZero_vectZero _).eq_of_src _ _
  balancing_assoc := by intros; exact (isZero_vectZero _).eq_of_src _ _
  balancing_unit := by intros; exact (isZero_vectZero _).eq_of_src _ _

abbrev zeroRelTensor : RelativeDeligneKellyTensor vectZero vectZero vectZero where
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

abbrev zeroCentered :
    CenteredStructure (tensorCentral PUnit).functor (tensorCentral PUnit).functor vectZero :=
  regularCentered (tensorCentral PUnit)

end Zero


section RegularRelTensor

variable {k : Type w} [CommRing k] (C : Pr.{w, v, u} k) [MonoidalCategory C]
  [IsTensorCategory k C]

def regularBalanced : BalancedFunctor C C C C where
  functor := curriedTensor C
  isBilinearCocontinuous := IsTensorCategory.isBilinearCocontinuous_tensor
  balancing m a n := α_ m a n
  naturality_left := by intros; dsimp; simp
  naturality_mid := by intros; dsimp; simp
  naturality_right := by intros; dsimp; simp
  balancing_assoc := by intros; dsimp; monoidal
  balancing_unit := by intros; dsimp; monoidal

variable {C}

abbrev pcomp {E : Pr.{w, v, u} k} {F F' : C ⟶ E}
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F') (m n : C) :
    F.functor.obj (m ⊗ n) ⟶ F'.functor.obj (m ⊗ n) :=
  (η.app m).app n

theorem pcomp_nat_right {E : Pr.{w, v, u} k} {F F' : C ⟶ E}
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F') (m : C) {n n' : C} (g : n ⟶ n') :
    F.functor.map (m ◁ g) ≫ pcomp η m n' = pcomp η m n ≫ F'.functor.map (m ◁ g) :=
  (η.app m).naturality g

theorem pcomp_nat_left {E : Pr.{w, v, u} k} {F F' : C ⟶ E}
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F') {m m' : C} (f : m ⟶ m') (n : C) :
    F.functor.map (f ▷ n) ≫ pcomp η m' n = pcomp η m n ≫ F'.functor.map (f ▷ n) :=
  congr_app (η.naturality f) n

def descHom {E : Pr.{w, v, u} k} (F F' : C ⟶ E)
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F') : F ⟶ F' where
  app x := F.functor.map (λ_ x).inv ≫ pcomp η (𝟙_ C) x ≫ F'.functor.map (λ_ x).hom
  naturality x y g := by
    have h := pcomp_nat_right η (𝟙_ C) g
    simp only [Category.assoc]
    rw [← F.functor.map_comp_assoc, leftUnitor_inv_naturality, F.functor.map_comp_assoc,
      reassoc_of% h, ← F'.functor.map_comp, ← F'.functor.map_comp, leftUnitor_naturality]

theorem pcomp_balanced {E : Pr.{w, v, u} k} {F F' : C ⟶ E}
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F')
    (hη : IsBalancedNatTrans C η
      (fun m a n => F.functor.mapIso ((regularBalanced C).balancing m a n))
      (fun m a n => F'.functor.mapIso ((regularBalanced C).balancing m a n))) (m a n : C) :
    F.functor.map (α_ m a n).hom ≫ pcomp η m (a ⊗ n) =
      pcomp η (m ⊗ a) n ≫ F'.functor.map (α_ m a n).hom :=
  hη m a n

theorem descHom_pcomp {E : Pr.{w, v, u} k} {F F' : C ⟶ E}
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F')
    (hη : IsBalancedNatTrans C η
      (fun m a n => F.functor.mapIso ((regularBalanced C).balancing m a n))
      (fun m a n => F'.functor.mapIso ((regularBalanced C).balancing m a n))) (m n : C) :
    (descHom F F' η).app (m ⊗ n) = pcomp η m n := by
  change F.functor.map (λ_ (m ⊗ n)).inv ≫ pcomp η (𝟙_ C) (m ⊗ n) ≫
    F'.functor.map (λ_ (m ⊗ n)).hom = pcomp η m n
  rw [leftUnitor_tensor_inv, leftUnitor_tensor_hom, F.functor.map_comp, F'.functor.map_comp,
    Category.assoc, reassoc_of% (pcomp_balanced η hη (𝟙_ C) m n), ← F'.functor.map_comp_assoc,
    Iso.hom_inv_id, F'.functor.map_id, Category.id_comp, ← pcomp_nat_left,
    ← F.functor.map_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    F.functor.map_id, Category.id_comp]

theorem hom_eq_descHom {E : Pr.{w, v, u} k} {F F' : C ⟶ E} (θ : F ⟶ F')
    (η : (precomp (regularBalanced C).functor E).obj F ⟶
      (precomp (regularBalanced C).functor E).obj F')
    (h : (precomp (regularBalanced C).functor E).map θ = η) : θ = descHom F F' η := by
  refine NatTrans.ext (funext fun x => ?_)
  have h1 : θ.app (𝟙_ C ⊗ x) = pcomp η (𝟙_ C) x := congr_app (congr_app h (𝟙_ C)) x
  have h2 := θ.naturality (λ_ x).hom
  change θ.app x = F.functor.map (λ_ x).inv ≫ pcomp η (𝟙_ C) x ≫ F'.functor.map (λ_ x).hom
  rw [← h1, ← h2, ← F.functor.map_comp_assoc, Iso.inv_hom_id, F.functor.map_id,
    Category.id_comp]

def unitHom {E : Pr.{w, v, u} k} (G : BalancedFunctor C C C E) : C ⟶ E where
  functor := G.functor.obj (𝟙_ C)
  additive := (G.isBilinearCocontinuous.1 (𝟙_ C)).fst
  linear := (G.isBilinearCocontinuous.1 (𝟙_ C)).snd.1
  preservesColimits := (G.isBilinearCocontinuous.1 (𝟙_ C)).snd.2

def unitIsoApp {E : Pr.{w, v, u} k} (G : BalancedFunctor C C C E) (m n : C) :
    (G.functor.obj (𝟙_ C)).obj (m ⊗ n) ≅ (G.functor.obj m).obj n :=
  (G.balancing (𝟙_ C) m n).symm ≪≫ (G.functor.mapIso (λ_ m)).app n

theorem unitIsoApp_nat_right {E : Pr.{w, v, u} k} (G : BalancedFunctor C C C E) (m : C)
    {n n' : C} (g : n ⟶ n') :
    (G.functor.obj (𝟙_ C)).map (m ◁ g) ≫ (unitIsoApp G m n').hom =
      (unitIsoApp G m n).hom ≫ (G.functor.obj m).map g := by
  have h : (G.functor.obj (𝟙_ C ⊗ m)).map g ≫ (G.balancing (𝟙_ C) m n').hom =
      (G.balancing (𝟙_ C) m n).hom ≫ (G.functor.obj (𝟙_ C)).map (m ◁ g) :=
    G.naturality_right (𝟙_ C) m g
  change _ ≫ (G.balancing (𝟙_ C) m n').inv ≫ (G.functor.map (λ_ m).hom).app n' =
    ((G.balancing (𝟙_ C) m n).inv ≫ (G.functor.map (λ_ m).hom).app n) ≫ _
  rw [Category.assoc, Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id_assoc,
    NatTrans.naturality]

theorem unitIsoApp_nat_left {E : Pr.{w, v, u} k} (G : BalancedFunctor C C C E) {m m' : C}
    (f : m ⟶ m') (n : C) :
    (G.functor.obj (𝟙_ C)).map (f ▷ n) ≫ (unitIsoApp G m' n).hom =
      (unitIsoApp G m n).hom ≫ (G.functor.map f).app n := by
  have h : (G.functor.map (𝟙_ C ◁ f)).app n ≫ (G.balancing (𝟙_ C) m' n).hom =
      (G.balancing (𝟙_ C) m n).hom ≫ (G.functor.obj (𝟙_ C)).map (f ▷ n) :=
    G.naturality_mid (𝟙_ C) f n
  change _ ≫ (G.balancing (𝟙_ C) m' n).inv ≫ (G.functor.map (λ_ m').hom).app n =
    ((G.balancing (𝟙_ C) m n).inv ≫ (G.functor.map (λ_ m).hom).app n) ≫ _
  rw [Category.assoc, Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id_assoc,
    ← NatTrans.comp_app, ← G.functor.map_comp, leftUnitor_naturality, G.functor.map_comp,
    NatTrans.comp_app]

def unitIso {E : Pr.{w, v, u} k} (G : BalancedFunctor C C C E) :
    (precomp (regularBalanced C).functor E).obj (unitHom G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents (fun n => unitIsoApp G m n)
      (fun g => unitIsoApp_nat_right G m g))
    (fun f => NatTrans.ext (funext fun n => unitIsoApp_nat_left G f n))

theorem unitIso_balanced {E : Pr.{w, v, u} k} (G : BalancedFunctor C C C E) :
    IsBalancedNatTrans C (unitIso G).hom
      (fun m a n => (unitHom G).functor.mapIso ((regularBalanced C).balancing m a n))
      G.balancing := by
  intro m a n
  have h1 : (G.balancing (𝟙_ C) (m ⊗ a) n).hom ≫ (G.functor.obj (𝟙_ C)).map (α_ m a n).hom =
      (G.functor.map (α_ (𝟙_ C) m a).inv).app n ≫ (G.balancing (𝟙_ C ⊗ m) a n).hom ≫
        (G.balancing (𝟙_ C) m (a ⊗ n)).hom :=
    G.balancing_assoc (𝟙_ C) m a n
  have h2 : (G.functor.map ((λ_ m).hom ▷ a)).app n ≫ (G.balancing m a n).hom =
      (G.balancing (𝟙_ C ⊗ m) a n).hom ≫ (G.functor.map (λ_ m).hom).app (a ⊗ n) :=
    G.naturality_left (λ_ m).hom a n
  change (G.functor.obj (𝟙_ C)).map (α_ m a n).hom ≫ (G.balancing (𝟙_ C) m (a ⊗ n)).inv ≫
      (G.functor.map (λ_ m).hom).app (a ⊗ n) =
    ((G.balancing (𝟙_ C) (m ⊗ a) n).inv ≫ (G.functor.map (λ_ (m ⊗ a)).hom).app n) ≫
      (G.balancing m a n).hom
  rw [Category.assoc, Iso.eq_inv_comp, reassoc_of% h1, Iso.hom_inv_id_assoc, ← h2,
    ← NatTrans.comp_app_assoc, ← G.functor.map_comp, leftUnitor_tensor_hom]

abbrev regularRelTensor : RelativeDeligneKellyTensor C C C where
  pt := C
  ι := regularBalanced C
  existsUnique_hom _ F F' η hη :=
    ⟨descHom F F' η, NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
        descHom_pcomp η hη m n)),
      fun θ h => hom_eq_descHom θ η h⟩
  exists_iso _ G := ⟨unitHom G, unitIso G, unitIso_balanced G⟩

end RegularRelTensor



end QT.Witnesses.CategoryTheory.Monoidal.Braided.BrTens
