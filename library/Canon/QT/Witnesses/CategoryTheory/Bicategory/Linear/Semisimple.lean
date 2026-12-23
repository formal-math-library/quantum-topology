import Canon.CategoryTheory.Bicategory.Linear.Semisimple
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.EilenbergMoore
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Monad.Limits

namespace QT.Witnesses.CategoryTheory.Bicategory.Linear.Semisimple

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `Vec_ℚ`: finite-dimensional `ℚ`-vector spaces. -/
abbrev VecQ : Type 1 := FGModuleCat.{0} ℚ

/-- Left duals in `Vec_ℚ` through the symmetry. -/
instance : RigidCategory VecQ := BraidedCategory.rigidCategoryOfRightRigidCategory

/-- `Hom(𝟙, W) ≃ W` in `Vec_ℚ`, `f ↦ f 1`. -/
def homUnitEquiv (W : VecQ) : (𝟙_ VecQ ⟶ W) ≃ₗ[ℚ] W where
  toFun f := f.hom.hom (1 : ℚ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℚ _))
  right_inv w := one_smul ℚ w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `ℚ`-modules. -/
def homBiproductEquiv {n : ℕ} (X : VecQ) (S : Fin n → VecQ) :
    (X ⟶ ⨁ S) ≃ₗ[ℚ] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec_ℚ` is injective. -/
theorem injective_of_mono {X Y : VecQ} (f : Y ⟶ X) [Mono f] : Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of ℚ (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `ℚ` of `Vec_ℚ` is simple. -/
instance simple_unit : Simple (𝟙_ VecQ) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ VecQ)
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := ℚ) (congrArg (fun g => g.hom.hom (1 : ℚ)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        let a : ℚ := f.hom.hom y
        have ha : a ≠ 0 := hy
        refine ⟨a⁻¹ • (show ℚ from c) • y, ?_⟩
        rw [map_smul, map_smul]
        change a⁻¹ * ((show ℚ from c) * a) = (show ℚ from c)
        rw [mul_comm (show ℚ from c), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec_ℚ` is isomorphic to the unit `ℚ`. -/
theorem nonempty_iso_unit_of_simple (X : VecQ) [Simple X] : Nonempty (X ≅ 𝟙_ VecQ) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ VecQ ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective ℚ hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul ℚ x).symm.trans (congrArg (fun u => u.hom.hom (1 : ℚ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `dim ⨁_{i < n} ℚ = n` in `Vec_ℚ`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank ℚ (⨁ fun _ : Fin n => 𝟙_ VecQ : VecQ) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => homUnitEquiv (𝟙_ VecQ)).finrank_eq]
  exact Module.finrank_fin_fun ℚ

/-- `Vec_ℚ` is a (multi)fusion category. -/
instance isMultifusion : IsMultifusionCategory ℚ VecQ where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X :=
    ⟨Module.finrank ℚ X, fun _ => 𝟙_ _, fun _ => inferInstance,
      ⟨(LinearEquiv.ofFinrankEq X _ (finrank_biproduct_unit _).symm).toFGModuleCatIso⟩⟩
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, nonempty_iso_unit_of_simple X⟩⟩

section Regular

variable (k : Type) [Field k] (C : Type 1) [Category.{0} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The right action of `C` on itself by `⊗` is `k`-bilinear. -/
theorem isLinearRightAction_self : IsLinearRightAction k C C := by
  refine IsLinearRightAction.mk ?_ ?_ ?_ ?_ <;> intros <;>
    first
    | exact MonoidalPreadditive.add_whiskerRight (C := C) _ _
    | exact MonoidalPreadditive.whiskerLeft_add (C := C) _ _
    | exact MonoidalLinear.smul_whiskerRight (R := k) (C := C) _ _ _
    | exact MonoidalLinear.whiskerLeft_smul (R := k) (C := C) _ _ _

variable [RigidCategory C] [IsMultifusionCategory k C]

include k in
/-- A multifusion category is finite semisimple as a linear category. -/
theorem isFiniteSemisimpleCategory_self : IsFiniteSemisimpleCategory C where
  isSemisimpleObject X := by
    obtain ⟨n, S, hS, ⟨e⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := k) X
    exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e.symm⟩⟩
  comp_ne_zero {X Y Z} _ _ _ {f g} hf hg h := by
    have := isIso_of_hom_simple hf
    have := isIso_of_hom_simple hg
    refine Simple.not_isZero X ((IsZero.iff_id_eq_zero _).2 ?_)
    calc 𝟙 X = (f ≫ g) ≫ inv g ≫ inv f := by
          simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id]
      _ = 0 := by rw [h, zero_comp]
  toHasFiniteBiproducts := inferInstance
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom := IsMultifusionCategory.finiteDimensional_hom
  finite_simpleClasses := by
    obtain ⟨n, S, hS⟩ := IsMultifusionCategory.exists_simple_representatives k (C := C)
    choose i hi using fun x : {x : _root_.Quotient (isIsomorphicSetoid C) // Simple x.out} =>
      hS x.1.out x.2
    refine Finite.of_injective i fun x y hxy => Subtype.ext ?_
    rw [← _root_.Quotient.out_eq x.1, ← _root_.Quotient.out_eq y.1]
    exact _root_.Quotient.sound ⟨(hi x).some ≪≫ eqToIso (congrArg S hxy) ≪≫ (hi y).some.symm⟩

end Regular

/-- The regular right module `Vec_ℚ` over the fusion category `Vec_ℚ` (`V ⊙ W = V ⊗ W`), a finite
semisimple right module category: the prototypical object of `Mod(Vec_ℚ) = 2Vect_ℚ`. -/
def regular : FinSemisimpleRightModCat.{0, 0, 1, 0, 1} ℚ VecQ where
  carrier := VecQ
  isLinearRightAction := isLinearRightAction_self ℚ VecQ
  finiteDimensional_hom := IsMultifusionCategory.finiteDimensional_hom
  isFiniteSemisimpleCategory := isFiniteSemisimpleCategory_self ℚ VecQ

section Kar

open _root_.CategoryTheory.Bicategory

section Prod

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]

/-- The product of two preadditive categories is preadditive, with componentwise addition. -/
instance prodPreadditive : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

/-- A product of idempotent complete categories is idempotent complete. -/
instance prodIsIdempotentComplete [IsIdempotentComplete C] [IsIdempotentComplete D] :
    IsIdempotentComplete (C × D) :=
  ⟨fun X p hp => by
    obtain ⟨Y₁, i₁, e₁, h₁, h₁'⟩ :=
      IsIdempotentComplete.idempotents_split X.1 p.1 (congrArg Prod.fst hp)
    obtain ⟨Y₂, i₂, e₂, h₂, h₂'⟩ :=
      IsIdempotentComplete.idempotents_split X.2 p.2 (congrArg Prod.snd hp)
    exact ⟨(Y₁, Y₂), (i₁, i₂), (e₁, e₂), Prod.ext h₁ h₂, Prod.ext h₁' h₂'⟩⟩

variable [HasBinaryBiproducts C] [HasBinaryBiproducts D]

/-- The componentwise binary bicone in a product category. -/
@[simps]
def prodBicone (X Y : C × D) : BinaryBicone X Y where
  pt := (X.1 ⊞ Y.1, X.2 ⊞ Y.2)
  fst := (biprod.fst, biprod.fst)
  snd := (biprod.snd, biprod.snd)
  inl := (biprod.inl, biprod.inl)
  inr := (biprod.inr, biprod.inr)
  inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
  inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
  inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
  inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd

/-- The componentwise binary bicone is a biproduct. -/
def prodBiconeIsBilimit (X Y : C × D) : (prodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (Prod.ext biprod.total biprod.total)

instance prodHasBinaryBiproducts : HasBinaryBiproducts (C × D) :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨_, prodBiconeIsBilimit X Y⟩⟩

variable [HasZeroObject C] [HasZeroObject D]

open ZeroObject in
instance prodHasZeroObject : HasZeroObject (C × D) :=
  ⟨⟨((0 : C), (0 : D)), (IsZero.iff_id_eq_zero _).2
    (Prod.ext ((isZero_zero C).eq_of_src _ _) ((isZero_zero D).eq_of_src _ _))⟩⟩

instance prodHasFiniteBiproducts : HasFiniteBiproducts (C × D) :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := C × D)
  HasFiniteBiproducts.of_hasFiniteProducts

end Prod

section AddFunctor

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]

/-- The pointwise biproduct of two functors. -/
@[simps]
def biprodFunctor [HasBinaryBiproducts D] (F G : C ⥤ D) : C ⥤ D where
  obj X := F.obj X ⊞ G.obj X
  map f := biprod.map (F.map f) (G.map f)

omit [Preadditive C] in
theorem biprod_map_add [HasBinaryBiproducts D] {W X Y Z : D} (f f' : W ⟶ Y) (g g' : X ⟶ Z) :
    biprod.map (f + f') (g + g') = biprod.map f g + biprod.map f' g' := by
  apply biprod.hom_ext <;> simp

instance [HasBinaryBiproducts D] (F G : C ⥤ D) [F.Additive] [G.Additive] :
    (biprodFunctor F G).Additive where
  map_add {X Y f g} := by
    show biprod.map _ _ = biprod.map _ _ + biprod.map _ _
    rw [F.map_add, G.map_add]
    exact biprod_map_add _ _ _ _

/-- The pointwise biproduct bicone of two additive functors. -/
def addFunctorBicone [HasBinaryBiproducts D] (F G : C ⥤+ D) : BinaryBicone F G where
  pt := ⟨biprodFunctor F.obj G.obj, (inferInstance : (biprodFunctor F.obj G.obj).Additive)⟩
  fst := ObjectProperty.homMk { app X := biprod.fst, naturality _ _ _ := biprod.map_fst _ _ }
  snd := ObjectProperty.homMk { app X := biprod.snd, naturality _ _ _ := biprod.map_snd _ _ }
  inl := ObjectProperty.homMk
    { app X := biprod.inl, naturality _ _ _ := (biprod.inl_map _ _).symm }
  inr := ObjectProperty.homMk
    { app X := biprod.inr, naturality _ _ _ := (biprod.inr_map _ _).symm }
  inl_fst := by ext; exact biprod.inl_fst
  inl_snd := by ext; exact biprod.inl_snd
  inr_fst := by ext; exact biprod.inr_fst
  inr_snd := by ext; exact biprod.inr_snd

/-- The pointwise biproduct bicone is a biproduct. -/
def addFunctorBiconeIsBilimit [HasBinaryBiproducts D] (F G : C ⥤+ D) :
    (addFunctorBicone F G).IsBilimit :=
  isBinaryBilimitOfTotal _ (by ext; exact biprod.total)

instance addFunctorHasBinaryBiproducts [HasBinaryBiproducts D] : HasBinaryBiproducts (C ⥤+ D) :=
  ⟨fun F G => HasBinaryBiproduct.mk ⟨_, addFunctorBiconeIsBilimit F G⟩⟩

open ZeroObject in
instance addFunctorHasZeroObject [HasZeroObject D] : HasZeroObject (C ⥤+ D) :=
  ⟨⟨⟨0, (inferInstance : (0 : C ⥤ D).Additive)⟩,
    IsZero.of_full_of_faithful_of_isZero (AdditiveFunctor.forget C D) _
      (Functor.isZero _ fun _ => Functor.zero_obj _)⟩⟩

instance addFunctorHasFiniteBiproducts [HasBinaryBiproducts D] [HasZeroObject D] :
    HasFiniteBiproducts (C ⥤+ D) :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := C ⥤+ D)
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Additive functors into an idempotent complete category form an idempotent complete category:
a retract of an additive functor is additive. -/
instance addFunctorIsIdempotentComplete [IsIdempotentComplete D] :
    IsIdempotentComplete (C ⥤+ D) :=
  ⟨fun F e he => by
    obtain ⟨Y, i, r, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split F.obj e.hom
      (congrArg (fun t => t.hom) he)
    have key : ∀ {X X' : C} (f : X ⟶ X'), Y.map f = i.app X ≫ F.obj.map f ≫ r.app X' := by
      intro X X' f
      calc Y.map f = (i.app X ≫ r.app X) ≫ Y.map f := by
            rw [← NatTrans.comp_app, h₁, NatTrans.id_app, Category.id_comp]
        _ = i.app X ≫ F.obj.map f ≫ r.app X' := by rw [Category.assoc, r.naturality]
    have : Y.Additive := ⟨fun {X X' f g} => by
      rw [key, key, key, F.obj.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩
    exact ⟨⟨Y, this⟩, ObjectProperty.homMk i, ObjectProperty.homMk r,
      ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩⟩

end AddFunctor

section Inj

variable (C : Type*) [Category* C] [Preadditive C] (D : Type*) [Category* D] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D]

open ZeroObject in
/-- The inclusion `X ↦ (X, 0)` of the first factor. -/
@[simps]
def inlFunctor : C ⥤ C × D where
  obj X := (X, 0)
  map f := (f, 0)
  map_id _ := Prod.ext rfl ((isZero_zero D).eq_of_src _ _)
  map_comp _ _ := Prod.ext rfl ((isZero_zero D).eq_of_src _ _)

open ZeroObject in
/-- The inclusion `Y ↦ (0, Y)` of the second factor. -/
@[simps]
def inrFunctor : D ⥤ C × D where
  obj Y := (0, Y)
  map f := (0, f)
  map_id _ := Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
  map_comp _ _ := Prod.ext ((isZero_zero C).eq_of_src _ _) rfl

open ZeroObject in
instance : (inlFunctor C D).Additive where
  map_add := Prod.ext rfl ((isZero_zero D).eq_of_src _ _)

open ZeroObject in
instance : (inrFunctor C D).Additive where
  map_add := Prod.ext ((isZero_zero C).eq_of_src _ _) rfl

instance : (_root_.CategoryTheory.Prod.fst C D).Additive where
  map_add := rfl

instance : (_root_.CategoryTheory.Prod.snd C D).Additive where
  map_add := rfl

end Inj

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  hasZeroObject_of_hasTerminal_object

/-- An idempotent complete additive category (preadditive, finite biproducts, idempotents split),
in fixed universes. -/
structure KarCat : Type 2 where
  /-- The underlying category. -/
  carrier : Type 1
  [cat : Category.{0} carrier]
  [pre : Preadditive carrier]
  [bip : HasFiniteBiproducts carrier]
  [idem : IsIdempotentComplete carrier]

attribute [instance] KarCat.cat KarCat.pre KarCat.bip KarCat.idem

namespace KarCat

/-- The 2-category of idempotent complete additive categories, additive functors and natural
transformations (the 2-category `Kar` of Karoubian additive categories). -/
instance bicategory : Bicategory.{1, 1} KarCat where
  Hom C D := C.carrier ⥤+ D.carrier
  id C := AdditiveFunctor.of (𝟭 C.carrier)
  comp F G := AdditiveFunctor.of (F.obj ⋙ G.obj)
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ η := ObjectProperty.homMk (Functor.whiskerLeft F.obj η.hom)
  whiskerRight η H := ObjectProperty.homMk (Functor.whiskerRight η.hom H.obj)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := by ext; rfl
  whiskerLeft_comp _ _ _ _ _ _ := by ext; rfl
  id_whiskerLeft _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  comp_whiskerLeft _ _ _ _ _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  id_whiskerRight _ g := by ext; exact g.obj.map_id _
  comp_whiskerRight _ _ i := by ext; exact i.obj.map_comp _ _
  whiskerRight_id _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_comp _ _ _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_assoc _ _ _ _ _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_exchange η θ := by ext x; exact (θ.hom.naturality (η.hom.app x)).symm
  pentagon _ _ _ i := by ext; exact (congrArg (· ≫ _) (i.obj.map_id _)).trans (Category.id_comp _)
  triangle _ g := by ext; exact (Category.id_comp _).trans (g.obj.map_id _).symm

instance (a b : KarCat) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (a.carrier ⥤+ b.carrier))

/-- The components of a 2-morphism, read off an equation of 2-morphisms. -/
theorem app_eq {a b : KarCat} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : θ = θ') (X : a.carrier) :
    θ.hom.app X = θ'.hom.app X := by rw [h]

@[simp]
theorem comp_app {a b : KarCat} {f g h : a ⟶ b} (θ : f ⟶ g) (θ' : g ⟶ h) (X : a.carrier) :
    (θ ≫ θ').hom.app X = θ.hom.app X ≫ θ'.hom.app X := rfl

@[simp]
theorem whiskerLeft_app {a b c : KarCat} (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h) (X : a.carrier) :
    (f ◁ θ).hom.app X = θ.hom.app (f.obj.obj X) := rfl

@[simp]
theorem whiskerRight_app {a b c : KarCat} {f g : a ⟶ b} (θ : f ⟶ g) (h : b ⟶ c) (X : a.carrier) :
    (θ ▷ h).hom.app X = h.obj.map (θ.hom.app X) := rfl

@[simp]
theorem associator_hom_app {a b c d : KarCat} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (X : a.carrier) : (α_ f g h).hom.hom.app X = 𝟙 _ := rfl

@[simp]
theorem associator_inv_app {a b c d : KarCat} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (X : a.carrier) : (α_ f g h).inv.hom.app X = 𝟙 _ := rfl

@[simp]
theorem leftUnitor_hom_app {a b : KarCat} (f : a ⟶ b) (X : a.carrier) :
    (Bicategory.leftUnitor f).hom.hom.app X = 𝟙 _ := rfl

@[simp]
theorem leftUnitor_inv_app {a b : KarCat} (f : a ⟶ b) (X : a.carrier) :
    (Bicategory.leftUnitor f).inv.hom.app X = 𝟙 _ := rfl

@[simp]
theorem rightUnitor_hom_app {a b : KarCat} (f : a ⟶ b) (X : a.carrier) :
    (Bicategory.rightUnitor f).hom.hom.app X = 𝟙 _ := rfl

@[simp]
theorem rightUnitor_inv_app {a b : KarCat} (f : a ⟶ b) (X : a.carrier) :
    (Bicategory.rightUnitor f).inv.hom.app X = 𝟙 _ := rfl

@[simp]
theorem id_app' {a b : KarCat} (f : a ⟶ b) (X : a.carrier) : (𝟙 f : f ⟶ f).hom.app X = 𝟙 _ :=
  rfl

/-- The 2-category `Kar` is locally additive. -/
theorem isLocallyAdditive : IsLocallyAdditive KarCat where
  homBiproducts a b := inferInstanceAs (HasFiniteBiproducts (a.carrier ⥤+ b.carrier))
  whiskerLeft_add _ _ _ _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))
  add_whiskerRight _ _ h :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => h.obj.map_add))

/-- The additive category of modules over the zero ring: every object is zero. -/
abbrev zero : KarCat := ⟨ModuleCat.{0} PUnit.{1}⟩

/-- The idempotent complete additive category of `ℚ`-vector spaces. -/
abbrev vect : KarCat := ⟨ModuleCat.{0} ℚ⟩

theorem isZero_id_zero : IsZero (𝟙 zero) :=
  IsZero.of_full_of_faithful_of_isZero (AdditiveFunctor.forget _ _) _
    (Functor.isZero _ fun _ =>
      @ModuleCat.isZero_of_subsingleton _ _ _ (Module.subsingleton PUnit _))

/-- The product category, the direct sum of `X₁` and `X₂`. -/
abbrev prod (X₁ X₂ : KarCat) : KarCat := ⟨X₁.carrier × X₂.carrier⟩

open ZeroObject in
/-- The direct sum of `X₁`, `X₂` in `Kar`: the product `X₁ × X₂` with the inclusions
`X ↦ (X, 0)`, `Y ↦ (0, Y)` and the two projections. -/
def binaryDirectSum (X₁ X₂ : KarCat) :
    letI := isLocallyAdditive
    BinaryDirectSum X₁ X₂ :=
  letI := isLocallyAdditive
  { pt := prod X₁ X₂
    ι₁ := AdditiveFunctor.of (inlFunctor X₁.carrier X₂.carrier)
    ι₂ := AdditiveFunctor.of (inrFunctor X₁.carrier X₂.carrier)
    π₁ := AdditiveFunctor.of (_root_.CategoryTheory.Prod.fst X₁.carrier X₂.carrier)
    π₂ := AdditiveFunctor.of (_root_.CategoryTheory.Prod.snd X₁.carrier X₂.carrier)
    ιπ₁ := ObjectProperty.isoMk _ (Iso.refl _)
    ιπ₂ := ObjectProperty.isoMk _ (Iso.refl _)
    isZero_ι₁_π₂ := IsZero.of_full_of_faithful_of_isZero (AdditiveFunctor.forget _ _) _
      (Functor.isZero _ fun _ => isZero_zero _)
    isZero_ι₂_π₁ := IsZero.of_full_of_faithful_of_isZero (AdditiveFunctor.forget _ _) _
      (Functor.isZero _ fun _ => isZero_zero _)
    bicone :=
      { pt := 𝟙 (prod X₁ X₂)
        fst := ObjectProperty.homMk
          { app X := ((𝟙 X.1, 0) : X ⟶ (X.1, 0))
            naturality _ _ _ := Prod.ext
              ((Category.comp_id _).trans (Category.id_comp _).symm)
              (comp_zero.trans zero_comp.symm) }
        snd := ObjectProperty.homMk
          { app X := ((0, 𝟙 X.2) : X ⟶ (0, X.2))
            naturality _ _ _ := Prod.ext
              (comp_zero.trans zero_comp.symm)
              ((Category.comp_id _).trans (Category.id_comp _).symm) }
        inl := ObjectProperty.homMk
          { app X := ((𝟙 X.1, 0) : (X.1, 0) ⟶ X)
            naturality _ _ _ := Prod.ext
              ((Category.comp_id _).trans (Category.id_comp _).symm)
              (zero_comp.trans zero_comp.symm) }
        inr := ObjectProperty.homMk
          { app X := ((0, 𝟙 X.2) : (0, X.2) ⟶ X)
            naturality _ _ _ := Prod.ext
              (zero_comp.trans zero_comp.symm)
              ((Category.comp_id _).trans (Category.id_comp _).symm) }
        inl_fst := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
          Prod.ext (Category.id_comp _) ((isZero_zero _).eq_of_src _ _)))
        inl_snd := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
          Prod.ext (Category.id_comp _) zero_comp))
        inr_fst := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
          Prod.ext zero_comp (Category.id_comp _)))
        inr_snd := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
          Prod.ext ((isZero_zero _).eq_of_src _ _) (Category.id_comp _))) }
    isBilimit := isBinaryBilimitOfTotal _ (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
      Prod.ext ((congrArg₂ (· + ·) (Category.id_comp _) zero_comp).trans (add_zero _))
        ((congrArg₂ (· + ·) zero_comp (Category.id_comp _)).trans (zero_add _)))))
    biconeIso := Iso.refl _ }

/-- `Kar` is additive. -/
theorem hasFiniteDirectSums : HasFiniteDirectSums KarCat :=
  { isLocallyAdditive with
    exists_isZero := ⟨zero, isZero_id_zero⟩
    nonempty_binaryDirectSum := fun X₁ X₂ => ⟨binaryDirectSum X₁ X₂⟩ }

section Monad

variable {a : KarCat} (p : a ⟶ a) [MonObj p]

/-- The unit of a monad in `Kar`, as a natural transformation. -/
abbrev η : 𝟭 a.carrier ⟶ p.obj := (MonObj.one : 𝟙 a ⟶ p).hom

/-- The multiplication of a monad in `Kar`, as a natural transformation. -/
abbrev μ : p.obj ⋙ p.obj ⟶ p.obj := (MonObj.mul : p ≫ p ⟶ p).hom

/-- Two 2-morphisms of `Kar` with the same components are equal. -/
theorem hom_ext' {b : KarCat} {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : ∀ X, θ.hom.app X = θ'.hom.app X) :
    θ = θ' :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext h))

theorem η_μ (X : a.carrier) : (η p).app (p.obj.obj X) ≫ (μ p).app X = 𝟙 _ :=
  app_eq (MonObj.mul_one p) X

theorem map_η_μ (X : a.carrier) : p.obj.map ((η p).app X) ≫ (μ p).app X = 𝟙 _ :=
  app_eq (MonObj.one_mul p) X

theorem map_μ_μ (X : a.carrier) :
    p.obj.map ((μ p).app X) ≫ (μ p).app X = (μ p).app (p.obj.obj X) ≫ (μ p).app X :=
  (app_eq (MonObj.mul_assoc p) X).trans (Category.id_comp _)

/-- A monad in `Kar` as a Mathlib monad on the underlying category. -/
def toMonad : Monad a.carrier where
  toFunctor := p.obj
  η := η p
  μ := μ p
  assoc X := map_μ_μ p X
  left_unit X := η_μ p X
  right_unit X := map_η_μ p X

instance : ((toMonad p : Monad a.carrier) : a.carrier ⥤ a.carrier).Additive :=
  inferInstanceAs p.obj.Additive

instance : HasFiniteProducts (Monad.Algebra (toMonad p)) :=
  ⟨fun _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (Monad.forget _)⟩

instance : HasFiniteBiproducts (Monad.Algebra (toMonad p)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance : IsIdempotentComplete (Monad.Algebra (toMonad p)) := by
  rw [Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro A e he
  have : HasEqualizer (𝟙 A.A) e.f :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent a.carrier).1
      inferInstance A.A e.f (congrArg Monad.Algebra.Hom.f he)
  have h2 : HasLimit (parallelPair
      ((parallelPair (𝟙 A) e ⋙ Monad.forget (toMonad p)).map WalkingParallelPairHom.left)
      ((parallelPair (𝟙 A) e ⋙ Monad.forget (toMonad p)).map WalkingParallelPairHom.right)) :=
    this
  have : HasLimit (parallelPair (𝟙 A) e ⋙ Monad.forget (toMonad p)) :=
    hasLimit_of_iso (diagramIsoParallelPair _).symm
  exact Monad.hasLimit_of_comp_forget_hasLimit _

/-- The Eilenberg–Moore category of a monad in `Kar`, an object of `Kar`. -/
abbrev emObj : KarCat := ⟨Monad.Algebra (toMonad p)⟩

instance : (Monad.free (toMonad p)).Additive where
  map_add := Monad.Algebra.Hom.ext (Functor.map_add _)

/-- The free functor, a 1-morphism `a ⟶ EM(p)`. -/
abbrev freeHom : a ⟶ emObj p := AdditiveFunctor.of (Monad.free (toMonad p))

/-- The forgetful functor, a 1-morphism `EM(p) ⟶ a`. -/
abbrev forgetHom : emObj p ⟶ a := AdditiveFunctor.of (Monad.forget (toMonad p))

omit [MonObj p] in
theorem leftZigzag_eq' {b : KarCat} {f : a ⟶ b} {g : b ⟶ a} (u : 𝟙 a ⟶ f ≫ g)
    (c : g ≫ f ⟶ 𝟙 b) : leftZigzag u c = u ▷ f ≫ (α_ f g f).hom ≫ f ◁ c := by
  simp only [leftZigzag]; bicategory

omit [MonObj p] in
theorem rightZigzag_eq' {b : KarCat} {f : a ⟶ b} {g : b ⟶ a} (u : 𝟙 a ⟶ f ≫ g)
    (c : g ≫ f ⟶ 𝟙 b) : rightZigzag u c = g ◁ u ≫ (α_ g f g).inv ≫ c ▷ g := by
  simp only [rightZigzag]; bicategory

/-- The free–forgetful adjunction in `Kar`. -/
def emAdj : Bicategory.Adjunction (freeHom p) (forgetHom p) where
  unit := ObjectProperty.homMk
    { app X := (η p).app X
      naturality _ _ f := (η p).naturality f }
  counit := ObjectProperty.homMk
    { app A := ⟨A.a, A.assoc.symm⟩
      naturality _ _ f := Monad.Algebra.Hom.ext f.h }
  left_triangle := by
    rw [leftZigzag_eq']
    refine hom_ext' fun X => Monad.Algebra.Hom.ext ?_
    show p.obj.map ((η p).app X) ≫ 𝟙 _ ≫ (μ p).app X = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, map_η_μ]
  right_triangle := by
    rw [rightZigzag_eq']
    refine hom_ext' fun A => ?_
    show (η p).app A.A ≫ 𝟙 _ ≫ A.a = 𝟙 _ ≫ 𝟙 _
    exact (congrArg ((η p).app A.A ≫ ·) (Category.id_comp A.a)).trans
      (A.unit.trans (Category.id_comp _).symm)

/-- The Eilenberg–Moore splitting of a monad in `Kar`. -/
def emSplitting : MonadSplitting p (freeHom p) (forgetHom p) where
  adj := emAdj p
  ψ := ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  unit_ψ := hom_ext' fun X => Category.comp_id _
  mul_ψ := hom_ext' fun X => by
    show 𝟙 _ ≫ 𝟙 _ ≫ (μ p).app X ≫ 𝟙 _ ≫ 𝟙 _ = p.obj.map (𝟙 _) ≫ 𝟙 _ ≫ (μ p).app X
    simp

variable {p} (Δ : SeparabilitySection p)

/-- The separability section as a natural transformation. -/
abbrev δ : p.obj ⟶ p.obj ⋙ p.obj := Δ.sec.hom

theorem δ_μ (X : a.carrier) : (δ Δ).app X ≫ (μ p).app X = 𝟙 _ :=
  app_eq Δ.sec_mul X

theorem μ_δ_dom (X : a.carrier) :
    (μ p).app X ≫ (δ Δ).app X = (δ Δ).app (p.obj.obj X) ≫ p.obj.map ((μ p).app X) :=
  (app_eq Δ.mul_sec_dom X).trans (congrArg (_ ≫ ·) (Category.id_comp _))

theorem μ_δ_cod (X : a.carrier) :
    (μ p).app X ≫ (δ Δ).app X = p.obj.map ((δ Δ).app X) ≫ (μ p).app (p.obj.obj X) :=
  (app_eq Δ.mul_sec_cod X).trans (congrArg (_ ≫ ·) (Category.id_comp _))

theorem sec_isHom {X : a.carrier} (act : p.obj.obj X ⟶ X)
    (hassoc : (μ p).app X ≫ act = p.obj.map act ≫ act) :
    p.obj.map ((η p).app X ≫ (δ Δ).app X ≫ p.obj.map act) ≫ (μ p).app X =
      act ≫ (η p).app X ≫ (δ Δ).app X ≫ p.obj.map act := by
  have hμ : p.obj.map (p.obj.map act) ≫ (μ p).app X =
      (μ p).app (p.obj.obj X) ≫ p.obj.map act := (μ p).naturality act
  have hη : act ≫ (η p).app X = (η p).app (p.obj.obj X) ≫ p.obj.map act := (η p).naturality act
  have hδ : p.obj.map act ≫ (δ Δ).app X = (δ Δ).app (p.obj.obj X) ≫ p.obj.map (p.obj.map act) :=
    (δ Δ).naturality act
  have hA : p.obj.map (p.obj.map act) ≫ p.obj.map act =
      p.obj.map ((μ p).app X) ≫ p.obj.map act := by
    rw [← Functor.map_comp, ← Functor.map_comp, hassoc]
  have hcod : ∀ {Z} (h : p.obj.obj (p.obj.obj X) ⟶ Z),
      p.obj.map ((δ Δ).app X) ≫ (μ p).app (p.obj.obj X) ≫ h =
        (μ p).app X ≫ (δ Δ).app X ≫ h := fun h => by
    rw [← Category.assoc, ← μ_δ_cod, Category.assoc]
  have hdom : ∀ {Z} (h : p.obj.obj (p.obj.obj X) ⟶ Z),
      (δ Δ).app (p.obj.obj X) ≫ p.obj.map ((μ p).app X) ≫ h =
        (μ p).app X ≫ (δ Δ).app X ≫ h := fun h => by
    rw [← Category.assoc, ← μ_δ_dom, Category.assoc]
  have hu₁ : ∀ {Z} (h : p.obj.obj X ⟶ Z), p.obj.map ((η p).app X) ≫ (μ p).app X ≫ h = h :=
    fun h => by rw [← Category.assoc, map_η_μ, Category.id_comp]
  have hu₂ : ∀ {Z} (h : p.obj.obj X ⟶ Z), (η p).app (p.obj.obj X) ≫ (μ p).app X ≫ h = h :=
    fun h => by rw [← Category.assoc, η_μ, Category.id_comp]
  calc _ = p.obj.map ((η p).app X) ≫ p.obj.map ((δ Δ).app X) ≫
        (p.obj.map (p.obj.map act) ≫ (μ p).app X) := by
          simp only [Functor.map_comp, Category.assoc]
    _ = (δ Δ).app X ≫ p.obj.map act := by rw [hμ, hcod, hu₁]
    _ = (η p).app (p.obj.obj X) ≫ (δ Δ).app (p.obj.obj X) ≫
        (p.obj.map (p.obj.map act) ≫ p.obj.map act) := by rw [hA, hdom, hu₂]
    _ = (act ≫ (η p).app X) ≫ (δ Δ).app X ≫ p.obj.map act := by
          rw [hη, Category.assoc, ← Category.assoc (p.obj.map act), hδ]
          simp only [Category.assoc]
    _ = _ := Category.assoc _ _ _

theorem sec_natural {X Y : a.carrier} (actX : p.obj.obj X ⟶ X) (actY : p.obj.obj Y ⟶ Y)
    (f : X ⟶ Y) (hf : p.obj.map f ≫ actY = actX ≫ f) :
    f ≫ (η p).app Y ≫ (δ Δ).app Y ≫ p.obj.map actY =
      ((η p).app X ≫ (δ Δ).app X ≫ p.obj.map actX) ≫ p.obj.map f := by
  have hη : f ≫ (η p).app Y = (η p).app X ≫ p.obj.map f := (η p).naturality f
  have hδ : p.obj.map f ≫ (δ Δ).app Y = (δ Δ).app X ≫ p.obj.map (p.obj.map f) :=
    (δ Δ).naturality f
  have hf' : p.obj.map actX ≫ p.obj.map f = p.obj.map (p.obj.map f) ≫ p.obj.map actY := by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  rw [← Category.assoc, hη, Category.assoc, ← Category.assoc (p.obj.map f), hδ]
  simp only [Category.assoc, hf']

theorem sec_act {X : a.carrier} (act : p.obj.obj X ⟶ X) (hunit : (η p).app X ≫ act = 𝟙 X)
    (hassoc : (μ p).app X ≫ act = p.obj.map act ≫ act) :
    ((η p).app X ≫ (δ Δ).app X ≫ p.obj.map act) ≫ act = 𝟙 X := by
  rw [Category.assoc, Category.assoc, ← hassoc, ← Category.assoc ((δ Δ).app X), δ_μ,
    Category.id_comp, hunit]

include Δ in
/-- The section of the counit as a natural transformation `𝟭 ⟶ F U` of algebras: at an algebra
`(A, a)` it is `η ≫ Δ ≫ p(a) : A ⟶ p A`. -/
def secNat : 𝟭 (Monad.Algebra (toMonad p)) ⟶ Monad.forget (toMonad p) ⋙ Monad.free (toMonad p)
    where
  app A := ⟨(η p).app A.A ≫ (δ Δ).app A.A ≫ p.obj.map A.a, sec_isHom Δ A.a A.assoc⟩
  naturality A B f := Monad.Algebra.Hom.ext (sec_natural Δ A.a B.a f.f f.h)

include Δ in
/-- The Eilenberg–Moore adjunction of a separable monad is separable. -/
theorem emAdj_isSeparable : (emAdj p).IsSeparable :=
  IsSplitEpi.mk' ⟨ObjectProperty.homMk (secNat Δ), hom_ext' fun A =>
    Monad.Algebra.Hom.ext (sec_act Δ A.a A.unit A.assoc)⟩

end Monad

/-- `Kar` is idempotent complete: its hom categories are, and every separable monad splits
separably through its Eilenberg–Moore category. -/
theorem isIdempotentComplete : IsIdempotentComplete KarCat where
  isIdempotentComplete_hom a b := inferInstanceAs (IsIdempotentComplete (a.carrier ⥤+ b.carrier))
  isSeparablySplit _ p _ h :=
    ⟨emObj p, freeHom p, forgetHom p, emSplitting p, emAdj_isSeparable h.some⟩

end KarCat

/-- The 2-category `Kar` of idempotent complete additive categories (additive functors, natural
transformations) is additive and idempotent complete: a zero object (modules over the zero ring),
direct sums (products) and separable splittings (Eilenberg–Moore categories). Its object `Vect_ℚ`
is nonzero. -/
theorem isAdditiveIdempotentComplete_kar : IsAdditiveIdempotentComplete KarCat :=
  { KarCat.hasFiniteDirectSums, KarCat.isIdempotentComplete with }

end Kar

end

end QT.Witnesses.CategoryTheory.Bicategory.Linear.Semisimple
