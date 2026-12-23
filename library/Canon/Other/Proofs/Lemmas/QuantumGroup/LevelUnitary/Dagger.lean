import Canon.Other.Proofs.Category.NegligibleQuotient.Braided
import Canon.Other.Proofs.Lemmas.Category.Unitary.MonoidalDagger
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.FormObject

/-!
# The dagger of twisted hermitian forms

Every morphism of form objects has an adjoint, which is again a morphism of modules. The adjoint
is antilinear, involutive and monoidal, and coherence isomorphisms and braidings are unitary for
it. On a class of form objects closed under tensor products it descends to the quotient by
negligible morphisms if it preserves them, and is a monoidal dagger there.

## Main definitions

* `Canon.FinDimModule.FormObject.dagger`: the adjoint morphism.
* `Canon.FinDimModule.Formed`: a class of form objects inside the quotient by negligible
  morphisms.
* `Canon.FinDimModule.Formed.monoidalDagger`
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped TensorProduct

noncomputable section

namespace Canon.FinDimModule

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H] {P : ObjectProperty (FinDimModule ℂ H)}
  [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] {σ : H → H}

omit [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] in
theorem lin_smul {X Y : P.FullSubcategory} (z : ℂ) (f : X ⟶ Y) : lin (z • f) = z • lin f :=
  rfl

omit [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] in
theorem lin_add {X Y : P.FullSubcategory} (f g : X ⟶ Y) : lin (f + g) = lin f + lin g :=
  rfl

theorem flipPairing_map {V V' W W' A A' B B' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A']
    [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
    {G : V →ₗ⋆[ℂ] Module.Dual ℂ V'} {G' : A →ₗ⋆[ℂ] Module.Dual ℂ A'} {f : V →ₗ[ℂ] A}
    {f' : A' →ₗ[ℂ] V'} (hf : ∀ x a, G' (f x) a = G x (f' a))
    {K : W →ₗ⋆[ℂ] Module.Dual ℂ W'} {K' : B →ₗ⋆[ℂ] Module.Dual ℂ B'} {g : W →ₗ[ℂ] B}
    {g' : B' →ₗ[ℂ] W'} (hg : ∀ y b, K' (g y) b = K y (g' b))
    (a : V ⊗[ℂ] W) (c : B' ⊗[ℂ] A') :
    flipPairing G' K' (TensorProduct.map f g a) c =
      flipPairing G K a (TensorProduct.map g' f' c) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul x y =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul b a' => simp [flipPairing_tmul, hf, hg]

namespace FormObject

variable {A B C A' B' : FormObject P σ}

theorem form_ext_right (A : FormObject P σ) {a b : A.obj.obj}
    (h : ∀ x, A.form x a = A.form x b) : a = b :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    obtain ⟨x, rfl⟩ := A.surjective φ
    rw [map_sub, h, sub_self]

/-- The form as an equivalence with the dual space. -/
def formEquiv (A : FormObject P σ) : A.obj.obj ≃ₗ⋆[ℂ] Module.Dual ℂ A.obj.obj :=
  LinearEquiv.ofBijective A.form ⟨A.injective, A.surjective⟩

/-- The adjoint linear map of a morphism. -/
def adjointMap (f : A.obj ⟶ B.obj) : B.obj.obj →ₗ[ℂ] A.obj.obj :=
  lin (RibbonCategory.twist A.obj).inv ∘ₗ
    ((formEquiv A).symm.toLinearMap.comp ((lin f).dualMap.comp B.form) :
        B.obj.obj →ₗ[ℂ] A.obj.obj) ∘ₗ
      lin (RibbonCategory.twist B.obj).hom

theorem form_adjointMap (f : A.obj ⟶ B.obj) (x : A.obj.obj) (y : B.obj.obj) :
    A.form x (adjointMap f y) = B.form (lin f x) y := by
  show A.form x (lin (RibbonCategory.twist A.obj).inv ((formEquiv A).symm
    ((lin f).dualMap (B.form (lin (RibbonCategory.twist B.obj).hom y))))) = _
  rw [← A.conj_form]
  have e : ∀ φ, A.form ((formEquiv A).symm φ) = φ := (formEquiv A).apply_symm_apply
  rw [e, LinearMap.dualMap_apply, B.conj_form, lin_inv_lin_hom]

theorem adjointMap_comm (f : A.obj ⟶ B.obj) (u : H) :
    adjointMap f ∘ₗ B.obj.obj.action u = A.obj.obj.action u ∘ₗ adjointMap f :=
  LinearMap.ext fun y => A.form_ext_right fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, form_adjointMap, ← B.invariant,
      ← A.invariant, form_adjointMap, lin_comm]

/-- The adjoint of a morphism of form objects. -/
def dagger (f : A.obj ⟶ B.obj) : B.obj ⟶ A.obj :=
  ObjectProperty.homMk ⟨FGModuleCat.ofHom (adjointMap f), adjointMap_comm f⟩

theorem form_dagger (f : A.obj ⟶ B.obj) (x : A.obj.obj) (y : B.obj.obj) :
    A.form x (lin (dagger f) y) = B.form (lin f x) y :=
  form_adjointMap f x y

theorem dagger_eq {f : A.obj ⟶ B.obj} {g : B.obj ⟶ A.obj}
    (h : ∀ x y, A.form x (lin g y) = B.form (lin f x) y) : dagger f = g :=
  lin_injective <| LinearMap.ext fun y => A.form_ext_right fun x =>
    (form_dagger f x y).trans (h x y).symm

theorem dagger_dagger (f : A.obj ⟶ B.obj) : dagger (dagger f) = f :=
  dagger_eq fun y x => by
    have hn : lin (dagger f) (lin (RibbonCategory.twist B.obj).inv y) =
        lin (RibbonCategory.twist A.obj).inv (lin (dagger f) y) := by
      have e : (RibbonCategory.twist B.obj).inv ≫ dagger f =
          dagger f ≫ (RibbonCategory.twist A.obj).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, RibbonCategory.twist_naturality]
      exact LinearMap.congr_fun (congrArg lin e) y
    rw [← Complex.conj_conj (B.form y (lin f x)), B.conj_form, ← form_dagger, hn, ← A.conj_form,
      Complex.conj_conj]

theorem dagger_comp (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) :
    dagger (A := A) (B := C) (f ≫ g) = dagger g ≫ dagger f :=
  dagger_eq fun x z => (form_dagger f x _).trans (form_dagger g _ z)

theorem dagger_add (f g : A.obj ⟶ B.obj) : dagger (f + g) = dagger f + dagger g :=
  dagger_eq fun x y => by
    simp only [lin_add, LinearMap.add_apply, map_add, form_dagger]

theorem dagger_smul (z : ℂ) (f : A.obj ⟶ B.obj) : dagger (z • f) = conj z • dagger f :=
  dagger_eq fun x y => by
    simp only [lin_smul, LinearMap.smul_apply, map_smul, map_smulₛₗ, form_dagger]

/-- An isometric isomorphism has its inverse as adjoint. -/
theorem dagger_eq_inv (e : A.obj ≅ B.obj)
    (h : ∀ x x', B.form (lin e.hom x) (lin e.hom x') = A.form x x') : dagger e.hom = e.inv :=
  dagger_eq fun x y => by rw [← h, lin_hom_lin_inv]

variable (hσ : IsCoalgebraStar σ)

/-- The adjoint is monoidal. -/
theorem dagger_tensorHom (f : A.obj ⟶ B.obj) (g : A'.obj ⟶ B'.obj) :
    dagger (A := tensor hσ A A') (B := tensor hσ B B') (f ⊗ₘ g) = dagger f ⊗ₘ dagger g :=
  dagger_eq fun (a : A.obj.obj ⊗[ℂ] A'.obj.obj) (b : B.obj.obj ⊗[ℂ] B'.obj.obj) => by
    show flipPairing A.form A'.form a (braidMap A.obj A'.obj (lin (dagger f ⊗ₘ dagger g) b)) =
      flipPairing B.form B'.form (TensorProduct.map (lin f) (lin g) a) (braidMap B.obj B'.obj b)
    rw [flipPairing_map (fun x y => (form_dagger f x y).symm)
      (fun x y => (form_dagger g x y).symm)]
    exact congrArg (flipPairing A.form A'.form a) (LinearMap.congr_fun (congrArg lin
      (BraidedCategory.braiding_naturality (dagger f) (dagger g))) b)

/-- The associator is unitary. -/
theorem dagger_associator (A B C : FormObject P σ) :
    dagger (A := tensor hσ (tensor hσ A B) C) (B := tensor hσ A (tensor hσ B C))
      (α_ A.obj B.obj C.obj).hom = (α_ A.obj B.obj C.obj).inv :=
  dagger_eq_inv _ fun (a a' : (A.obj.obj ⊗[ℂ] B.obj.obj) ⊗[ℂ] C.obj.obj) => by
    let X := A.obj
    let Y := B.obj
    let Z := C.obj
    have hc : (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
        (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom := by
      simp only [BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← cancel_epi (α_ X Y Z).inv]
      simp only [Iso.inv_hom_id_assoc]
      exact BraidedCategory.yang_baxter X Y Z
    let b : (B.obj.obj ⊗[ℂ] C.obj.obj) ⊗[ℂ] A.obj.obj :=
      braidMap X (Y ⊗ Z) (TensorProduct.assoc ℂ _ _ _ a')
    have hL : ∀ x y, tensorForm B.form C.form (LinearMap.id (R := ℂ) x) y =
      flipPairing B.form C.form x (braidMap Y Z y) := fun _ _ => rfl
    have hR : ∀ x y, tensorForm A.form B.form (LinearMap.id (R := ℂ) x) y =
      flipPairing A.form B.form x (braidMap X Y y) := fun _ _ => rfl
    have h₁ := flipPairing_lTensor A.form hL (TensorProduct.assoc ℂ _ _ _ a) b
    have h₂ := flipPairing_rTensor C.form hR a (braidMap (X ⊗ Y) Z a')
    rw [LinearMap.lTensor_id] at h₁
    rw [LinearMap.rTensor_id] at h₂
    refine h₁.trans ((flipPairing_assoc _ _ _ a _).trans (Eq.trans ?_ h₂.symm))
    exact congrArg _ (LinearMap.congr_fun (congrArg lin hc) a')

/-- The left unitor is unitary. -/
theorem dagger_leftUnitor (A : FormObject P σ) :
    dagger (A := tensor hσ (unit P σ hσ) A) (B := A) (λ_ A.obj).hom = (λ_ A.obj).inv :=
  dagger_eq_inv _ fun (a a' : ℂ ⊗[ℂ] A.obj.obj) => by
    show A.form (TensorProduct.lid ℂ _ a) (TensorProduct.lid ℂ _ a') =
      flipPairing unitForm A.form a (lin (β_ (𝟙_ P.FullSubcategory) A.obj).hom a')
    rw [show lin (β_ (𝟙_ P.FullSubcategory) A.obj).hom = lin ((λ_ A.obj).hom ≫ (ρ_ A.obj).inv)
      from congrArg lin (braiding_tensorUnit_left A.obj)]
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul r x =>
      induction a' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul s y =>
        show A.form (r • x) (s • y) = flipPairing unitForm A.form (r ⊗ₜ x) ((s • y) ⊗ₜ (1 : ℂ))
        simp [flipPairing_tmul, unitForm_apply]
        ring

/-- The right unitor is unitary. -/
theorem dagger_rightUnitor (A : FormObject P σ) :
    dagger (A := tensor hσ A (unit P σ hσ)) (B := A) (ρ_ A.obj).hom = (ρ_ A.obj).inv :=
  dagger_eq_inv _ fun (a a' : A.obj.obj ⊗[ℂ] ℂ) => by
    show A.form (TensorProduct.rid ℂ _ a) (TensorProduct.rid ℂ _ a') =
      flipPairing A.form unitForm a (lin (β_ A.obj (𝟙_ P.FullSubcategory)).hom a')
    rw [show lin (β_ A.obj (𝟙_ P.FullSubcategory)).hom = lin ((ρ_ A.obj).hom ≫ (λ_ A.obj).inv)
      from congrArg lin (braiding_tensorUnit_right A.obj)]
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul x r =>
      induction a' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul y s =>
        erw [lin_rightUnitor_leftUnitor_inv]
        show A.form (r • x) (s • y) = flipPairing A.form unitForm (x ⊗ₜ r) (s ⊗ₜ y)
        simp [flipPairing_tmul, unitForm_apply]
        ring

/-- The braiding is unitary. -/
theorem dagger_braiding (A B : FormObject P σ) :
    dagger (A := tensor hσ A B) (B := tensor hσ B A) (β_ A.obj B.obj).hom =
      (β_ A.obj B.obj).inv :=
  dagger_eq_inv _ fun (a a' : A.obj.obj ⊗[ℂ] B.obj.obj) => by
    show flipPairing B.form A.form (braidMap A.obj B.obj a)
      (braidMap B.obj A.obj (braidMap A.obj B.obj a')) = _
    rw [B.unitary A.obj A.form A.invariant]
    exact congrArg _ (lin_inv_lin_hom (β_ B.obj A.obj) _)

end FormObject

/-- A class of form objects containing the unit and closed under tensor products. -/
class IsTensorClosed (Q : FormObject P σ → Prop) : Prop where
  coalgebraStar : IsCoalgebraStar σ
  unit_mem : Q (FormObject.unit P σ coalgebraStar)
  tensor_mem : ∀ A B, Q A → Q B → Q (FormObject.tensor coalgebraStar A B)

section Formed

variable (Q : FormObject P σ → Prop)

/-- The form objects of a class, with the morphisms of the quotient by negligible morphisms. -/
abbrev Formed : Type _ :=
  InducedCategory (NegligibleQuotient P.FullSubcategory) fun A : Subtype Q =>
    (NegligibleQuotient.functor P.FullSubcategory).obj A.1.obj

namespace Formed

variable {Q}

/-- The forgetful functor to the quotient by negligible morphisms. -/
abbrev forget : Formed Q ⥤ NegligibleQuotient P.FullSubcategory :=
  inducedFunctor _

/-- The class of a morphism of modules. -/
def ofHom {A B : Formed Q} (f : A.1.obj ⟶ B.1.obj) : A ⟶ B :=
  InducedCategory.homMk ((NegligibleQuotient.functor P.FullSubcategory).map f)

theorem ofHom_surjective (A B : Formed Q) : Function.Surjective (ofHom (A := A) (B := B)) :=
  fun f => by
    obtain ⟨g, hg⟩ := (NegligibleQuotient.functor P.FullSubcategory).map_surjective f.hom
    exact ⟨g, InducedCategory.hom_ext hg⟩

theorem ofHom_eq_ofHom_iff {A B : Formed Q} (f g : A.1.obj ⟶ B.1.obj) :
    ofHom f = ofHom g ↔ IsNegligible (f - g) :=
  ⟨fun h => (NegligibleQuotient.map_eq_map_iff f g).1
      (congrArg (fun u : A ⟶ B => u.hom) h),
    fun h => InducedCategory.hom_ext ((NegligibleQuotient.map_eq_map_iff f g).2 h)⟩

variable [hQ : IsTensorClosed Q]

instance : MonoidalCategoryStruct (Formed Q) where
  tensorObj A B := ⟨FormObject.tensor hQ.coalgebraStar A.1 B.1, hQ.tensor_mem _ _ A.2 B.2⟩
  whiskerLeft A _ _ f := InducedCategory.homMk (forget.obj A ◁ f.hom)
  whiskerRight f B := InducedCategory.homMk (f.hom ▷ forget.obj B)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨FormObject.unit P σ hQ.coalgebraStar, hQ.unit_mem⟩
  associator A B C := InducedCategory.isoMk (α_ (forget.obj A) (forget.obj B) (forget.obj C))
  leftUnitor A := InducedCategory.isoMk (λ_ (forget.obj A))
  rightUnitor A := InducedCategory.isoMk (ρ_ (forget.obj A))

/-- The data by which the forgetful functor induces the monoidal structure. -/
def inducingData : Monoidal.InducingFunctorData (forget (Q := Q)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  associator_eq X Y Z := by
    show (α_ (forget.obj X) (forget.obj Y) (forget.obj Z)).hom =
      (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ (forget.obj X) (forget.obj Y) (forget.obj Z)).hom ≫
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq X := by
    show (λ_ (forget.obj X)).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ (forget.obj X)).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq X := by
    show (ρ_ (forget.obj X)).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ (forget.obj X)).hom
    simp only [id_tensorHom_id, Category.id_comp]

instance : MonoidalCategory (Formed Q) :=
  Monoidal.induced forget inducingData

instance : BraidedCategory (Formed Q) where
  braiding A B := InducedCategory.isoMk (β_ (forget.obj A) (forget.obj B))
  braiding_naturality_right _ _ _ _ :=
    InducedCategory.hom_ext (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ :=
    InducedCategory.hom_ext (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := InducedCategory.hom_ext (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := InducedCategory.hom_ext (BraidedCategory.hexagon_reverse _ _ _)

instance : MonoidalPreadditive (Formed Q) where
  whiskerLeft_zero := InducedCategory.hom_ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := InducedCategory.hom_ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := InducedCategory.hom_ext (MonoidalPreadditive.whiskerLeft_add ..)
  add_whiskerRight _ _ := InducedCategory.hom_ext (MonoidalPreadditive.add_whiskerRight ..)

instance : MonoidalLinear ℂ (Formed Q) where
  whiskerLeft_smul _ _ _ _ _ := InducedCategory.hom_ext (MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := InducedCategory.hom_ext (MonoidalLinear.smul_whiskerRight _ _ _)

theorem ofHom_tensorHom {A B A' B' : Formed Q} (f : A.1.obj ⟶ B.1.obj)
    (g : A'.1.obj ⟶ B'.1.obj) :
    ofHom (A := A ⊗ A') (B := B ⊗ B') (f ⊗ₘ g) = ofHom f ⊗ₘ ofHom g :=
  InducedCategory.hom_ext
    (congrArg (NegligibleQuotient.functor P.FullSubcategory).map
      (MonoidalCategory.tensorHom_def f g))

theorem associator_hom_eq (A B C : Formed Q) :
    (α_ A B C).hom = ofHom (A := (A ⊗ B) ⊗ C) (B := A ⊗ B ⊗ C)
      (α_ A.1.obj B.1.obj C.1.obj).hom :=
  InducedCategory.hom_ext rfl

theorem associator_inv_eq (A B C : Formed Q) :
    (α_ A B C).inv = ofHom (A := A ⊗ B ⊗ C) (B := (A ⊗ B) ⊗ C)
      (α_ A.1.obj B.1.obj C.1.obj).inv :=
  InducedCategory.hom_ext rfl

theorem leftUnitor_hom_eq (A : Formed Q) :
    (λ_ A).hom = ofHom (A := 𝟙_ (Formed Q) ⊗ A) (B := A) (λ_ A.1.obj).hom :=
  InducedCategory.hom_ext rfl

theorem leftUnitor_inv_eq (A : Formed Q) :
    (λ_ A).inv = ofHom (A := A) (B := 𝟙_ (Formed Q) ⊗ A) (λ_ A.1.obj).inv :=
  InducedCategory.hom_ext rfl

theorem rightUnitor_hom_eq (A : Formed Q) :
    (ρ_ A).hom = ofHom (A := A ⊗ 𝟙_ (Formed Q)) (B := A) (ρ_ A.1.obj).hom :=
  InducedCategory.hom_ext rfl

theorem rightUnitor_inv_eq (A : Formed Q) :
    (ρ_ A).inv = ofHom (A := A) (B := A ⊗ 𝟙_ (Formed Q)) (ρ_ A.1.obj).inv :=
  InducedCategory.hom_ext rfl

variable (hneg : ∀ {A B : Formed Q} (f : A.1.obj ⟶ B.1.obj),
  IsNegligible f → IsNegligible (FormObject.dagger f))

/-- The adjoint of a class of morphisms. -/
def dagger {A B : Formed Q} (f : A ⟶ B) : B ⟶ A :=
  ofHom (FormObject.dagger (Function.surjInv (ofHom_surjective A B) f))

omit hQ in
include hneg in
theorem dagger_ofHom {A B : Formed Q} (f : A.1.obj ⟶ B.1.obj) :
    dagger (ofHom f) = ofHom (FormObject.dagger f) := by
  refine (ofHom_eq_ofHom_iff _ _).2 ?_
  have h := hneg _ ((ofHom_eq_ofHom_iff _ _).1
    (Function.surjInv_eq (ofHom_surjective A B) (ofHom f)))
  rw [sub_eq_add_neg, FormObject.dagger_add] at h
  rw [sub_eq_add_neg]
  convert h using 2
  rw [← neg_one_smul ℂ f, FormObject.dagger_smul, map_neg, map_one, neg_one_smul]

include hneg in
/-- The adjoint is a monoidal dagger if it preserves negligible morphisms. -/
def monoidalDagger : MonoidalDagger (Formed Q) where
  dagger f := dagger f
  dagger_comp {A B C} f g := by
    obtain ⟨f, rfl⟩ := ofHom_surjective A B f
    obtain ⟨g, rfl⟩ := ofHom_surjective B C g
    rw [show ofHom f ≫ ofHom g = ofHom (f ≫ g) from InducedCategory.hom_ext
      ((NegligibleQuotient.functor P.FullSubcategory).map_comp f g).symm, dagger_ofHom hneg,
      dagger_ofHom hneg, dagger_ofHom hneg, FormObject.dagger_comp]
    exact InducedCategory.hom_ext ((NegligibleQuotient.functor P.FullSubcategory).map_comp _ _)
  dagger_dagger {A B} f := by
    obtain ⟨f, rfl⟩ := ofHom_surjective A B f
    rw [dagger_ofHom hneg, dagger_ofHom hneg, FormObject.dagger_dagger]
  dagger_add {A B} f g := by
    obtain ⟨f, rfl⟩ := ofHom_surjective A B f
    obtain ⟨g, rfl⟩ := ofHom_surjective A B g
    rw [show ofHom f + ofHom g = ofHom (f + g) from rfl, dagger_ofHom hneg, dagger_ofHom hneg,
      dagger_ofHom hneg, FormObject.dagger_add]
    rfl
  dagger_smul {A B} z f := by
    obtain ⟨f, rfl⟩ := ofHom_surjective A B f
    rw [show z • ofHom f = ofHom (z • f) from rfl, dagger_ofHom hneg, dagger_ofHom hneg,
      FormObject.dagger_smul]
    rfl
  dagger_tensorHom {A B A' B'} f g := by
    obtain ⟨f, rfl⟩ := ofHom_surjective A B f
    obtain ⟨g, rfl⟩ := ofHom_surjective A' B' g
    rw [dagger_ofHom hneg f, dagger_ofHom hneg g, ← ofHom_tensorHom, ← ofHom_tensorHom]
    exact (dagger_ofHom hneg _).trans <|
      congrArg ofHom (FormObject.dagger_tensorHom hQ.coalgebraStar f g)
  dagger_associator A B C := by
    rw [associator_hom_eq, associator_inv_eq]
    exact (dagger_ofHom hneg _).trans <|
      congrArg ofHom (FormObject.dagger_associator hQ.coalgebraStar A.1 B.1 C.1)
  dagger_leftUnitor A := by
    rw [leftUnitor_hom_eq, leftUnitor_inv_eq]
    exact (dagger_ofHom hneg _).trans <|
      congrArg ofHom (FormObject.dagger_leftUnitor hQ.coalgebraStar A.1)
  dagger_rightUnitor A := by
    rw [rightUnitor_hom_eq, rightUnitor_inv_eq]
    exact (dagger_ofHom hneg _).trans <|
      congrArg ofHom (FormObject.dagger_rightUnitor hQ.coalgebraStar A.1)

end Formed

end Formed

end Canon.FinDimModule

end
