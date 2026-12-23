import Canon.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.CategoryTheory.Localization.Bifunctor

universe u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction

/-- `Vect = Vect_ℚ`. -/
abbrev VectQ : Type 1 := ModuleCat.{0} ℚ

section TensorAction

open AlgebraicGeometry AffineGroupScheme

/-- The constant family `R ↦ Vect_ℚ` (`QCoh_S ⊗ C` for `C = Vect_ℚ`, pullbacks the
identity), over `k = ℚ`. -/
abbrev vFamily : CommAlgCat.{0} ℚ ⥤ Cat.{0, 1} := (Functor.const _).obj (Cat.of VectQ)

/-- The trivial group `H = Spec ℚ` (`O(H) = ℚ`) acting trivially on `Vect_ℚ`. -/
def vAction : WeakAction ℚ ℚ vFamily where
  act _ := 𝟭 _
  baseChange _ := Iso.refl _
  unitIso _ := Iso.refl _
  assocIso _ := Iso.refl _
  baseChange_id _ _ := rfl
  baseChange_comp _ _ _ := rfl
  unit_natural _ _ := rfl
  assoc_natural _ _ := rfl
  unit_right _ _ := rfl
  unit_left _ _ := rfl
  pentagon _ _ := rfl

/-- `C^{w,H}` for the trivial action on `Vect_ℚ`. -/
abbrev WE : Type 1 := vAction.WeaklyEquivariant

/-- The cocycle condition forces the equivariant structure to be the identity. -/
theorem iso_hom_eq (X : WE) : X.iso.hom = 𝟙 X.obj := by
  have h : 𝟙 _ ≫ X.iso.hom ≫ 𝟙 _ = X.iso.hom ≫ 𝟙 _ ≫ X.iso.hom := X.cocycle
  simp only [Category.id_comp, Category.comp_id] at h
  have h' := congrArg (X.iso.inv ≫ ·) h
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id] at h'
  exact h'.symm

/-- Every morphism of `Vect_ℚ` is equivariant. -/
theorem hom_comm {X Y : WE} (g : X.obj ⟶ Y.obj) :
    (vAction.act (pt ℚ)).map g ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological ℚ ℚ vFamily (pt ℚ)).map g := by
  have hX := iso_hom_eq X
  have hY := iso_hom_eq Y
  change g ≫ Y.iso.hom = X.iso.hom ≫ g
  rw [hX, hY]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `oblv : C^{w,H} → Vect_ℚ`. -/
def weForget : WE ⥤ VectQ where
  obj X := X.obj
  map f := f.hom

/-- A vector space with the trivial equivariant structure. -/
def weOf (M : VectQ) : WE := ⟨M, Iso.refl _, rfl⟩

/-- A linear map as a morphism of `C^{w,H}`. -/
def weHom {X Y : WE} (g : weForget.obj X ⟶ weForget.obj Y) : X ⟶ Y := ⟨g, hom_comm g⟩

@[simp] theorem weForget_map_weHom {X Y : WE} (g : weForget.obj X ⟶ weForget.obj Y) :
    weForget.map (weHom g) = g := rfl

/-- Morphisms of `C^{w,H}` are determined by their underlying maps. -/
@[ext] theorem we_hom_ext {X Y : WE} {f g : X ⟶ Y} (h : weForget.map f = weForget.map g) :
    f = g :=
  WeakAction.WeaklyEquivariant.Hom.ext h

/-- Morphisms of `C^{w,H}` are the linear maps. -/
def homEquiv (X Y : WE) : (X ⟶ Y) ≃ (weForget.obj X ⟶ weForget.obj Y) where
  toFun f := weForget.map f
  invFun g := weHom g
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive structure on morphisms of `C^{w,H}`. -/
instance (X Y : WE) : AddCommGroup (X ⟶ Y) := (homEquiv X Y).addCommGroup

@[simp] theorem weForget_map_add {X Y : WE} (f g : X ⟶ Y) :
    weForget.map (f + g) = weForget.map f + weForget.map g := rfl

/-- `C^{w,H}` is preadditive. -/
instance : Preadditive WE where
  add_comp _ _ _ _ _ _ := by ext; simp [Preadditive.add_comp]
  comp_add _ _ _ _ _ _ := by ext; simp [Preadditive.comp_add]

/-- `Vect_ℚ → C^{w,H}`, the trivial equivariant structure. -/
def weIncl : VectQ ⥤ WE where
  obj := weOf
  map {M N} g := weHom (X := weOf M) (Y := weOf N) g

/-- `C^{w,H} ≃ Vect_ℚ` for the trivial group. -/
def weEquiv : WE ≌ VectQ where
  functor := weForget
  inverse := weIncl
  unitIso := NatIso.ofComponents
    (fun X => ⟨weHom (Y := weOf (weForget.obj X)) (𝟙 _),
      weHom (X := weOf (weForget.obj X)) (𝟙 _),
      we_hom_ext (Category.id_comp (𝟙 (weForget.obj X))),
      we_hom_ext (Category.id_comp (𝟙 (weForget.obj X)))⟩)
    (fun f => by ext; simp; rfl)
  counitIso := NatIso.ofComponents (fun M => Iso.refl _) (fun f => by
    simp only [Functor.comp_map, Iso.refl_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp X := by simp; rfl

instance : weForget.Additive := ⟨rfl⟩
instance : weForget.IsEquivalence := weEquiv.isEquivalence_functor

instance : Limits.HasFiniteProducts WE :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence weForget⟩

instance (J : Type) : Limits.HasColimitsOfShape (Discrete J) WE :=
  Adjunction.hasColimitsOfShape_of_equivalence weForget

/-- `C^{w,H}` is abelian, transported from `Vect_ℚ`. -/
instance : Abelian WE := abelianOfEquivalence weForget

/-- Every object of `C^{w,H} ≃ Vect_ℚ` is projective. -/
instance (X : WE) : Projective X := by
  rw [← weEquiv.map_projective_iff]
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ (weForget.obj X : Type))

/-- Every object of `C^{w,H} ≃ Vect_ℚ` is injective. -/
instance (X : WE) : Injective X := by
  rw [← weEquiv.map_injective_iff]
  have := Module.injective_of_isSemisimpleRing ℚ (weForget.obj X : Type)
  exact Module.injective_object_of_injective_module (R := ℚ) (M := (weForget.obj X : Type))

open Limits HomologicalComplex CochainComplex.HomComplex

section Split

variable {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ)

/-- In an acyclic complex, `X^q → Z^p` (`q + 1 = p`) is an epimorphism. -/
theorem epi_toCycles (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) : Epi (K.toCycles q p) := by
  obtain rfl : q = (ComplexShape.up ℤ).prev p := by simp; omega
  exact (hK p).epi_toCycles

variable [∀ X : C, Injective X]

/-- A retraction `X^p → Z^p` of the cycles. -/
def cycR (p : ℤ) : K.X p ⟶ K.cycles p := Injective.factorThru (𝟙 _) (K.iCycles p)

@[reassoc (attr := simp)]
theorem iCycles_cycR (p : ℤ) : K.iCycles p ≫ cycR K p = 𝟙 _ := Injective.comp_factorThru _ _

omit [∀ X : C, Injective X] in
/-- Cycles are killed by the next differential. -/
@[reassoc (attr := simp)]
theorem iCycles_toCycles (q p : ℤ) : K.iCycles q ≫ K.toCycles q p = 0 := by
  rw [← cancel_mono (K.iCycles p)]
  simp

variable [∀ X : C, Projective X]

/-- A section `Z^p → X^q` of `X^q → Z^p` for acyclic `K`. -/
def sec0 (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) : K.cycles p ⟶ K.X q :=
  haveI := epi_toCycles K hK q p h
  Projective.factorThru (𝟙 _) (K.toCycles q p)

omit [∀ X : C, Injective X] in
@[reassoc (attr := simp)]
theorem sec0_toCycles (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) :
    sec0 K hK q p h ≫ K.toCycles q p = 𝟙 _ := by
  have := epi_toCycles K hK q p h
  exact Projective.factorThru_comp _ _

/-- The section corrected to land in the complement `ker(cycR)` of the cycles. -/
def sec (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) : K.cycles p ⟶ K.X q :=
  sec0 K hK q p h ≫ (𝟙 _ - cycR K q ≫ K.iCycles q)

@[reassoc (attr := simp)]
theorem sec_toCycles (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) :
    sec K hK q p h ≫ K.toCycles q p = 𝟙 _ := by
  simp [sec, Preadditive.sub_comp]

/-- `X^q = Z^q ⊕ ker(cycR)`, the second summand mapping isomorphically to `Z^p`. -/
theorem toCycles_sec (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) :
    K.toCycles q p ≫ sec K hK q p h = 𝟙 _ - cycR K q ≫ K.iCycles q := by
  have ht : (𝟙 _ - K.toCycles q p ≫ sec0 K hK q p h) ≫ K.d q p = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← K.toCycles_i q p,
      sec0_toCycles_assoc, sub_self]
  have hl := K.liftCycles_i (𝟙 _ - K.toCycles q p ≫ sec0 K hK q p h) p (by simp; omega) ht
  have h0 : (𝟙 _ - K.toCycles q p ≫ sec0 K hK q p h) ≫ (𝟙 _ - cycR K q ≫ K.iCycles q) = 0 := by
    rw [← hl, Category.assoc, Preadditive.comp_sub, Category.comp_id, iCycles_cycR_assoc,
      sub_self, comp_zero]
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h0
  rw [sec, ← Category.assoc]
  exact h0.symm

/-- The contracting homotopy `h = sec ∘ cycR` of an acyclic complex. -/
def contraction (hK : K.Acyclic) : Homotopy (𝟙 K) 0 :=
  (Cochain.equivHomotopy _ _).symm
    ⟨Cochain.mk (fun p q hpq => cycR K p ≫ sec K hK q p (by omega)), by
      refine Cochain.ext _ _ (fun p q hpq => ?_)
      have e : p = q := by omega
      subst e
      rw [Cochain.add_v, δ_v (-1) 0 (by norm_num) _ p p hpq (p - 1) (p + 1) (by omega) rfl]
      simp only [Cochain.mk_v, Cochain.ofHom_v, HomologicalComplex.id_f, Int.negOnePow_zero,
        one_smul, HomologicalComplex.zero_f, add_zero, Category.assoc]
      rw [← K.toCycles_i (p - 1) p, sec_toCycles_assoc, ← K.toCycles_i p (p + 1),
        Category.assoc, iCycles_cycR_assoc, toCycles_sec]
      simp⟩

/-- Every complex is K-injective. -/
instance isKInjective : K.IsKInjective :=
  ⟨fun {L} f hL => ⟨(Homotopy.ofEq (Category.id_comp f).symm).trans
    (((contraction L hL).compRight f).trans (Homotopy.ofEq (zero_comp)))⟩⟩

/-- A quasi-isomorphism is a homotopy equivalence. -/
theorem exists_homotopyEquiv {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    ∃ e : HomotopyEquiv K L, e.hom = f :=
  (CochainComplex.IsKInjective.quasiIso_iff f).1 inferInstance

end Split

section Bifunctor

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Abelian D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F (.up ℤ)]

/-- A homotopy equivalence in the first variable induces one of total complexes. -/
def map₂HomotopyEquiv₁ {K₁ L₁ : CochainComplex C₁ ℤ} (e : HomotopyEquiv K₁ L₁)
    (K₂ : CochainComplex C₂ ℤ) :
    HomotopyEquiv ((F.map₂CochainComplex.obj K₁).obj K₂)
      ((F.map₂CochainComplex.obj L₁).obj K₂) where
  hom := (F.map₂CochainComplex.map e.hom).app K₂
  inv := (F.map₂CochainComplex.map e.inv).app K₂
  homotopyHomInvId :=
    (Homotopy.ofEq (by rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl)).trans
      ((mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 K₂) F _).trans
        (Homotopy.ofEq (show (F.map₂CochainComplex.map (𝟙 K₁)).app K₂ = 𝟙 _ by simp)))
  homotopyInvHomId :=
    (Homotopy.ofEq (by rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl)).trans
      ((mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 K₂) F _).trans
        (Homotopy.ofEq (show (F.map₂CochainComplex.map (𝟙 L₁)).app K₂ = 𝟙 _ by simp)))

/-- A homotopy equivalence in the second variable induces one of total complexes. -/
def map₂HomotopyEquiv₂ (K₁ : CochainComplex C₁ ℤ) {K₂ L₂ : CochainComplex C₂ ℤ}
    (e : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv ((F.map₂CochainComplex.obj K₁).obj K₂)
      ((F.map₂CochainComplex.obj K₁).obj L₂) where
  hom := (F.map₂CochainComplex.obj K₁).map e.hom
  inv := (F.map₂CochainComplex.obj K₁).map e.inv
  homotopyHomInvId := (Homotopy.ofEq (by rw [← Functor.map_comp]; rfl)).trans
    ((mapBifunctorMapHomotopy₂ (𝟙 K₁) e.homotopyHomInvId F _).trans
      (Homotopy.ofEq ((F.map₂CochainComplex.obj K₁).map_id K₂)))
  homotopyInvHomId := (Homotopy.ofEq (by rw [← Functor.map_comp]; rfl)).trans
    ((mapBifunctorMapHomotopy₂ (𝟙 K₁) e.homotopyInvHomId F _).trans
      (Homotopy.ofEq ((F.map₂CochainComplex.obj K₁).map_id L₂)))

end Bifunctor

section Semisimple

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Abelian D]

/-- Over `Vect`, the total complex preserves quasi-isomorphisms in the first
variable. -/
theorem quasiIso_map₂_map_app [Abelian C₁] [∀ X : C₁, Projective X] [∀ X : C₁, Injective X]
    [Preadditive C₂] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F (.up ℤ)]
    {K₁ L₁ : CochainComplex C₁ ℤ} (f : K₁ ⟶ L₁) [QuasiIso f] (K₂ : CochainComplex C₂ ℤ) :
    QuasiIso ((F.map₂CochainComplex.map f).app K₂) := by
  obtain ⟨e, rfl⟩ := exists_homotopyEquiv f
  exact inferInstanceAs (QuasiIso (map₂HomotopyEquiv₁ F e K₂).hom)

/-- Over `Vect`, the total complex preserves quasi-isomorphisms in the second
variable. -/
theorem quasiIso_map₂_obj_map [Preadditive C₁] [Abelian C₂] [∀ X : C₂, Projective X]
    [∀ X : C₂, Injective X] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F (.up ℤ)]
    (K₁ : CochainComplex C₁ ℤ) {K₂ L₂ : CochainComplex C₂ ℤ} (g : K₂ ⟶ L₂) [QuasiIso g] :
    QuasiIso ((F.map₂CochainComplex.obj K₁).map g) := by
  obtain ⟨e, rfl⟩ := exists_homotopyEquiv g
  exact inferInstanceAs (QuasiIso (map₂HomotopyEquiv₂ F K₁ e).hom)

end Semisimple

section Model

open WeakAction ZeroObject

/-- `oblv` of `C^{w,H} → Vect_ℚ`, seen in `F(pt)`, is additive. -/
instance : Preadditive (vFamily.obj (pt ℚ)) := inferInstanceAs (Preadditive VectQ)

instance : weIncl.Additive := ⟨rfl⟩

/-- `act : Rep(H) × C^{w,H} → C^{w,H}` for the trivial `H` and `C = Vect_ℚ`:
`V, X ↦ V ⊗ X`. -/
def weTensor : WE ⥤ WE ⥤ WE :=
  weForget ⋙ curriedTensor VectQ ⋙ (Functor.whiskeringLeft _ _ _).obj weForget ⋙
    (Functor.whiskeringRight _ _ _).obj weIncl

instance (V : WE) : (weTensor.obj V).Additive :=
  inferInstanceAs ((weForget ⋙ (curriedTensor VectQ).obj (weForget.obj V) ⋙ weIncl).Additive)

instance : weTensor.Additive :=
  ⟨fun {V W f g} => by
    refine NatTrans.ext (funext fun X => we_hom_ext ?_)
    rw [NatTrans.app_add]
    exact MonoidalPreadditive.add_whiskerRight (weForget.map f) (weForget.map g)⟩

/-- `C^{w,H}` has the countable coproducts the total complex needs. -/
instance (K L : CochainComplex WE ℤ) : HasMapBifunctor K L weTensor (.up ℤ) := inferInstance

theorem zero_hom_eq {X : WE} (f g : X ⟶ 0) : f = g := (isZero_zero WE).eq_of_tgt f g

instance zeroFunctorAdditive : ((Functor.const WE).obj (0 : WE)).Additive :=
  ⟨fun {_ _ _ _} => (isZero_zero WE).eq_of_src _ _⟩

/-- Two bifunctors into `C^{w,H}` with zero values are isomorphic. -/
def zeroBifunctorIso {C D : Type*} [Category C] [Category D] (G G' : C ⥤ D ⥤ WE)
    (hG : ∀ x y, IsZero ((G.obj x).obj y)) (hG' : ∀ x y, IsZero ((G'.obj x).obj y)) : G ≅ G' :=
  NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => (hG x y).iso (hG' x y))
    (fun _ => (hG' x _).eq_of_tgt _ _))
    (fun _ => NatTrans.ext (funext fun _ => (hG' _ _).eq_of_tgt _ _))

end Model

end TensorAction

end RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction
