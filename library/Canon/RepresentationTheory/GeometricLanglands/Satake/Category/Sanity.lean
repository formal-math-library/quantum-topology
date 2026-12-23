import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel.Sanity
import Canon.ClassicalLanglands.LoopQuotient
import Canon.RepresentationTheory.GeometricLanglands.Satake.Category
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

section SatakeCategoryTests

universe w u v u₂ v₂

open CategoryTheory Limits Triangulated MonoidalCategory

namespace AlgebraicGroup

attribute [local instance] heckeAction

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A] (ξ : A)

/-- Degenerate case: the trivial modification `g = 1` is fixed by `sw`.
Catalogue: nt-con-swap-involution-sw-on-hck-i-g-and-its-effect-on-sat-i-g. -/
theorem heckeSwap_obj_one :
    (heckeSwap G ξ).obj (ActionCategory.objEquiv _ _ 1) = ActionCategory.objEquiv _ _ 1 :=
  congrArg (ActionCategory.objEquiv _ _) inv_one

/-- `sw` is an involution on objects: `sw (sw x) = x`.
Catalogue: nt-con-swap-involution-sw-on-hck-i-g-and-its-effect-on-sat-i-g. -/
theorem heckeSwap_obj_obj (x : LocalHeckeStackDiv G ξ) :
    (heckeSwap G ξ).obj ((heckeSwap G ξ).obj x) = x := by
  change ActionCategory.objEquiv _ _ x.back⁻¹⁻¹ = x
  rw [inv_inv]
  rfl

/-- `eqToHom` in an action groupoid is labelled by `1`. -/
theorem actionCategory_eqToHom_val {M X : Type*} [Group M] [MulAction M X]
    {p q : ActionCategory M X} (h : p = q) : (eqToHom h).val = 1 := by
  subst h
  rfl

/-- `sw` is an involution: `sw ∘ sw = 1` as a functor of `Hck_{G,Div^d}` at `S`.
Catalogue: nt-con-swap-involution-sw-on-hck-i-g-and-its-effect-on-sat-i-g. -/
theorem heckeSwap_comp_heckeSwap : heckeSwap G ξ ⋙ heckeSwap G ξ = 𝟭 _ :=
  CategoryTheory.Functor.ext (heckeSwap_obj_obj G ξ) fun x y m => Subtype.ext (by
    rw [ActionCategory.comp_val, ActionCategory.comp_val, actionCategory_eqToHom_val,
      actionCategory_eqToHom_val]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map, one_mul, mul_one]
    rfl)

/-- The fixed points of `sw` are the modifications `g` with `g² = 1`.
Catalogue: nt-con-swap-involution-sw-on-hck-i-g-and-its-effect-on-sat-i-g. -/
theorem heckeSwap_obj_eq_self_iff (x : LocalHeckeStackDiv G ξ) :
    (heckeSwap G ξ).obj x = x ↔ x.back * x.back = 1 := by
  rw [← inv_eq_iff_mul_eq_one]
  constructor
  · intro h
    exact congrArg ActionCategory.back h
  · intro h
    change ActionCategory.objEquiv _ _ x.back⁻¹ = x
    rw [h]
    exact ActionCategory.back_coe x

end AlgebraicGroup

namespace ComplementaryLemmas

/-- A map whose points have the property `P` is a map to the full sub-prestack on `P`. -/
def fullSubprestackLift {C : Type u} [Category.{v} C] {X Z : Cᵒᵖ ⥤ Cat.{v, v}}
    (P : ∀ T, ObjectProperty (X.obj T))
    (hP : ∀ ⦃T T' : Cᵒᵖ⦄ (h : T ⟶ T') (x : X.obj T), P T x → P T' ((X.map h).toFunctor.obj x))
    (t : Z ⟶ X) (ht : ∀ T z, P T ((t.app T).toFunctor.obj z)) : Z ⟶ fullSubprestack X P hP where
  app T := ((P T).lift (t.app T).toFunctor (ht T)).toCatHom
  naturality _ _ h :=
    Cat.Hom.ext (functor_ext_of_comp_ι (congrArg Cat.Hom.toFunctor (t.naturality h)))

end ComplementaryLemmas

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
  {sm : CohomologicalSmoothness C}

/-- The constant coefficient system `D X = 𝒟`, every functor the identity. -/
def constSheafTheory (𝒟 : Type u₂) [Category.{v₂} 𝒟] : P.SheafTheory sm fun _ => 𝒟 where
  pullback _ := 𝟭 𝒟
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := Iso.refl _
  pushforward _ := 𝟭 𝒟
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 𝒟
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 𝒟)
  supportedIso _ := Iso.refl _
  supported_map _ := by
    ext
    simp only [Functor.const_obj_obj, Functor.id_obj, Functor.const_obj_map, Iso.refl_hom,
      Adjunction.id_counit, Category.comp_id, NatTrans.id_app]
  shriek _ _ := 𝟭 𝒟
  shriekComp _ _ _ _ _ _ _ := Iso.refl _

variable {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

/-- `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`, right adjoints of `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
def pushforwardComp (T : P.SheafTheory sm D) {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y)
    (g : Y ⟶ Z) : T.pushforward (f ≫ g) ≅ T.pushforward f ⋙ T.pushforward g :=
  ((T.adj (f ≫ g)).ofNatIsoLeft (T.pullbackComp f g)).rightAdjointUniq ((T.adj g).comp (T.adj f))

namespace RelativeLocalHeckeStack

section Convolution

variable {N : Type*} {dom : Set N}

variable [∀ X, MonoidalCategory (D X)] (T : P.SheafTheory sm D)
  (hΛ : ∀ {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y), (T.pullback f).obj (𝟙_ (D Y)) ≅ 𝟙_ (D X))
include hΛ

omit hΛ

end Convolution

end RelativeLocalHeckeStack

variable (T : P.SheafTheory sm D) [∀ X, MonoidalCategory (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (std : ∀ X, TStructure (D X)) {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
  {R : RootPairing ι ℤ M N} (b : R.Base)

end AlgebraicGeometry.Perfectoid.PerfdData

namespace ComplementaryLemmas.GroupHecke

noncomputable section LoopGroup

open Opposite CategoryTheory.Functor Limits.CategoricalPullback
open AlgebraicGeometry.Perfectoid.PerfdData.FiberProductModel (isosCatIdNat_isosCatEnds
  fiberProductLiftOfIso_fst fiberProductLiftOfIso_snd fiberProductLiftOfIso_iso)

variable {C : Type u} [Category.{0} C]

/-- The point. -/
abbrev pointPrestack (C : Type u) [Category.{0} C] : Cᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- The map to the point. -/
def toPoint (X : Cᵒᵖ ⥤ Cat.{0, 0}) : X ⟶ pointPrestack C where
  app T := (Functor.star (X.obj T)).toCatHom

theorem toPoint_ext {X : Cᵒᵖ ⥤ Cat.{0, 0}} (f g : X ⟶ pointPrestack C) : f = g :=
  NatTrans.ext (funext fun _ => Cat.Hom.ext (Functor.punit_ext' _ _))

/-- A functor from the point is determined by its object. -/
theorem functor_punit_ext {𝒞 : Type*} [Category 𝒞] {F G : Discrete PUnit.{1} ⥤ 𝒞}
    (h : F.obj ⟨⟨⟩⟩ = G.obj ⟨⟨⟩⟩) : F = G :=
  CategoryTheory.Functor.ext (fun _ => h) fun X Y f => by
    obtain ⟨⟨⟩⟩ := X
    obtain ⟨⟨⟩⟩ := Y
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- The trivial torsors under a presheaf of groups `L`, as a prestack. -/
abbrev trivialTorsors (L : Cᵒᵖ ⥤ GrpCat.{0}) : Cᵒᵖ ⥤ Cat.{0, 0} :=
  L ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat

variable {P L : Cᵒᵖ ⥤ GrpCat.{0}} (ι : P ⟶ L)

/-- The map of trivial torsors along `P → L`. -/
abbrev extendTorsors : trivialTorsors P ⟶ trivialTorsors L :=
  Functor.whiskerRight ι _

variable (P) in
/-- The trivial torsor. -/
def trivialTorsor : pointPrestack C ⟶ trivialTorsors P where
  app T := (Functor.fromPUnit (SingleObj.star (P.obj T))).toCatHom
  naturality _ _ _ := Cat.Hom.ext (functor_punit_ext rfl)

/-- The automorphism `g⁻¹` of the trivial torsor. -/
def inverseIso {M : Type} [Group M] (g : M) : SingleObj.star M ≅ SingleObj.star M where
  hom := SingleObj.toEnd M g⁻¹
  inv := SingleObj.toEnd M g
  hom_inv_id := mul_inv_cancel g
  inv_hom_id := inv_mul_cancel g

/-- The automorphism `g⁻¹` of the trivial torsor, for an element `g` of `L`. -/
def elementIso (g : (L ⋙ forget GrpCat).sections) :
    pointPrestack C ⟶ (trivialTorsors L).isosCat where
  app T := (Functor.fromPUnit (⟨SingleObj.star _, SingleObj.star _,
    inverseIso (M := L.obj T) (g.1 T)⟩ :
      (𝟭 (SingleObj (L.obj T))) ⊡ (𝟭 (SingleObj (L.obj T))))).toCatHom
  naturality T T' f := Cat.Hom.ext (functor_punit_ext (congrArg (CategoricalPullback.mk _ _)
    (Iso.ext ((congrArg (fun x : L.obj T' => x⁻¹) (g.2 f)).symm.trans
      (map_inv (L.map f).hom (g.1 T)).symm))))

theorem elementIso_ends (g : (L ⋙ forget GrpCat).sections) :
    elementIso g ≫ (trivialTorsors L).isosCatEnds =
      prod.lift (trivialTorsor P ≫ extendTorsors ι) (trivialTorsor P ≫ extendTorsors ι) := by
  apply prod.hom_ext <;>
  · simp only [isosCatEnds, Category.assoc, prod.lift_fst, prod.lift_snd]
    exact NatTrans.ext (funext fun _ => Cat.Hom.ext (functor_punit_ext rfl))

/-- The point of `L⁺\L/L⁺` given by an element `g` of `L`. -/
def element (g : (L ⋙ forget GrpCat).sections) :
    pointPrestack C ⟶ fiberProduct (extendTorsors ι) (extendTorsors ι) :=
  fiberProductLiftOfIso _ _ (trivialTorsor P) (trivialTorsor P) (elementIso g) (elementIso_ends ι g)

/-- The point `(g₁, g₂)` of `L⁺\L ×^{L⁺} L/L⁺`. -/
def elementPair (g₁ g₂ : (L ⋙ forget GrpCat).sections) :
    pointPrestack C ⟶ fiberProduct (fiberProductSnd (extendTorsors ι) (extendTorsors ι))
      (fiberProductFst (extendTorsors ι) (extendTorsors ι)) :=
  fiberProductLiftOfIso _ _ (element ι g₁) (element ι g₂)
    (trivialTorsor P ≫ isosCatIdNat (trivialTorsors P)) (by
      rw [Category.assoc, isosCatIdNat_isosCatEnds, element, element, fiberProductLiftOfIso_snd,
        fiberProductLiftOfIso_fst, prod.comp_lift, Category.comp_id])

/-- The automorphism of the trivial torsor in a point of `(trivialTorsors L).isosCat`. -/
abbrev isoValue {T : Cᵒᵖ} (y : (trivialTorsors L).isosCat.obj T) : L.obj T :=
  (CategoricalPullback.iso (F := 𝟭 (SingleObj (L.obj T))) (G := 𝟭 (SingleObj (L.obj T))) y).hom

theorem toIsos_ext {a b : pointPrestack C ⟶ (trivialTorsors L).isosCat}
    (h : ∀ T, isoValue ((a.app T).toFunctor.obj ⟨⟨⟩⟩) =
      isoValue ((b.app T).toFunctor.obj ⟨⟨⟩⟩)) : a = b :=
  NatTrans.ext (funext fun T => Cat.Hom.ext (functor_punit_ext
    (congrArg (CategoricalPullback.mk _ _) (Iso.ext (h T)))))

end LoopGroup

noncomputable section AffineLine

open Opposite

/-- The affine space `𝔸ᴵ` over the affine schemes, as a prestack. -/
def affineSpacePrestack (I : Type) : (CommRingCat.{0}ᵒᵖ)ᵒᵖ ⥤ Cat.{0, 0} where
  obj T := Cat.of (Discrete (I → T.unop.unop))
  map f := (Discrete.functor fun x => ⟨fun i => f.unop.unop.hom (x i)⟩).toCatHom
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (α := ULift (PLift _)) _ _)
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (α := ULift (PLift _)) _ _)

/-- The `i`-th coordinate of `𝔸ᴵ`. -/
def affineCoordinate {I : Type} (i : I) : affineSpacePrestack I ⟶ affineSpacePrestack PUnit where
  app _ := (Discrete.functor fun x => ⟨fun _ => x i⟩).toCatHom
  naturality _ _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (α := ULift (PLift _)) _ _)

/-- For `X = 𝔸¹` over the affine schemes, a point `(xᵢ)` of `𝔸ᴵ(R)` is off the partial diagonals iff
`xᵢ - xⱼ` is invertible for `i`, `j` in different blocks. -/
theorem offDiagonalPoints_affineCoordinate_iff {I κ : Type} (c : I → κ) (R : CommRingCat.{0})
    (x : I → R) :
    offDiagonalPoints affineCoordinate c (op (op R)) ⟨x⟩ ↔
      ∀ i j, c i ≠ c j → IsUnit (x i - x j) := by
  refine forall₃_congr fun i j _ => ⟨fun h => ?_, fun h T' g => ?_⟩
  · obtain ⟨h0⟩ := h (T' := op (op (CommRingCat.of (R ⧸ Ideal.span {x i - x j}))))
      (CommRingCat.ofHom (Ideal.Quotient.mk _)).op.op
      ⟨Discrete.eqToIso (funext fun _ => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _))⟩
    have := CommRingCat.subsingleton_of_isTerminal (terminalUnopOfInitial h0)
    exact Ideal.span_singleton_eq_top.1 (Ideal.Quotient.subsingleton_iff.1 this)
  · rintro ⟨e⟩
    have e' : g.unop.unop.hom (x i) = g.unop.unop.hom (x j) :=
      congrFun (Discrete.eq_of_hom e.hom) ⟨⟩
    have h0 := h.map g.unop.unop.hom
    rw [map_sub, e', sub_self] at h0
    have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h0)
    exact ⟨initialOpOfTerminal (IsTerminal.ofUniqueHom (fun _ => CommRingCat.ofHom
      { toFun _ := 0, map_one' := Subsingleton.elim _ _, map_mul' _ _ := Subsingleton.elim _ _,
        map_zero' := rfl, map_add' _ _ := Subsingleton.elim _ _ })
      fun _ _ => CommRingCat.hom_ext (RingHom.ext fun _ => Subsingleton.elim _ _))⟩

end AffineLine

end ComplementaryLemmas.GroupHecke

end SatakeCategoryTests
