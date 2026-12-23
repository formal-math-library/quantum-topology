import Canon.TensorCat.ProdTwist
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Deligne.Sanity
import Canon.TensorCat.RestrictTwist
import Canon.Lemmas.TensorCat.CoboundaryTwist
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecTensor
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tests for the twist of a product of categories with twists

* Graded vector spaces.  For abelian 3-cocycles `(ω, c)` on `G` and `(ω', c')` on `H` the
  external product functor exhibits `Vec_{G × H}` as the Deligne product of `Vec_G` and
  `Vec_H`.  The ribbon twist of `Vec_{G × H}`, the scalar `c(g, g) c'(h, h)` in degree
  `(g, h)`, is the product of the ribbon twists of the factors; the automorphism of a
  character `Ξ` of `G × H` is the product of those of characters `χ` and `χ'` exactly when
  `Ξ (g, h) = χ g * χ' h`; so the ribbon twist of `Vec_{G × H}` multiplied by a character is
  the product of the ribbon twists only for the trivial character.  Over a field, every
  product of the ribbon twists has the scalar `c(g, g) c'(h, h)` on the line of degree
  `(g, h)`.  For two copies of super vector spaces the product twist is `1` on the product of
  the two fermions and `-1` on the product of a fermion and the unit.  For finite groups over
  an algebraically closed field the factors and the product are pre-modular and the Gauss sums
  multiply; for two copies of the semion category the Gauss sum `τ⁺` of the product is
  `(1 + ξ) ^ 2 = 2 ξ`.
* Vector spaces.  Finite-dimensional vector spaces are their own Deligne square by the tensor
  product, and the scalar `c` is the product of the scalars `a` and `b` exactly when
  `c = a * b`; the same holds on every Deligne product.
* On a Deligne product every pair of twists has exactly one product twist, and its component
  at a direct sum of objects `T (X i, Y i)` is the direct sum of the morphisms
  `T (θ_{X i}, θ'_{Y i})`.
* The product of twists (balancing transformations) is a twist, the product of ribbon
  structures is a ribbon structure, the Deligne product of pre-modular categories with the
  product twist is pre-modular, and its twist scalars, Gauss sums and dimension are the
  products of those of the factors.
* Along the tensor product functor on two full subcategories of a braided category, a twist
  is the product of its restrictions exactly when the two subcategories centralize each other.
* Formal properties: identities, composites, inverses, exchange of the variables, functors of
  one variable, composition with functors that preserve twists.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w v v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

/-! ### Formal properties, for any functor of two variables -/

section Formal

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {T : C × D ⥤ E}
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- The product of the identity twists is the identity twist. -/
theorem isProdTwist_refl (T : C × D ⥤ E) :
    IsProdTwist T (Iso.refl (𝟭 C)) (Iso.refl (𝟭 D)) (Iso.refl (𝟭 E)) :=
  fun X Y => (T.map_id (X, Y)).symm

/-- The product of composites is the composite of the products. -/
theorem IsProdTwist.trans {φ : 𝟭 C ≅ 𝟭 C} {φ' : 𝟭 D ≅ 𝟭 D} {φE : 𝟭 E ≅ 𝟭 E}
    (h : IsProdTwist T θ θ' θE) (h' : IsProdTwist T φ φ' φE) :
    IsProdTwist T (θ ≪≫ φ) (θ' ≪≫ φ') (θE ≪≫ φE) := by
  intro X Y
  change θE.hom.app (T.obj (X, Y)) ≫ φE.hom.app (T.obj (X, Y)) =
    T.map (Prod.mkHom (θ.hom.app X ≫ φ.hom.app X) (θ'.hom.app Y ≫ φ'.hom.app Y))
  rw [h X Y, h' X Y, ← T.map_comp]
  rfl

/-- The product of the inverses is the inverse of the product. -/
theorem IsProdTwist.symm (h : IsProdTwist T θ θ' θE) :
    IsProdTwist T θ.symm θ'.symm θE.symm := by
  intro X Y
  have h1 : θE.hom.app (T.obj (X, Y)) ≫ T.map (Prod.mkHom (θ.inv.app X) (θ'.inv.app Y)) =
      𝟙 (T.obj (X, Y)) := by
    rw [h X Y, ← T.map_comp]
    exact (congrArg T.map (Prod.ext (θ.hom_inv_id_app X) (θ'.hom_inv_id_app Y))).trans
      (T.map_id (X, Y))
  exact Iso.inv_ext (f := θE.app (T.obj (X, Y))) h1

/-- Exchange of the two variables: the product along `(Y, X) ↦ T (X, Y)` of `θ'` and `θ` is
the product along `T` of `θ` and `θ'`. -/
theorem isProdTwist_swap_comp_iff :
    IsProdTwist (CategoryTheory.Prod.swap D C ⋙ T) θ' θ θE ↔ IsProdTwist T θ θ' θE :=
  ⟨fun h X Y => h Y X, fun h Y X => h X Y⟩

/-- Along a functor of the first variable alone, the product twist is the image of the twist
of the first factor, whatever the twist of the second factor is. -/
theorem isProdTwist_fst_comp_iff [Nonempty D] (F : C ⥤ E) :
    IsProdTwist (CategoryTheory.Prod.fst C D ⋙ F) θ θ' θE ↔
      ∀ X : C, θE.hom.app (F.obj X) = F.map (θ.hom.app X) :=
  ⟨fun h X => h X (Classical.arbitrary D), fun h X _ => h X⟩

/-- Along a functor of the second variable alone, the product twist is the image of the twist
of the second factor. -/
theorem isProdTwist_snd_comp_iff [Nonempty C] (F : D ⥤ E) :
    IsProdTwist (CategoryTheory.Prod.snd C D ⋙ F) θ θ' θE ↔
      ∀ Y : D, θE.hom.app (F.obj Y) = F.map (θ'.hom.app Y) :=
  ⟨fun h Y => h (Classical.arbitrary C) Y, fun h _ Y => h Y⟩

variable {E' : Type u₄} [Category.{v₄} E']

/-- Composition with a functor that carries the product twist to an automorphism `φ` of the
identity functor of its target: `φ` is the product twist along the composite. -/
theorem IsProdTwist.comp (h : IsProdTwist T θ θ' θE) (F : E ⥤ E') {φ : 𝟭 E' ≅ 𝟭 E'}
    (hF : ∀ Z : E, F.map (θE.hom.app Z) = φ.hom.app (F.obj Z)) :
    IsProdTwist (T ⋙ F) θ θ' φ :=
  fun X Y => (hF (T.obj (X, Y))).symm.trans (congrArg F.map (h X Y))

variable {C' : Type u₄} [Category.{v₄} C'] {D' : Type u₅} [Category.{v₅} D']

/-- Composition with a pair of functors that carry automorphisms `φ` and `φ'` of the identity
functors of their sources to `θ` and `θ'`: the product twist of `θ` and `θ'` is the product
twist of `φ` and `φ'` along the composite. -/
theorem IsProdTwist.prod_comp (h : IsProdTwist T θ θ' θE) (F : C' ⥤ C) (G : D' ⥤ D)
    {φ : 𝟭 C' ≅ 𝟭 C'} {φ' : 𝟭 D' ≅ 𝟭 D'}
    (hF : ∀ X : C', F.map (φ.hom.app X) = θ.hom.app (F.obj X))
    (hG : ∀ Y : D', G.map (φ'.hom.app Y) = θ'.hom.app (G.obj Y)) :
    IsProdTwist (F.prod G ⋙ T) φ φ' θE := by
  intro X Y
  change θE.hom.app (T.obj (F.obj X, G.obj Y)) =
    T.map (Prod.mkHom (F.map (φ.hom.app X)) (G.map (φ'.hom.app Y)))
  rw [hF, hG]
  exact h (F.obj X) (G.obj Y)

end Formal

/-! ### Direct sums -/

section Sums

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] {T : C × D ⥤ E}
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- The component of a product twist at a direct sum of objects `T (X i, Y i)` is the direct
sum of the morphisms `T (θ_{X i}, θ'_{Y i})`. -/
theorem IsProdTwist.app_bicone_pt (h : IsProdTwist T θ θ' θE) {J : Type} [Fintype J]
    (X : J → C) (Y : J → D) (b : Bicone fun i => T.obj (X i, Y i)) (hb : b.IsBilimit) :
    θE.hom.app b.pt =
      ∑ i, b.π i ≫ T.map (Prod.mkHom (θ.hom.app (X i)) (θ'.hom.app (Y i))) ≫ b.ι i := by
  have hn : ∀ i, b.ι i ≫ θE.hom.app b.pt = θE.hom.app (T.obj (X i, Y i)) ≫ b.ι i := fun i =>
    θE.hom.naturality (b.ι i)
  calc θE.hom.app b.pt = (∑ i, b.π i ≫ b.ι i) ≫ θE.hom.app b.pt := by
        rw [IsBilimit.total hb, Category.id_comp]
    _ = ∑ i, b.π i ≫ T.map (Prod.mkHom (θ.hom.app (X i)) (θ'.hom.app (Y i))) ≫ b.ι i := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, hn, h]

end Sums

/-! ### Deligne products: existence and uniqueness -/

section Deligne

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE φE : 𝟭 E ≅ 𝟭 E}

/-- On a Deligne product, two product twists of the same pair of twists are equal. -/
theorem IsProdTwist.unique (hT : IsDeligneProduct k T) (h : IsProdTwist T θ θ' θE)
    (h' : IsProdTwist T θ θ' φE) : θE = φE := by
  apply Iso.ext
  apply (hT.bijective_whiskerLeft (𝟭 E) (𝟭 E)).1
  ext p
  exact (h p.1 p.2).trans (h' p.1 p.2).symm

/-- On a Deligne product, every pair of twists has a product twist. -/
theorem exists_isProdTwist (hT : IsDeligneProduct k T) (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) :
    ∃ θE : 𝟭 E ≅ 𝟭 E, IsProdTwist T θ θ' θE := by
  have key : ∀ (φ : 𝟭 C ⟶ 𝟭 C) (φ' : 𝟭 D ⟶ 𝟭 D), ∃ α : 𝟭 E ⟶ 𝟭 E, ∀ (X : C) (Y : D),
      α.app (T.obj (X, Y)) = T.map (Prod.mkHom (φ.app X) (φ'.app Y)) := by
    intro φ φ'
    let τ : T ⋙ 𝟭 E ⟶ T ⋙ 𝟭 E :=
      { app := fun p => T.map (Prod.mkHom (φ.app p.1) (φ'.app p.2))
        naturality := fun p q f => by
          change T.map f ≫ T.map _ = T.map _ ≫ T.map f
          rw [← T.map_comp, ← T.map_comp]
          exact congrArg T.map (Prod.ext (φ.naturality f.1) (φ'.naturality f.2)) }
    obtain ⟨α, hα⟩ := (hT.bijective_whiskerLeft (𝟭 E) (𝟭 E)).2 τ
    exact ⟨α, fun X Y => congrArg (fun σ : T ⋙ 𝟭 E ⟶ T ⋙ 𝟭 E => σ.app (X, Y)) hα⟩
  obtain ⟨α, hα⟩ := key θ.hom θ'.hom
  obtain ⟨β, hβ⟩ := key θ.inv θ'.inv
  have hinj := (hT.bijective_whiskerLeft (𝟭 E) (𝟭 E)).1
  have h1 : α ≫ β = 𝟙 (𝟭 E) := by
    apply hinj
    ext p
    change α.app (T.obj (p.1, p.2)) ≫ β.app (T.obj (p.1, p.2)) = 𝟙 (T.obj (p.1, p.2))
    rw [hα, hβ, ← T.map_comp, ← T.map_id]
    exact congrArg T.map (Prod.ext (θ.hom_inv_id_app p.1) (θ'.hom_inv_id_app p.2))
  have h2 : β ≫ α = 𝟙 (𝟭 E) := by
    apply hinj
    ext p
    change β.app (T.obj (p.1, p.2)) ≫ α.app (T.obj (p.1, p.2)) = 𝟙 (T.obj (p.1, p.2))
    rw [hα, hβ, ← T.map_comp, ← T.map_id]
    exact congrArg T.map (Prod.ext (θ.inv_hom_id_app p.1) (θ'.inv_hom_id_app p.2))
  exact ⟨⟨α, β, h1, h2⟩, hα⟩

/-- On a Deligne product, every pair of twists has exactly one product twist. -/
theorem existsUnique_isProdTwist (hT : IsDeligneProduct k T) (θ : 𝟭 C ≅ 𝟭 C)
    (θ' : 𝟭 D ≅ 𝟭 D) : ∃! θE : 𝟭 E ≅ 𝟭 E, IsProdTwist T θ θ' θE := by
  obtain ⟨θE, h⟩ := exists_isProdTwist hT θ θ'
  exact ⟨θE, h, fun φE h' => h'.unique hT h⟩

/-- The twist of `T (X, Y)` is the product of the twists of `X` and `Y`, as scalars, for
objects `X` and `Y` all of whose endomorphisms are scalars. -/
theorem IsProdTwist.twistScalar_map (h : IsProdTwist T θ θ' θE) (hT : IsDeligneProduct k T)
    {X : C} {Y : D} (hX : Function.Bijective (algebraMap k (End X)))
    (hY : Function.Bijective (algebraMap k (End Y))) :
    twistScalar k θE (T.obj (X, Y)) = twistScalar k θ X * twistScalar k θ' Y :=
  twistScalar_map_prod hT h hX hY

end Deligne

/-! ### The twist of a Deligne product of braided categories -/

section Structure

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E] in
/-- The product of two twists (balancing transformations) along a monoidal Deligne product
functor that is braided for the direct product braiding is a twist. -/
theorem IsProdTwist.isTwist [MonoidalPreadditive E] (h : IsProdTwist T θ θ' θE)
    (hC : IsTwist θ) (hD : IsTwist θ') (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    IsTwist θE :=
  isTwist_of_isDeligneProduct hC hD hT hb h

/-- The product of two ribbon structures is a ribbon structure. -/
theorem IsProdTwist.isRibbon [MonoidalPreadditive E] (h : IsProdTwist T θ θ' θE)
    (hC : IsRibbon θ) (hD : IsRibbon θ') (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    IsRibbon θE :=
  isRibbon_of_isDeligneProduct hC hD hT hb h

/-- The Deligne product of two pre-modular categories over an algebraically closed field,
with the product twist, is pre-modular; its Gauss sums and its dimension are the products of
those of the factors. -/
theorem IsProdTwist.isPremodular [IsAlgClosed k] (h : IsProdTwist T θ θ' θE)
    (hC : IsPremodular k θ) (hD : IsPremodular k θ') (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) :
    IsPremodular k θE ∧ (∀ ε : ℤˣ, gaussSum k θE ε = gaussSum k θ ε * gaussSum k θ' ε) ∧
      premodularDim k θE = premodularDim k θ * premodularDim k θ' :=
  have hE := isPremodular_of_isDeligneProduct hC hD hT hb h
  ⟨hE, gaussSum_eq_mul_of_isDeligneProduct hC hD hE hT hb h,
    premodularDim_eq_mul_of_isDeligneProduct hC hD hE hT hb h⟩

end Structure

/-! ### The tensor product functor of a braided category with a twist -/

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- Along the functor `(X, Y) ↦ X ⊗ Y` on two full subcategories `K` and `L` of a braided
category, a twist `θ` of the category is the product of its restrictions to `K` and `L`
exactly when the double braiding of every object of `K` with every object of `L` is an
identity, that is, when `K` and `L` centralize each other. -/
theorem isProdTwist_ι_prod_ι_comp_tensor_iff (hθ : IsTwist θ) (K L : ObjectProperty C) :
    IsProdTwist (K.ι.prod L.ι ⋙ tensor C) (restrictTwist K θ) (restrictTwist L θ) θ ↔
      ∀ X Y : C, K X → L Y → Centralize X Y := by
  have key : ∀ X Y : C, θ.hom.app (X ⊗ Y) = θ.hom.app X ⊗ₘ θ.hom.app Y ↔
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
    intro X Y
    have hiso : IsIso (θ.hom.app X ⊗ₘ θ.hom.app Y) :=
      (tensorIso (θ.app X) (θ.app Y)).isIso_hom
    rw [hθ X Y, ← Category.assoc]
    constructor
    · intro h
      have h1 : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
          𝟙 (X ⊗ Y) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := h.trans (Category.id_comp _).symm
      exact (cancel_mono _).mp h1
    · intro h
      rw [h]
      exact Category.id_comp _
  exact ⟨fun h X Y hX hY => (key X Y).mp (h ⟨X, hX⟩ ⟨Y, hY⟩),
    fun h X Y => (key X.obj Y.obj).mpr (h X.obj Y.obj X.property Y.property)⟩

end Tensor

/-! ### Scalars -/

section Scalar

variable {k : Type w} [CommRing k]

/-- The automorphism of the identity functor of a `k`-linear category that a unit `a` of `k`
gives: its component at every object `X` is `a • 𝟙 X`. -/
def scalarTwist (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] (a : kˣ) :
    𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (Twist.scalarIso a) (fun f => by
    change f ≫ ((a : k) • 𝟙 _) = ((a : k) • 𝟙 _) ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

theorem scalarTwist_hom_app (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    (a : kˣ) (X : C) : (scalarTwist C a).hom.app X = (a : k) • 𝟙 X :=
  rfl

end Scalar

section ScalarDeligne

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- On a Deligne product, the product of the scalar twists `a` and `b` is the scalar twist
`a * b`. -/
theorem isProdTwist_scalarTwist (hT : IsDeligneProduct k T) (a b : kˣ) :
    IsProdTwist T (scalarTwist C a) (scalarTwist D b) (scalarTwist E (a * b)) := by
  intro X Y
  rw [scalarTwist_hom_app, scalarTwist_hom_app, scalarTwist_hom_app, hT.map_smul_id_smul_id,
    Units.val_mul]

/-- On a Deligne product with an object `T (X, Y)` that is not zero, the scalar twist `c` is
the product of the scalar twists `a` and `b` exactly when `c = a * b`. -/
theorem isProdTwist_scalarTwist_iff (hT : IsDeligneProduct k T) {X : C} {Y : D}
    (hXY : 𝟙 (T.obj (X, Y)) ≠ 0) (a b c : kˣ) :
    IsProdTwist T (scalarTwist C a) (scalarTwist D b) (scalarTwist E c) ↔ c = a * b := by
  constructor
  · intro h
    have h1 := h X Y
    rw [scalarTwist_hom_app, scalarTwist_hom_app, scalarTwist_hom_app,
      hT.map_smul_id_smul_id] at h1
    have h2 : ((c : k) - a * b) • 𝟙 (T.obj (X, Y)) = 0 := by rw [sub_smul, h1, sub_self]
    have h3 : (c : k) - a * b = 0 := (smul_eq_zero.mp h2).resolve_right hXY
    exact Units.ext (by rw [Units.val_mul]; exact sub_eq_zero.mp h3)
  · rintro rfl
    exact isProdTwist_scalarTwist hT a b

end ScalarDeligne

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces are their own Deligne square by the tensor product; there
the scalar twist `c` is the product of the scalar twists `a` and `b` exactly when
`c = a * b`. -/
theorem isProdTwist_tensor_fgModuleCat_iff (a b c : kˣ) :
    IsProdTwist (tensor (FGModuleCat.{u} k)) (scalarTwist (FGModuleCat.{u} k) a)
      (scalarTwist (FGModuleCat.{u} k) b) (scalarTwist (FGModuleCat.{u} k) c) ↔ c = a * b := by
  refine isProdTwist_scalarTwist_iff (isDeligneProduct_tensor_fgModuleCat k)
    (X := 𝟙_ _) (Y := 𝟙_ _) ?_ a b c
  intro h0
  have h1 : 𝟙 (𝟙_ (FGModuleCat.{u} k) ⊗ 𝟙_ (FGModuleCat.{u} k)) = 0 := h0
  apply fgModuleCat_id_unit_ne_zero k
  rw [← (λ_ (𝟙_ (FGModuleCat.{u} k))).inv_hom_id, ← Category.id_comp (λ_ _).hom, h1,
    zero_comp, comp_zero]

/-- Over the rational numbers the product of the scalar twists `2` and `3` is the scalar
twist `6`, and the scalar twist `5` is not. -/
theorem isProdTwist_tensor_fgModuleCat_rat :
    IsProdTwist (tensor (FGModuleCat.{0} ℚ)) (scalarTwist _ (Units.mk0 (2 : ℚ) (by norm_num)))
        (scalarTwist _ (Units.mk0 (3 : ℚ) (by norm_num)))
        (scalarTwist _ (Units.mk0 (6 : ℚ) (by norm_num))) ∧
      ¬ IsProdTwist (tensor (FGModuleCat.{0} ℚ))
        (scalarTwist _ (Units.mk0 (2 : ℚ) (by norm_num)))
        (scalarTwist _ (Units.mk0 (3 : ℚ) (by norm_num)))
        (scalarTwist _ (Units.mk0 (5 : ℚ) (by norm_num))) := by
  rw [isProdTwist_tensor_fgModuleCat_iff, isProdTwist_tensor_fgModuleCat_iff]
  constructor
  · ext
    norm_num
  · intro h
    have h1 := congrArg Units.val h
    norm_num at h1

end Vec

/-! ### Graded vector spaces -/

section Graded

variable {k : Type u} [CommRing k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ)

/-- Graded vector spaces with the braidings of abelian 3-cocycles `(ω, c)` on `G` and
`(ω', c')` on `H`: the ribbon twist of `Vec_{G × H}`, the scalar `c(g, g) c'(h, h)` in degree
`(g, h)`, is the product of the ribbon twists of `Vec_G` and `Vec_H` along the external
product functor. -/
theorem isProdTwist_external_twist :
    IsProdTwist (VecG.external ζ ζ') (VecG.twist ζ) (VecG.twist ζ')
      (VecG.twist (mulAbelianCocycles₃.prod ζ ζ')) := by
  intro X Y
  rw [VecG.twist_hom_app, VecG.twist_hom_app, VecG.twist_hom_app]
  change _ = VecG.extMap _ _
  rw [VecG.extMap_mono]
  exact VecG.mono_congr (fun _ => rfl) (fun p => (Units.val_mul _ _).trans rfl)

/-- The automorphism of a character `Ξ` of `G × H` is the product of the automorphisms of
characters `χ` of `G` and `χ'` of `H` along the external product functor exactly when
`Ξ (g, h) = χ g * χ' h` for all `g` and `h`. -/
theorem isProdTwist_external_charAut_iff (χ : G →* kˣ) (χ' : H →* kˣ) (Ξ : G × H →* kˣ) :
    IsProdTwist (VecG.external ζ ζ') (VecG.charAut _ χ) (VecG.charAut _ χ')
        (VecG.charAut _ Ξ) ↔ ∀ g h, Ξ (g, h) = χ g * χ' h := by
  constructor
  · intro hΞ g h
    have h1 := congrArg (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
      (hΞ (VecG.single k _ g) (VecG.single k _ h))
    rw [VecG.charAut_hom_app, VecG.charAut_hom_app, VecG.charAut_hom_app] at h1
    have h2 : (Ξ (g, h) : k) = (χ g : k) * (χ' h : k) := h1
    exact Units.ext (by rw [Units.val_mul]; exact h2)
  · intro hΞ X Y
    rw [VecG.charAut_hom_app, VecG.charAut_hom_app, VecG.charAut_hom_app]
    change _ = VecG.extMap _ _
    rw [VecG.extMap_mono]
    exact VecG.mono_congr (fun _ => rfl) (fun p => by
      rw [← Units.val_mul, ← hΞ]
      rfl)

/-- The ribbon twist of `Vec_{G × H}` multiplied by the automorphism of a character `Ξ` of
`G × H` is the product of the ribbon twists of `Vec_G` and `Vec_H` only for the trivial
character. -/
theorem isProdTwist_external_twist_trans_charAut_iff (Ξ : G × H →* kˣ) :
    IsProdTwist (VecG.external ζ ζ') (VecG.twist ζ) (VecG.twist ζ')
        (VecG.twist (mulAbelianCocycles₃.prod ζ ζ') ≪≫ VecG.charAut _ Ξ) ↔ Ξ = 1 := by
  have h0 := isProdTwist_external_twist ζ ζ'
  constructor
  · intro h
    ext p : 1
    obtain ⟨g, h'⟩ := p
    have h1 : (VecG.twist (mulAbelianCocycles₃.prod ζ ζ')).hom.app _ ≫
        (VecG.charAut _ Ξ).hom.app _ = (VecG.twist (mulAbelianCocycles₃.prod ζ ζ')).hom.app _ :=
      (h (VecG.single k _ g) (VecG.single k _ h')).trans
        (h0 (VecG.single k _ g) (VecG.single k _ h')).symm
    have h2 := (cancel_epi _).mp (h1.trans (Category.comp_id _).symm)
    have h3 := congrArg (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h2
    rw [VecG.charAut_hom_app] at h3
    have h4 : (Ξ (g, h') : k) = 1 := h3.trans (VecG.mat_id_apply_self _ _)
    exact Units.ext h4
  · rintro rfl
    have h1 : VecG.twist (mulAbelianCocycles₃.prod ζ ζ') ≪≫ VecG.charAut _ (1 : G × H →* kˣ) =
        VecG.twist (mulAbelianCocycles₃.prod ζ ζ') := by
      ext Z
      rw [Iso.trans_hom, NatTrans.comp_app, VecG.charAut_hom_app]
      refine Eq.trans (congrArg _ ?_) (Category.comp_id _)
      exact (VecG.mono_refl_eq_id_iff _ _).mpr fun _ => rfl
    rw [h1]
    exact h0

end Graded

section GradedField

variable {k : Type u} [Field k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ)

/-- Over a field, the ribbon twist of `Vec_{G × H}` is the only product of the ribbon twists
of `Vec_G` and `Vec_H` along the external product functor. -/
theorem isProdTwist_external_twist_iff
    (θE : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))) ≅ 𝟭 _) :
    IsProdTwist (VecG.external ζ ζ') (VecG.twist ζ) (VecG.twist ζ') θE ↔
      θE = VecG.twist (mulAbelianCocycles₃.prod ζ ζ') :=
  ⟨fun h => h.unique (VecG.isDeligneProduct_external ζ ζ') (isProdTwist_external_twist ζ ζ'),
    fun h => h ▸ isProdTwist_external_twist ζ ζ'⟩

variable {ζ ζ'}

/-- Over a field, every product of the ribbon twists along the external product functor is
the scalar `c(g, g) c'(h, h)` on the product of the lines of degrees `g` and `h`. -/
theorem IsProdTwist.app_external_single
    {θE : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))) ≅ 𝟭 _}
    (hE : IsProdTwist (VecG.external ζ ζ') (VecG.twist ζ) (VecG.twist ζ') θE) (g : G) (h : H) :
    θE.hom.app ((VecG.external ζ ζ').obj (VecG.single k _ g, VecG.single k _ h)) =
      ((ζ.1.2 g g : k) * (ζ'.1.2 h h : k)) •
        𝟙 ((VecG.external ζ ζ').obj (VecG.single k _ g, VecG.single k _ h)) := by
  rw [hE, VecG.twist_hom_app_single, VecG.twist_hom_app_single]
  exact (VecG.isDeligneProduct_external ζ ζ').map_smul_id_smul_id _ _ _ _

/-- Two copies of super vector spaces: every product of the two ribbon twists is the identity
on the product of the two fermions and minus the identity on the product of the fermion and
the unit. -/
theorem IsProdTwist.app_external_sVec
    {θE : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.prod (VecG.sVecCocycle k) (VecG.sVecCocycle k)))) ≅ 𝟭 _}
    (hE : IsProdTwist (VecG.external (VecG.sVecCocycle k) (VecG.sVecCocycle k))
      (VecG.twist (VecG.sVecCocycle k)) (VecG.twist (VecG.sVecCocycle k)) θE) :
    θE.hom.app ((VecG.external (VecG.sVecCocycle k) (VecG.sVecCocycle k)).obj
        (VecG.single k _ (Multiplicative.ofAdd 1), VecG.single k _ (Multiplicative.ofAdd 1))) =
        𝟙 ((VecG.external (VecG.sVecCocycle k) (VecG.sVecCocycle k)).obj
          (VecG.single k _ (Multiplicative.ofAdd 1), VecG.single k _ (Multiplicative.ofAdd 1))) ∧
      θE.hom.app ((VecG.external (VecG.sVecCocycle k) (VecG.sVecCocycle k)).obj
        (VecG.single k _ (Multiplicative.ofAdd 1), VecG.single k _ 1)) =
        -𝟙 ((VecG.external (VecG.sVecCocycle k) (VecG.sVecCocycle k)).obj
          (VecG.single k _ (Multiplicative.ofAdd 1), VecG.single k _ 1)) := by
  have h1 : ((VecG.sVecCocycle k).1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : k) =
      -1 := by
    rw [VecG.sVecCocycle_braid]
    exact congrArg Units.val (VecG.zsign_one k)
  have h0 : ((VecG.sVecCocycle k).1.2 1 1 : k) = 1 := by
    rw [VecG.sVecCocycle_braid]
    exact congrArg Units.val (VecG.zsign_zero k)
  constructor
  · rw [hE.app_external_single, h1, neg_one_mul, neg_neg, one_smul]
  · rw [hE.app_external_single, h1, h0, mul_one, neg_one_smul]

end GradedField

section GradedClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v₁} [CommGroup G] [Finite G]
  {H : Type v₂} [CommGroup H] [Finite H]
  {ζ : mulAbelianCocycles₃ G kˣ} {ζ' : mulAbelianCocycles₃ H kˣ}

/-- A Deligne product of pre-modular categories with the product twist.  For finite abelian
groups `G` and `H` over an algebraically closed field, `Vec_G` and `Vec_H` with their ribbon
twists are pre-modular, and `Vec_{G × H}` with a product of the two twists along the external
product functor is pre-modular; its Gauss sums are the products of those of the factors. -/
theorem IsProdTwist.isPremodular_external
    {θE : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))) ≅ 𝟭 _}
    (hE : IsProdTwist (VecG.external ζ ζ') (VecG.twist ζ) (VecG.twist ζ') θE) :
    IsPremodular k (VecG.twist ζ) ∧ IsPremodular k (VecG.twist ζ') ∧ IsPremodular k θE ∧
      ∀ ε : ℤˣ, gaussSum k θE ε =
        gaussSum k (VecG.twist ζ) ε * gaussSum k (VecG.twist ζ') ε :=
  have h := hE.isPremodular (VecG.isPremodular_twist ζ) (VecG.isPremodular_twist ζ')
    (VecG.isDeligneProduct_external ζ ζ') (VecG.isProdBraided_external ζ ζ')
  ⟨VecG.isPremodular_twist ζ, VecG.isPremodular_twist ζ', h.1, h.2.1⟩

/-- Two copies of graded vector spaces of the group with two elements with the cyclic abelian
3-cocycle of `ξ`, whose twists are `1` and `ξ`: the Gauss sum `τ⁺` of a product of the two
ribbon twists is `(1 + ξ) ^ 2`; for `ξ ^ 2 = -1`, the semion category, it is `2 ξ`. -/
theorem IsProdTwist.gaussSum_external_cyclic_two (ξ : kˣ) (h₁ : ξ ^ (2 * 2) = 1)
    (h₂ : ξ ^ (2 * 2) = 1)
    {θE : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod
      (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)
      (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))) ≅ 𝟭 _}
    (hE : IsProdTwist (VecG.external (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)
        (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂))
      (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂))
      (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) θE) :
    gaussSum k θE 1 = (1 + (ξ : k)) ^ 2 ∧
      ((ξ : k) ^ 2 = -1 → gaussSum k θE 1 = 2 * (ξ : k)) := by
  have h := hE.isPremodular_external.2.2.2 1
  rw [VecG.gaussSum_twist_cyclic_two] at h
  have h' : gaussSum k θE 1 = (1 + (ξ : k)) ^ 2 := by
    rw [h]
    simp only [Units.val_one, zpow_one]
    ring
  refine ⟨h', fun hξ => ?_⟩
  rw [h']
  linear_combination hξ

end GradedClosed

end TensorCat
