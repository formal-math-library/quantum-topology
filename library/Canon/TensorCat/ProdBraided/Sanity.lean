import Canon.TensorCat.ProdBraided
import Canon.TensorCat.Centralizer.Subcategory
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.PointedMonodromy
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for functors of two variables that are braided for the direct product braiding

* The pairs of braidings form a braided structure on `C × D`
  (`TensorCat.prodBraidedCategory`), and the property is the equation of a braided functor
  of Mathlib for it.
* A monoidal functor of one of the two variables alone has the property exactly when it
  satisfies the equation of a braided functor.
* For braided functors `F : C ⥤ E` and `G : D ⥤ E`, the functor `(X, Y) ↦ F X ⊗ G Y` has the
  property exactly when the double braiding of `F X` and `G Y` is always an identity.  For
  two full monoidal subcategories `K` and `L` of a braided category this says that `K` and
  `L` centralize each other, which holds for `L` the centralizer of `K`; for the tensor
  product functor of a braided category it says that the braiding is symmetric.
* For two full monoidal subcategories the tensorator of `(X, Y) ↦ X ⊗ Y` is
  `id_X ⊗ c_{Y,Z} ⊗ id_W` (Mathlib's `tensorμ`), and the property is the square of the
  source written with these morphisms.
* The property is stable under composition with braided functors, on either side.
* Examples: the tensor product of finite-dimensional vector spaces has the property.  In the
  pointed braided category of a bicharacter `b` on an abelian group, the tensor product
  restricted to the objects with degrees in two subgroups `H` and `H'` has the property
  exactly when `b x y * b y x = 1` for `x` in `H` and `y` in `H'`.  For the bicharacter
  `2 ^ (a c + a' c')` on `ℤ/3 × ℤ/3` with values in `ℤ/7`, where `2` is a cube root of unity,
  the two factors centralize each other and give an instance of the property, while the
  first factor paired with itself, and the whole category paired with itself, fail it.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ u v

/-! ### The direct product braiding as a braided structure -/

section ProductBraiding

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

/-- The direct product braiding of `C × D`: the braiding of `(X, Y)` with `(X', Y')` is the
pair of the braiding of `X` with `X'` and the braiding of `Y` with `Y'`. -/
@[instance_reducible]
def prodBraidedCategory : BraidedCategory (C × D) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

attribute [local instance] prodBraidedCategory

variable {C D}

/-- The property is the equation of a braided functor, as in Mathlib's
`Functor.LaxBraided`, for the direct product braiding of `C × D`. -/
theorem isProdBraided_iff_braided (T : C × D ⥤ E) [T.Monoidal] :
    IsProdBraided T ↔
      ∀ p q : C × D,
        μ T p q ≫ T.map (β_ p q).hom = (β_ (T.obj p) (T.obj q)).hom ≫ μ T q p :=
  ⟨fun h p q => h p.1 q.1 p.2 q.2, fun h X X' Y Y' => h (X, Y) (X', Y')⟩

/-- A functor that is braided, in the sense of Mathlib's `Functor.Braided`, for the direct
product braiding of `C × D` has the property. -/
theorem isProdBraided_of_braided (T : C × D ⥤ E) [T.Braided] : IsProdBraided T :=
  fun X X' Y Y' => Functor.LaxBraided.braided (F := T) (X, Y) (X', Y')

end ProductBraiding

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

attribute [local instance] prodFstMonoidal prodSndMonoidal

/-! ### Functors of one variable -/

/-- A monoidal functor `F` of the first variable alone is braided for the direct product
braiding exactly when `F` satisfies the equation of a braided functor. -/
theorem isProdBraided_fst_comp_iff (F : C ⥤ E) [F.Monoidal] :
    IsProdBraided (CategoryTheory.Prod.fst C D ⋙ F) ↔
      ∀ X X' : C, μ F X X' ≫ F.map (β_ X X').hom = (β_ (F.obj X) (F.obj X')).hom ≫ μ F X' X :=
  fst_comp_braiding_iff F

/-- A monoidal functor `G` of the second variable alone is braided for the direct product
braiding exactly when `G` satisfies the equation of a braided functor. -/
theorem isProdBraided_snd_comp_iff (G : D ⥤ E) [G.Monoidal] :
    IsProdBraided (CategoryTheory.Prod.snd C D ⋙ G) ↔
      ∀ Y Y' : D, μ G Y Y' ≫ G.map (β_ Y Y').hom = (β_ (G.obj Y) (G.obj Y')).hom ≫ μ G Y' Y :=
  snd_comp_braiding_iff G

/-! ### The tensor product of two braided functors -/

/-- For braided functors `F` and `G` into `E`, the functor `(X, Y) ↦ F X ⊗ G Y` is braided
for the direct product braiding exactly when the double braiding of `F X` and `G Y` is an
identity for all `X` and `Y`. -/
theorem isProdBraided_prod_comp_tensor_iff (F : C ⥤ E) (G : D ⥤ E) [F.Braided] [G.Braided] :
    IsProdBraided (F.prod G ⋙ tensor E) ↔
      ∀ (X : C) (Y : D),
        (β_ (F.obj X) (G.obj Y)).hom ≫ (β_ (G.obj Y) (F.obj X)).hom = 𝟙 (F.obj X ⊗ G.obj Y) :=
  prod_comp_tensor_braiding_iff F G

/-- The square of the source with its tensorator written out.  For full monoidal
subcategories `K` and `L` of a braided category `C`, the tensorator of the functor
`(X, Y) ↦ X ⊗ Y` from `K × L` to `C` at `(X, Y)` and `(Z, W)` is the morphism
`id_X ⊗ c_{Y,Z} ⊗ id_W` from `(X ⊗ Y) ⊗ (Z ⊗ W)` to `(X ⊗ Z) ⊗ (Y ⊗ W)`, which with its
associators is Mathlib's `tensorμ X Y Z W`.  The functor is braided for the direct product
braiding exactly when these morphisms intertwine `c_{X,Z} ⊗ c_{Y,W}` with the braiding of
`X ⊗ Y` and `Z ⊗ W`, for all `X`, `Z` in `K` and `Y`, `W` in `L`. -/
theorem isProdBraided_ι_prod_ι_comp_tensor_iff_tensorμ (K L : ObjectProperty C) [K.IsMonoidal]
    [L.IsMonoidal] :
    IsProdBraided (K.ι.prod L.ι ⋙ tensor C) ↔
      ∀ X Y Z W : C, K X → L Y → K Z → L W →
        tensorμ X Y Z W ≫ ((β_ X Z).hom ⊗ₘ (β_ Y W).hom) =
          (β_ (X ⊗ Y) (Z ⊗ W)).hom ≫ tensorμ Z W X Y := by
  have hμ : ∀ (X Z : K.FullSubcategory) (Y W : L.FullSubcategory),
      μ (K.ι.prod L.ι ⋙ tensor C) (X, Y) (Z, W) = tensorμ X.obj Y.obj Z.obj W.obj := by
    intro X Z Y W
    change tensorμ X.obj Y.obj Z.obj W.obj ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    rw [tensorHom_id, id_whiskerRight, Category.comp_id]
  have key : ∀ (X Z : K.FullSubcategory) (Y W : L.FullSubcategory),
      (μ (K.ι.prod L.ι ⋙ tensor C) (X, Y) (Z, W) ≫
          (K.ι.prod L.ι ⋙ tensor C).map (Prod.mkHom (β_ X Z).hom (β_ Y W).hom) =
        (β_ ((K.ι.prod L.ι ⋙ tensor C).obj (X, Y))
            ((K.ι.prod L.ι ⋙ tensor C).obj (Z, W))).hom ≫
          μ (K.ι.prod L.ι ⋙ tensor C) (Z, W) (X, Y)) ↔
      tensorμ X.obj Y.obj Z.obj W.obj ≫ ((β_ X.obj Z.obj).hom ⊗ₘ (β_ Y.obj W.obj).hom) =
        (β_ (X.obj ⊗ Y.obj) (Z.obj ⊗ W.obj)).hom ≫ tensorμ Z.obj W.obj X.obj Y.obj := by
    intro X Z Y W
    rw [hμ, hμ]
    exact Iff.rfl
  exact ⟨fun h X Y Z W hX hY hZ hW => (key ⟨X, hX⟩ ⟨Z, hZ⟩ ⟨Y, hY⟩ ⟨W, hW⟩).mp (h _ _ _ _),
    fun h X Z Y W => (key X Z Y W).mpr (h _ _ _ _ X.property Y.property Z.property W.property)⟩

/-- For full monoidal subcategories `K` and `L` of a braided category `C`, the functor
`(X, Y) ↦ X ⊗ Y` from `K × L` to `C` is braided for the direct product braiding exactly when
the double braiding of every object of `K` with every object of `L` is an identity. -/
theorem isProdBraided_ι_prod_ι_comp_tensor_iff (K L : ObjectProperty C) [K.IsMonoidal]
    [L.IsMonoidal] :
    IsProdBraided (K.ι.prod L.ι ⋙ tensor C) ↔
      ∀ X Y : C, K X → L Y → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  ι_prod_ι_comp_tensor_braiding_iff K L

/-- The same criterion in terms of centralizers: the functor `(X, Y) ↦ X ⊗ Y` from `K × L` to
`C` is braided for the direct product braiding exactly when `L` lies in the centralizer of
`K`. -/
theorem isProdBraided_ι_prod_ι_comp_tensor_iff_le_centralizer (K L : ObjectProperty C)
    [K.IsMonoidal] [L.IsMonoidal] :
    IsProdBraided (K.ι.prod L.ι ⋙ tensor C) ↔ L ≤ centralizer K :=
  (ι_prod_ι_comp_tensor_braiding_iff K L).trans
    ⟨fun h Y hY X hX => Centralize.symm (h X Y hX hY),
      fun h X Y hX hY => Centralize.symm (h Y hY X hX)⟩

/-- For a full monoidal subcategory `K` of a braided category `C`, the functor
`(X, Y) ↦ X ⊗ Y` from the product of `K` and its centralizer to `C` is braided for the direct
product braiding. -/
theorem isProdBraided_ι_prod_centralizer_ι_comp_tensor (K : ObjectProperty C) [K.IsMonoidal] :
    IsProdBraided (K.ι.prod (centralizer K).ι ⋙ tensor C) :=
  (isProdBraided_ι_prod_ι_comp_tensor_iff_le_centralizer K (centralizer K)).mpr le_rfl

/-- The tensor product functor of a braided category is braided for the direct product
braiding exactly when the braiding is symmetric. -/
theorem isProdBraided_tensor_iff :
    IsProdBraided (tensor C) ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  tensor_braiding_iff

/-- The tensor product functor of a symmetric monoidal category is braided for the direct
product braiding. -/
theorem isProdBraided_tensor_of_symmetric {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
    [SymmetricCategory S] : IsProdBraided (tensor S) :=
  isProdBraided_tensor_iff.mpr SymmetricCategory.symmetry

/-! ### Composition with braided functors -/

variable {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E'] [BraidedCategory E']

/-- The composite of a functor that is braided for the direct product braiding with a
braided functor is braided for the direct product braiding. -/
theorem isProdBraided_comp_braided (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T)
    (F : E ⥤ E') [F.Braided] : IsProdBraided (T ⋙ F) :=
  comp_braided_braiding T F hT

variable {C' : Type u₄} [Category.{v₄} C'] [MonoidalCategory C'] [BraidedCategory C']
  {D' : Type u₅} [Category.{v₅} D'] [MonoidalCategory D'] [BraidedCategory D']

/-- The composite of a pair of braided functors with a functor that is braided for the direct
product braiding is braided for the direct product braiding. -/
theorem isProdBraided_prod_braided_comp (F : C' ⥤ C) (G : D' ⥤ D) [F.Braided] [G.Braided]
    (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T) : IsProdBraided (F.prod G ⋙ T) :=
  prod_braided_comp_braiding F G T hT

end General

/-! ### Vector spaces -/

/-- The tensor product of finite-dimensional vector spaces over a field is braided for the
direct product braiding. -/
theorem isProdBraided_tensor_fgModuleCat (k : Type u) [Field k] :
    IsProdBraided (tensor (FGModuleCat.{u} k)) :=
  isProdBraided_tensor_of_symmetric

/-! ### The pointed braided category of a bicharacter -/

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- The objects of the pointed category of a bicharacter on `G` whose degree lies in a
subgroup `H` of `G`. -/
def degreeIn (H : AddSubgroup G) : ObjectProperty (Pointed b) :=
  fun X => X.deg ∈ H

instance degreeIn_isMonoidal (H : AddSubgroup G) : (degreeIn b H).IsMonoidal where
  prop_unit := H.zero_mem
  prop_tensor _ _ h₁ h₂ := H.add_mem h₁ h₂

/-- In the pointed category of a bicharacter `b`, the tensor product functor on the objects
with degrees in the subgroups `H` and `H'` is braided for the direct product braiding exactly
when `b x y * b y x = 1` for all `x` in `H` and `y` in `H'`. -/
theorem isProdBraided_pointed_iff (H H' : AddSubgroup G) :
    IsProdBraided ((degreeIn b H).ι.prod (degreeIn b H').ι ⋙ tensor (Pointed b)) ↔
      ∀ x ∈ H, ∀ y ∈ H', b.toFun x y * b.toFun y x = 1 :=
  (ι_prod_ι_comp_tensor_braiding_iff _ _).trans
    ⟨fun h x hx y hy => (Pointed.doubleBraiding_eq_id_iff (b := b) ⟨x⟩ ⟨y⟩).mp (h ⟨x⟩ ⟨y⟩ hx hy),
      fun h X Y hX hY => (Pointed.doubleBraiding_eq_id_iff X Y).mpr (h X.deg hX Y.deg hY)⟩

/-- The tensor product functor of the pointed category of a bicharacter `b` is braided for
the direct product braiding exactly when `b x y * b y x = 1` for all `x` and `y`. -/
theorem isProdBraided_tensor_pointed_iff :
    IsProdBraided (tensor (Pointed b)) ↔ ∀ x y : G, b.toFun x y * b.toFun y x = 1 :=
  tensor_braiding_iff.trans
    ⟨fun h x y => (Pointed.doubleBraiding_eq_id_iff (b := b) ⟨x⟩ ⟨y⟩).mp (h ⟨x⟩ ⟨y⟩),
      fun h X Y => (Pointed.doubleBraiding_eq_id_iff X Y).mpr (h X.deg Y.deg)⟩

end Pointed

/-- The bicharacter `((a, a'), (c, c')) ↦ 2 ^ (a c + a' c')` on pairs of integers modulo
three, with values in the units of the integers modulo seven, where `2` is a cube root of
unity. -/
def cubicBicharacter : Bicharacter (ZMod 3 × ZMod 3) (ZMod 7) where
  toFun x y := ZMod.unitOfCoprime 2 (by decide) ^ (x.1.val * y.1.val + x.2.val * y.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- For the bicharacter `2 ^ (a c + a' c')` on `ℤ/3 × ℤ/3`, the tensor product functor on the
objects with degrees in the first and in the second factor is braided for the direct product
braiding: the two factors centralize each other. -/
theorem isProdBraided_pointed_cubic_factors :
    IsProdBraided ((degreeIn cubicBicharacter (AddSubgroup.prod ⊤ ⊥)).ι.prod
      (degreeIn cubicBicharacter (AddSubgroup.prod ⊥ ⊤)).ι ⋙
        tensor (Pointed cubicBicharacter)) := by
  rw [isProdBraided_pointed_iff]
  rintro ⟨a, a'⟩ ⟨-, ha'⟩ ⟨c, c'⟩ ⟨hc, -⟩
  obtain rfl : a' = 0 := ha'
  obtain rfl : c = 0 := hc
  revert a c'
  decide

/-- For the same bicharacter, the tensor product functor on the objects with degrees in the
first factor, in both variables, is not braided for the direct product braiding: the double
braiding of the object of degree `(1, 0)` with itself is `4`. -/
theorem not_isProdBraided_pointed_cubic_factor_self :
    ¬ IsProdBraided ((degreeIn cubicBicharacter (AddSubgroup.prod ⊤ ⊥)).ι.prod
      (degreeIn cubicBicharacter (AddSubgroup.prod ⊤ ⊥)).ι ⋙
        tensor (Pointed cubicBicharacter)) := by
  rw [isProdBraided_pointed_iff]
  intro h
  exact absurd (h (1, 0) ⟨trivial, rfl⟩ (1, 0) ⟨trivial, rfl⟩) (by decide)

/-- For the same bicharacter, the tensor product functor of the whole pointed category is not
braided for the direct product braiding. -/
theorem not_isProdBraided_tensor_pointed_cubic :
    ¬ IsProdBraided (tensor (Pointed cubicBicharacter)) := by
  rw [isProdBraided_tensor_pointed_iff]
  intro h
  exact absurd (h (1, 0) (1, 0)) (by decide)

end TensorCat
