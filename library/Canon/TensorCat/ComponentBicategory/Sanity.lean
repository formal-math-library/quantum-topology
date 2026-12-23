import Canon.TensorCat.ComponentBicategory
import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.ComponentCategory.Sanity
import Canon.Lemmas.RepresentationTheory.PrimitiveIdempotentSum
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.Witnesses.PairCategory
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the bicategory of a multitensor category

For a multitensor category `C` over an algebraically closed field, with the primitive
idempotents `pᵢ` of the endomorphisms of its unit object:

* the identity 1-morphism of `pᵢ` is the image `𝟙ᵢ` of `pᵢ`, whatever image is chosen; a
  1-morphism from `j` to `i` is an object of the component `C_ij`, that is an object isomorphic
  to some `𝟙ᵢ ⊗ Y ⊗ 𝟙ⱼ`, and every such object is one; the 2-morphisms are the morphisms of
  `C`, composition is the tensor product, and the associator and the unitors are those of `C`;
* finite dimensional vector spaces: one object, and every vector space is a 1-morphism;
* pairs of finite dimensional vector spaces: the two objects `(1, 0)` and `(0, 1)`, with
  identity 1-morphisms `(k, 0)` and `(0, k)`, and no non-zero 1-morphism between them.
* graded vector spaces of a finite group `G`: one object, the one-dimensional objects `δ_g` are
  1-morphisms, and the composite of `δ_h` followed by `δ_g` is `δ_{gh}`, which fixes the order
  of composition when `G` is not commutative.
* the objects are pairwise orthogonal idempotents, and 1-morphisms that do not meet have zero
  tensor product, so `𝟙ᵢ ⊗ 𝟙ⱼ = 0` for `i ≠ j`; the objects are the components of the unit
  object in the sense of `UnitComponent`; they are finitely many, they add up to the identity,
  the unit object is the direct sum of the objects `𝟙ᵢ`, and every object `X` of `C` is the
  direct sum of the objects `𝟙ᵢ ⊗ X ⊗ 𝟙ⱼ`.

The construction is made for every family `R` of direct summands `U i` of the unit object of a
monoidal category `C`, with idempotents `p i`, and is tested at this generality too:

* a 1-morphism from `j` to `i` is an object of the component `C_ij`, and every object of `C_ij`
  is one; the 2-morphisms are the morphisms of `C` between such objects, with the composition
  and the identities of `C`;
* the composite of `Y : l ⟶ j` and `X : j ⟶ i` is `X ⊗ Y`, and the horizontal composite of
  2-morphisms is their tensor product; the identity of `i` is `U i`; the associator is the
  associativity constraint of `C`, and the unitors are the unit constraints of `C` composed
  with the inclusions of the summands, which are isomorphisms on `C_ij`;
* the endomorphisms of an object `i` form the diagonal component `C_ii` with its monoidal
  structure `componentMonoidalCategory`, composition being the tensor product in the other
  order;
* when the unit object is not decomposed, there is one object and every object of `C` is a
  1-morphism; the unit object of `C` is a 1-morphism from `i` to `i` only if `p i` is the
  identity;
* for a direct sum `C₁ × C₂` of two monoidal categories, with the two summands of its unit
  object, the 1-morphisms between the two objects are zero, and the endomorphisms of the first
  object are the objects `(X, 0)`.
-/

namespace TensorCat

namespace ComponentBicategorySanity

open CategoryTheory MonoidalCategory Limits Bicategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : Type w} {U : I → C}
  (R : ∀ i, Retract (U i) (𝟙_ C))

/-- A 1-morphism from `j` to `i` is an object of the component `C_ij`: the idempotent of `i` acts
on it as the identity from the left and that of `j` from the right. -/
theorem homObj_mem {j i : ComponentIndex R} (X : j ⟶ i) :
    componentSubcategory ((R i).r ≫ (R i).i) ((R j).r ≫ (R j).i)
      (ComponentIndex.homObj X) :=
  X.property

/-- Every object of the component `C_ij` is a 1-morphism from `j` to `i`. -/
theorem exists_homObj_eq {j i : ComponentIndex R} (Z : C)
    (hZ : componentSubcategory ((R i).r ≫ (R i).i) ((R j).r ≫ (R j).i)
      Z) : ∃ X : j ⟶ i, ComponentIndex.homObj X = Z :=
  ⟨⟨Z, hZ⟩, rfl⟩

/-- A 1-morphism is determined by its underlying object. -/
theorem homObj_injective {j i : ComponentIndex R} :
    Function.Injective (ComponentIndex.homObj : (j ⟶ i) → C) := fun X Y h => by
  cases X
  cases Y
  cases h
  rfl

/-- The 2-morphisms between two 1-morphisms are the morphisms of `C` between the underlying
objects. -/
theorem homMap_bijective {j i : ComponentIndex R} (X Y : j ⟶ i) :
    Function.Bijective
      (ComponentIndex.homMap : (X ⟶ Y) → (ComponentIndex.homObj X ⟶ ComponentIndex.homObj Y)) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- The identity 2-morphisms are the identities of `C`. -/
theorem homMap_id {j i : ComponentIndex R} (X : j ⟶ i) :
    ComponentIndex.homMap (𝟙 X) = 𝟙 (ComponentIndex.homObj X) :=
  rfl

/-- Vertical composition of 2-morphisms is the composition of `C`. -/
theorem homMap_comp {j i : ComponentIndex R} {X Y Z : j ⟶ i} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ComponentIndex.homMap (f ≫ g) = ComponentIndex.homMap f ≫ ComponentIndex.homMap g :=
  rfl

/-- The identity 1-morphism of `i` is the summand `U i` of the unit object. -/
theorem homObj_id (i : ComponentIndex R) : ComponentIndex.homObj (𝟙 i) = U i :=
  rfl

/-- Horizontal composition: the composite of `Y : l ⟶ j` and `X : j ⟶ i` is `X ⊗ Y`. -/
theorem homObj_comp {l j i : ComponentIndex R} (Y : l ⟶ j) (X : j ⟶ i) :
    ComponentIndex.homObj (Y ≫ X) = ComponentIndex.homObj X ⊗ ComponentIndex.homObj Y :=
  rfl

/-- Horizontal composition of 2-morphisms is the tensor product of morphisms of `C`: for
`g : Y ⟶ Y'` between 1-morphisms from `l` to `j` and `f : X ⟶ X'` between 1-morphisms from `j`
to `i`, the composite 2-morphism from `X ⊗ Y` to `X' ⊗ Y'` is `f ⊗ g`. -/
theorem homMap_whiskerRight_comp_whiskerLeft {l j i : ComponentIndex R} {Y Y' : l ⟶ j}
    {X X' : j ⟶ i} (g : Y ⟶ Y') (f : X ⟶ X') :
    ComponentIndex.homMap (g ▷ X ≫ Y' ◁ f) =
      ComponentIndex.homMap f ⊗ₘ ComponentIndex.homMap g :=
  (tensorHom_def' f.hom g.hom).symm

/-- The associator is the associativity constraint of `C`: with composition read as the tensor
product, `(α_ Z Y X).inv` goes from `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)`. -/
theorem homMap_associator_inv {m l j i : ComponentIndex R} (Z : m ⟶ l) (Y : l ⟶ j) (X : j ⟶ i) :
    ComponentIndex.homMap (Bicategory.associator Z Y X).inv =
      (MonoidalCategory.associator (ComponentIndex.homObj X) (ComponentIndex.homObj Y)
        (ComponentIndex.homObj Z)).hom :=
  rfl

/-- The unitor `X ⊗ U j ≅ X` of a 1-morphism `X` from `j` to `i` is the composite
`X ⊗ U j ⟶ X ⊗ 𝟙 ⟶ X` of the inclusion of `U j` into the unit object and the unit constraint
of `C`. -/
theorem homMap_leftUnitor_hom {j i : ComponentIndex R} (X : j ⟶ i) :
    ComponentIndex.homMap (Bicategory.leftUnitor X).hom =
      ComponentIndex.homObj X ◁ (R j).i ≫
        (MonoidalCategory.rightUnitor (ComponentIndex.homObj X)).hom :=
  rfl

/-- The unitor `U i ⊗ X ≅ X` of a 1-morphism `X` from `j` to `i` is the composite
`U i ⊗ X ⟶ 𝟙 ⊗ X ⟶ X` of the inclusion of `U i` into the unit object and the unit constraint
of `C`. -/
theorem homMap_rightUnitor_hom {j i : ComponentIndex R} (X : j ⟶ i) :
    ComponentIndex.homMap (Bicategory.rightUnitor X).hom =
      (R i).i ▷ ComponentIndex.homObj X ≫
        (MonoidalCategory.leftUnitor (ComponentIndex.homObj X)).hom :=
  rfl

/-- On an object `Z` of the component `C_ij` the two composites `Z ⊗ U j ⟶ Z ⊗ 𝟙 ⟶ Z` and
`U i ⊗ Z ⟶ 𝟙 ⊗ Z ⟶ Z` are isomorphisms. -/
theorem isIso_unitors_of_mem {i j : I} {Z : C}
    (hZ : componentSubcategory ((R i).r ≫ (R i).i) ((R j).r ≫ (R j).i) Z) :
    IsIso (Z ◁ (R j).i ≫ (MonoidalCategory.rightUnitor Z).hom) ∧
      IsIso ((R i).i ▷ Z ≫ (MonoidalCategory.leftUnitor Z).hom) := by
  let X : ComponentIndex.of R j ⟶ ComponentIndex.of R i := ⟨Z, hZ⟩
  exact ⟨((ObjectProperty.ι _).mapIso (Bicategory.leftUnitor X)).isIso_hom,
    ((ObjectProperty.ι _).mapIso (Bicategory.rightUnitor X)).isIso_hom⟩

/-- The unit object of `C` is a 1-morphism from `i` to `i` only if the idempotent of `i` is the
identity: in general the identity 1-morphism `U i` is not the unit object of `C`. -/
theorem exists_homObj_eq_unit_iff (i : ComponentIndex R) :
    (∃ X : i ⟶ i, ComponentIndex.homObj X = 𝟙_ C) ↔ (R i).r ≫ (R i).i = 𝟙 (𝟙_ C) := by
  constructor
  · rintro ⟨X, hX⟩
    exact ((ComponentSanity.unit_mem_iff _ _).1 (hX ▸ homObj_mem R X)).1
  · intro h
    exact exists_homObj_eq R (𝟙_ C) ((ComponentSanity.unit_mem_iff _ _).2 ⟨h, h⟩)

/-- Link with `componentMonoidalCategory`: the 1-morphisms from `i` to `i` are the objects of
the diagonal component of `U i`, and their composition is its tensor product, in the other
order. -/
theorem comp_eq_tensorObj (i : ComponentIndex R)
    (Y X : (componentSubcategory ((R i).r ≫ (R i).i)
      ((R i).r ≫ (R i).i)).FullSubcategory) :
    (show i ⟶ i from Y) ≫ (show i ⟶ i from X) = X ⊗ Y :=
  rfl

/-- Link with `componentMonoidalCategory`: the identity 1-morphism of `i` is the unit object of
the diagonal component of `U i`. -/
theorem id_eq_tensorUnit (i : ComponentIndex R) :
    (𝟙 i : i ⟶ i) = 𝟙_ (componentSubcategory ((R i).r ≫ (R i).i)
      ((R i).r ≫ (R i).i)).FullSubcategory :=
  rfl

end General

section OneObject

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- When the unit object is not decomposed, the family consisting of the unit object itself
gives a bicategory with one object in which every object of `C` is a 1-morphism: a monoidal
category seen as a bicategory with one object. -/
theorem exists_homObj_eq_of_refl (Z : C) :
    ∃ X : ComponentIndex.of (fun _ : PUnit.{w + 1} => Retract.refl (𝟙_ C)) PUnit.unit ⟶
      ComponentIndex.of _ PUnit.unit, ComponentIndex.homObj X = Z :=
  exists_homObj_eq _ Z (by
    rw [Retract.refl_i, Retract.refl_r, Category.comp_id]
    exact ComponentSanity.mem_id_id Z)

end OneObject

section Product

variable (C₁ : Type u) [Category.{v} C₁] [MonoidalCategory C₁] [Preadditive C₁]
  [MonoidalPreadditive C₁] [HasZeroObject C₁]
variable (C₂ : Type u) [Category.{v} C₂] [MonoidalCategory C₂] [Preadditive C₂]
  [MonoidalPreadditive C₂] [HasZeroObject C₂]

open ZeroObject ComponentCategorySanity

/-- The summand `(0, 𝟙_ C₂)` of the unit object `(𝟙_ C₁, 𝟙_ C₂)` of the direct sum `C₁ × C₂` of
two monoidal categories, with inclusion and retraction `(0, 𝟙)`. -/
noncomputable def sndRetract : Retract (((0 : C₁), 𝟙_ C₂) : C₁ × C₂) (𝟙_ (C₁ × C₂)) where
  i := Prod.mkHom (0 : (0 : C₁) ⟶ 𝟙_ C₁) (𝟙 (𝟙_ C₂))
  r := Prod.mkHom (0 : 𝟙_ C₁ ⟶ (0 : C₁)) (𝟙 (𝟙_ C₂))
  retract := by
    apply Prod.ext
    · exact (isZero_zero C₁).eq_of_src _ _
    · simp

omit [MonoidalPreadditive C₁] [Preadditive C₂] [MonoidalPreadditive C₂] [HasZeroObject C₂] in
/-- The idempotent of the summand `(0, 𝟙_ C₂)` is `(0, 𝟙)`. -/
theorem sndRetract_idem :
    (sndRetract C₁ C₂).r ≫ (sndRetract C₁ C₂).i = ComponentSanity.sndIdem C₁ C₂ := by
  apply Prod.ext
  · simp [sndRetract, ComponentSanity.sndIdem]
  · simp [sndRetract, ComponentSanity.sndIdem]

/-- The two summands `(𝟙_ C₁, 0)` and `(0, 𝟙_ C₂)` of the unit object of `C₁ × C₂`. -/
noncomputable def prodSummand : Bool → C₁ × C₂
  | true => (𝟙_ C₁, 0)
  | false => (0, 𝟙_ C₂)

/-- The two summands of the unit object of `C₁ × C₂` as retracts. -/
noncomputable def prodRetract : ∀ b : Bool, Retract (prodSummand C₁ C₂ b) (𝟙_ (C₁ × C₂))
  | true => fstRetract C₁ C₂
  | false => sndRetract C₁ C₂

/-- Example, a direct sum of two monoidal categories: in the bicategory of components of
`C₁ × C₂` every 1-morphism from the first object to the second is zero. -/
theorem prod_isZero_homObj_true_false
    (X : ComponentIndex.of (prodRetract C₁ C₂) true ⟶ ComponentIndex.of _ false) :
    IsZero (ComponentIndex.homObj X).1 ∧ IsZero (ComponentIndex.homObj X).2 := by
  have h := homObj_mem (prodRetract C₁ C₂) X
  change componentSubcategory ((sndRetract C₁ C₂).r ≫ (sndRetract C₁ C₂).i)
    ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i) _ at h
  rw [sndRetract_idem, fstRetract_idem] at h
  exact (ComponentSanity.prod_mem_snd_fst_iff _ _).1 h

/-- In the same example every 1-morphism from the second object to the first is zero. -/
theorem prod_isZero_homObj_false_true
    (X : ComponentIndex.of (prodRetract C₁ C₂) false ⟶ ComponentIndex.of _ true) :
    IsZero (ComponentIndex.homObj X).1 ∧ IsZero (ComponentIndex.homObj X).2 := by
  have h := homObj_mem (prodRetract C₁ C₂) X
  change componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
    ((sndRetract C₁ C₂).r ≫ (sndRetract C₁ C₂).i) _ at h
  rw [sndRetract_idem, fstRetract_idem] at h
  exact (ComponentSanity.prod_mem_fst_snd_iff _ _).1 h

omit [MonoidalPreadditive C₁] in
/-- In the same example the 1-morphisms from the first object to itself are the objects
`(X, Y)` of `C₁ × C₂` with `Y` zero: an object with `Y` non-zero is not a 1-morphism. -/
theorem prod_exists_homObj_eq_iff (X : C₁) (Y : C₂) :
    (∃ Z : ComponentIndex.of (prodRetract C₁ C₂) true ⟶ ComponentIndex.of _ true,
      ComponentIndex.homObj Z = (X, Y)) ↔ IsZero Y := by
  constructor
  · rintro ⟨Z, hZ⟩
    have h := homObj_mem (prodRetract C₁ C₂) Z
    rw [hZ] at h
    exact (fstRetract_mem_iff C₁ C₂ X Y).1 h
  · intro hY
    exact exists_homObj_eq (prodRetract C₁ C₂) (X, Y) ((fstRetract_mem_iff C₁ C₂ X Y).2 hY)

end Product

section Multitensor

open PrimitiveUnitIdempotent

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C]

/-- The inclusion of the summand `𝟙ₚ` into the unit object and the projection onto it factor
`p`: the summand is the image of `p`. -/
theorem unitSummandRetract_r_comp_i (p : PrimitiveUnitIdempotent k C) :
    (unitSummandRetract p).r ≫ (unitSummandRetract p).i = p.1 :=
  have := IsMultitensor.hasImages k C
  Limits.image.fac _

/-- The identity 1-morphism of `p` is the image `𝟙ₚ` of `p`: the unit object projects onto it
by an epimorphism, it includes into the unit object by a monomorphism, and the composite of
the projection and the inclusion is `p`. -/
theorem exists_epi_mono_homObj_id (p : PrimitiveUnitIdempotent k C) :
    ∃ (π : 𝟙_ C ⟶ homObj (𝟙 p)) (ι : homObj (𝟙 p) ⟶ 𝟙_ C), Epi π ∧ Mono ι ∧ π ≫ ι = p.1 :=
  ⟨(unitSummandRetract p).r, (unitSummandRetract p).i,
    inferInstanceAs (Epi (unitSummandRetract p).r),
    inferInstanceAs (Mono (unitSummandRetract p).i), unitSummandRetract_r_comp_i p⟩

/-- The identity 1-morphism of `p` does not depend on the image that is chosen: every direct
summand of the unit object with idempotent `p` is isomorphic to it, compatibly with the
inclusions into the unit object. -/
theorem exists_iso_homObj_id (p : PrimitiveUnitIdempotent k C) {U : C} (R : Retract U (𝟙_ C))
    (hR : R.r ≫ R.i = p.1) :
    ∃ e : U ≅ homObj (𝟙 p), e.hom ≫ (unitSummandRetract p).i = R.i := by
  have hp := unitSummandRetract_r_comp_i p
  have hr := (unitSummandRetract p).retract
  change ∃ e : U ≅ unitSummand p, e.hom ≫ (unitSummandRetract p).i = R.i
  generalize unitSummandRetract p = S at hp hr
  refine ⟨⟨R.i ≫ S.r, S.i ≫ R.r, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, reassoc_of% hp, ← hR, Category.assoc, R.retract, Category.comp_id,
      R.retract]
  · rw [Category.assoc, ← Category.assoc R.r, hR, ← hp, Category.assoc, S.retract_assoc,
      S.retract]
  · rw [Category.assoc, hp, ← hR, R.retract_assoc]

/-- The 1-morphisms from `j` to `i` are the objects of the component `C_ij`: the objects of `C`
on which `pᵢ` acts as the identity from the left and `pⱼ` from the right. -/
theorem exists_homObj_eq_iff_mem {j i : PrimitiveUnitIdempotent k C} (Z : C) :
    (∃ X : j ⟶ i, homObj X = Z) ↔ componentSubcategory (i.1 : 𝟙_ C ⟶ 𝟙_ C) j.1 Z := by
  rw [← unitSummandRetract_r_comp_i i, ← unitSummandRetract_r_comp_i j]
  exact ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun hZ => ⟨⟨Z, hZ⟩, rfl⟩⟩

/-- The 1-morphisms from `j` to `i` are the objects of `C` isomorphic to `𝟙ᵢ ⊗ Y ⊗ 𝟙ⱼ` for some
object `Y` of `C`, where `𝟙ᵢ` and `𝟙ⱼ` are the identity 1-morphisms of `i` and `j`: the
component `𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`. -/
theorem exists_homObj_eq_iff_exists_iso {j i : PrimitiveUnitIdempotent k C} (Z : C) :
    (∃ X : j ⟶ i, homObj X = Z) ↔
      ∃ Y : C, Nonempty (Z ≅ homObj (𝟙 i) ⊗ Y ⊗ homObj (𝟙 j)) := by
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨homObj X, ⟨(ObjectProperty.ι _).mapIso
      ((Bicategory.rightUnitor X).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.leftUnitor X).symm (𝟙 i))⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    have hY : componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) Y := ComponentSanity.mem_id_id Y
    have h := componentSubcategory_tensor (componentSubcategory_retract (unitSummandRetract i))
      (componentSubcategory_tensor hY (componentSubcategory_retract (unitSummandRetract j)))
    exact ⟨⟨Z, (componentSubcategory _ _).prop_of_iso e.symm h⟩, rfl⟩

/-- The 2-morphisms between two 1-morphisms are the morphisms of `C` between the underlying
objects. -/
theorem homMap_bijective' {j i : PrimitiveUnitIdempotent k C} (X Y : j ⟶ i) :
    Function.Bijective (homMap : (X ⟶ Y) → (homObj X ⟶ homObj Y)) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- Vertical composition of 2-morphisms and the identity 2-morphisms are the composition and
the identities of `C`. -/
theorem homMap_comp_and_id {j i : PrimitiveUnitIdempotent k C} {X Y Z : j ⟶ i} (f : X ⟶ Y)
    (g : Y ⟶ Z) : homMap (f ≫ g) = homMap f ≫ homMap g ∧ homMap (𝟙 X) = 𝟙 (homObj X) :=
  ⟨rfl, rfl⟩

/-- Horizontal composition: the composite of `Y : l ⟶ j` and `X : j ⟶ i` is `X ⊗ Y`, and the
horizontal composite of 2-morphisms `g : Y ⟶ Y'` and `f : X ⟶ X'` is `f ⊗ g`. -/
theorem homObj_comp_and_homMap {l j i : PrimitiveUnitIdempotent k C} {Y Y' : l ⟶ j}
    {X X' : j ⟶ i} (g : Y ⟶ Y') (f : X ⟶ X') :
    homObj (Y ≫ X) = homObj X ⊗ homObj Y ∧ homMap (g ▷ X ≫ Y' ◁ f) = homMap f ⊗ₘ homMap g :=
  ⟨rfl, (tensorHom_def' f.hom g.hom).symm⟩

/-- The associator is the associativity constraint of `C`: with composition read as the tensor
product, `(α_ Z Y X).inv` goes from `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)`. -/
theorem homMap_associator_inv' {m l j i : PrimitiveUnitIdempotent k C} (Z : m ⟶ l) (Y : l ⟶ j)
    (X : j ⟶ i) :
    homMap (Bicategory.associator Z Y X).inv =
      (MonoidalCategory.associator (homObj X) (homObj Y) (homObj Z)).hom :=
  rfl

/-- The unitors of a 1-morphism `X` from `j` to `i` are the composites `X ⊗ 𝟙ⱼ ⟶ X ⊗ 𝟙 ⟶ X` and
`𝟙ᵢ ⊗ X ⟶ 𝟙 ⊗ X ⟶ X` of the inclusions of `𝟙ⱼ` and `𝟙ᵢ` into the unit object and the unit
constraints of `C`. -/
theorem homMap_unitor_hom {j i : PrimitiveUnitIdempotent k C} (X : j ⟶ i) :
    homMap (Bicategory.leftUnitor X).hom =
        homObj X ◁ (unitSummandRetract j).i ≫ (MonoidalCategory.rightUnitor (homObj X)).hom ∧
      homMap (Bicategory.rightUnitor X).hom =
        (unitSummandRetract i).i ▷ homObj X ≫ (MonoidalCategory.leftUnitor (homObj X)).hom :=
  ⟨rfl, rfl⟩

end Multitensor

section Vec

open PrimitiveUnitIdempotent

variable (k : Type u) [Field k] [IsAlgClosed k]

attribute [local instance] fgModuleCat_isMultitensor

/-- Example, a tensor category: the bicategory of the category of finite dimensional vector
spaces has one object, the identity of the unit object, and every finite dimensional vector
space is a 1-morphism from it to itself: a tensor category is a bicategory with one object. -/
theorem fgModuleCat_eq_and_exists_homObj_eq :
    (∀ p q : PrimitiveUnitIdempotent k (FGModuleCat.{u} k), p = q) ∧
      ∀ (p : PrimitiveUnitIdempotent k (FGModuleCat.{u} k)) (V : FGModuleCat.{u} k),
        ∃ X : p ⟶ p, homObj X = V := by
  have h1 : ∀ p : PrimitiveUnitIdempotent k (FGModuleCat.{u} k),
      p.1 = 𝟙 (𝟙_ (FGModuleCat.{u} k)) := fun p =>
    (fgModuleCat_unit_end_eq_zero_or_eq_id k p.1 p.2.isIdempotentElem.eq).resolve_left
      p.2.ne_zero
  refine ⟨fun p q => Subtype.ext ((h1 p).trans (h1 q).symm), fun p V => ?_⟩
  refine (exists_homObj_eq_iff_mem V).2 ?_
  rw [h1 p]
  exact ComponentSanity.mem_id_id V

/-- In the same example the identity of the unit object is a primitive idempotent, so that the
bicategory does have an object. -/
theorem fgModuleCat_nonempty : Nonempty (PrimitiveUnitIdempotent k (FGModuleCat.{u} k)) :=
  ⟨⟨𝟙 (𝟙_ (FGModuleCat.{u} k)), IsIdempotentElem.one, fgModuleCat_id_unit_ne_zero k,
    fun f g _ _ hfg _ _ => (fgModuleCat_unit_end_eq_zero_or_eq_zero k g f hfg).symm⟩⟩

end Vec

section Pair

open PrimitiveUnitIdempotent

variable (k : Type) [Field k] [IsAlgClosed k]

attribute [local instance] pairFGModuleCat_isMultitensor

/-- The idempotent `(1, 0)` or `(0, 1)` of the unit pair `(k, k)` of vector spaces, as an object
of the bicategory of the category of pairs of finite dimensional vector spaces. -/
noncomputable def pairObj (j : WalkingPair) :
    PrimitiveUnitIdempotent k (Discrete WalkingPair ⥤ FGModuleCat.{0} k) :=
  ⟨pairUnitIdempotent j, pairUnitIdempotent_comp_self k j, pairUnitIdempotent_ne_zero k j,
    fun f g hf hg _ hgf hsum => pairUnitIdempotent_eq_zero_or_eq_zero k j f g hf hg hgf hsum⟩

/-- Example, a multitensor category that is not a tensor category: the bicategory of the
category of pairs of finite dimensional vector spaces has exactly the two objects `(1, 0)` and
`(0, 1)`, and the identity 1-morphism of each is the corresponding pair `(k, 0)` or `(0, k)`, up
to isomorphism. -/
theorem pair_exists_eq_pairUnitIdempotent
    (p : PrimitiveUnitIdempotent k (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ∃ j, p.1 = pairUnitIdempotent j ∧ Nonempty (homObj (𝟙 p) ≅ pairUnitSummand k j) := by
  obtain ⟨j, hj⟩ := exists_idem_eq_pairUnitIdempotent k
    { idem := p.1
      idem_comp_idem := p.2.isIdempotentElem.eq
      idem_ne_zero := p.2.ne_zero
      eq_zero_or_eq_zero := fun e f he hf hef hfe hsum =>
        p.2.eq_zero_or_eq_zero e f he hf hfe hef hsum
      obj := Limits.image (p.1 : 𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k) ⟶ 𝟙_ _)
      π := Limits.factorThruImage _
      ι := Limits.image.ι _
      epi_π := inferInstance
      mono_ι := inferInstance
      π_comp_ι := Limits.image.fac _ }
  obtain ⟨e, -⟩ := exists_iso_homObj_id p
    ⟨pairUnitSummandι k j, pairUnitSummandπ k j, pairUnitSummandι_comp_π k j⟩
    ((pairUnitSummandπ_comp_ι k j).trans hj.symm)
  exact ⟨j, hj, ⟨e.symm⟩⟩

/-- In the same example the two idempotents are different objects of the bicategory. -/
theorem pairObj_injective : Function.Injective (pairObj k) := by
  intro j l h
  by_contra hjl
  have h1 : pairUnitIdempotent (C := FGModuleCat.{0} k) j = pairUnitIdempotent l :=
    congrArg Subtype.val h
  have h2 := pairUnitIdempotent_comp_self k j
  rw [show pairUnitIdempotent (C := FGModuleCat.{0} k) j ≫ pairUnitIdempotent j =
    pairUnitIdempotent j ≫ pairUnitIdempotent l by rw [← h1],
    pairUnitIdempotent_comp_of_ne hjl] at h2
  exact pairUnitIdempotent_ne_zero k j h2.symm

/-- In the same example the bicategory has exactly two objects, and the 1-morphisms between
two different objects are zero: the category of pairs is the direct sum of its two diagonal
components. -/
theorem pair_nonempty_equiv_and_isZero_homObj_of_ne :
    Nonempty (PrimitiveUnitIdempotent k (Discrete WalkingPair ⥤ FGModuleCat.{0} k) ≃
        WalkingPair) ∧
      ∀ {p q : PrimitiveUnitIdempotent k (Discrete WalkingPair ⥤ FGModuleCat.{0} k)}, p ≠ q →
        ∀ X : p ⟶ q, IsZero (homObj X) := by
  refine ⟨⟨(Equiv.ofBijective (pairObj k) ⟨pairObj_injective k, fun p => ?_⟩).symm⟩,
    fun {p q} hpq X => ?_⟩
  · obtain ⟨j, hj, -⟩ := pair_exists_eq_pairUnitIdempotent k p
    exact ⟨j, Subtype.ext hj.symm⟩
  obtain ⟨j, hj, -⟩ := pair_exists_eq_pairUnitIdempotent k p
  obtain ⟨l, hl, -⟩ := pair_exists_eq_pairUnitIdempotent k q
  have hjl : j ≠ l := fun h => hpq (Subtype.ext (by rw [hj, hl, h]))
  have h := (exists_homObj_eq_iff_mem (homObj X)).1 ⟨X, rfl⟩
  rw [hj, hl, componentSubcategory_pairUnitIdempotent_iff] at h
  generalize homObj X = Z at h
  refine (Functor.isZero_iff _).2 fun a => ?_
  obtain ⟨a⟩ := a
  cases j <;> cases l <;> cases a <;>
    first | exact absurd rfl hjl | exact h.1 | exact h.2

/-- In the same example the 1-morphisms from the object `(1, 0)` to itself are the pairs whose
second vector space is zero. -/
theorem pair_exists_homObj_eq_iff (Z : Discrete WalkingPair ⥤ FGModuleCat.{0} k) :
    (∃ X : pairObj k .left ⟶ pairObj k .left, homObj X = Z) ↔ IsZero (Z.obj ⟨.right⟩) := by
  have h : (pairObj k .left).1 = pairUnitIdempotent .left := rfl
  rw [exists_homObj_eq_iff_mem, h, componentSubcategory_pairUnitIdempotent_iff]
  exact and_self_iff

end Pair

section VecG

open PrimitiveUnitIdempotent

variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- In an algebra over a field that consists of the scalars, the only primitive idempotent is
`1`. -/
theorem isPrimitiveIdempotentElem_iff_eq_one {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : Function.Bijective (algebraMap k A)) (e : A) : IsPrimitiveIdempotentElem e ↔ e = 1 := by
  have key : ∀ f : A, IsIdempotentElem f → f = 0 ∨ f = 1 := fun f hf => by
    obtain ⟨c, rfl⟩ := h.2 f
    have hc : IsIdempotentElem c := h.1 (by rw [map_mul]; exact hf.eq)
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (map_one _)
  have h1 : (1 : A) ≠ 0 := fun h0 =>
    one_ne_zero (h.1 (by rw [map_one, map_zero, h0]) : (1 : k) = 0)
  constructor
  · exact fun he => (key e he.isIdempotentElem).resolve_left he.ne_zero
  · rintro rfl
    refine ⟨IsIdempotentElem.one, h1, fun f g hf hg hfg _ hsum => ?_⟩
    rcases key f hf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [← one_mul g, hfg])

/-- Example, graded vector spaces of a finite group `G`: the bicategory of `Vec_G^ω` has one
object, each one-dimensional object `δ_g` is a 1-morphism from it to itself, and these compose
by the multiplication of `G`: the composite of `δ_h` followed by `δ_g` is `δ_{gh}`, in this
order. -/
theorem vecG_eq_and_exists_homObj_eq_and_comp :
    (Nonempty (PrimitiveUnitIdempotent k (VecG k ω)) ∧
        ∀ p q : PrimitiveUnitIdempotent k (VecG k ω), p = q) ∧
      (∀ (p : PrimitiveUnitIdempotent k (VecG k ω)) (g : G),
        ∃ X : p ⟶ p, homObj X = VecG.single k ω g) ∧
      ∀ (p : PrimitiveUnitIdempotent k (VecG k ω)) (X Y : p ⟶ p) (g h : G),
        Nonempty (homObj X ≅ VecG.single k ω g) → Nonempty (homObj Y ≅ VecG.single k ω h) →
          Nonempty (homObj (Y ≫ X) ≅ VecG.single k ω (g * h)) := by
  have h1 : ∀ e : End (𝟙_ (VecG k ω)), IsPrimitiveIdempotentElem e ↔ e = 1 :=
    isPrimitiveIdempotentElem_iff_eq_one VecG.unit_end
  refine ⟨⟨⟨⟨1, (h1 1).2 rfl⟩⟩, fun p q => Subtype.ext (((h1 p.1).1 p.2).trans
    ((h1 q.1).1 q.2).symm)⟩, fun p g => ?_, fun p X Y g h ⟨eX⟩ ⟨eY⟩ => ?_⟩
  · refine (exists_homObj_eq_iff_mem _).2 ?_
    rw [(h1 p.1).1 p.2]
    exact ComponentSanity.mem_id_id _
  · obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
    exact ⟨(eX ⊗ᵢ eY) ≪≫ e⟩

end VecG

section Decomposition

open PrimitiveUnitIdempotent

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C]

/-- Different objects of the bicategory are orthogonal idempotents: `pᵢ pⱼ = 0` for `i ≠ j`. -/
theorem comp_eq_zero_of_ne {p q : PrimitiveUnitIdempotent k C} (h : p ≠ q) :
    (p.1 : 𝟙_ C ⟶ 𝟙_ C) ≫ q.1 = 0 :=
  IsPrimitiveIdempotentElem.mul_eq_zero_of_ne q.2 p.2 (unit_end_comm _ _)
    fun h' => h (Subtype.ext h'.symm)

/-- 1-morphisms that do not meet compose to zero: for a 1-morphism `X` from `j` and a
1-morphism `Y` into an object `j'` other than `j`, the tensor product `X ⊗ Y` is a zero object.
In particular `𝟙ᵢ ⊗ 𝟙ⱼ` is zero for two different objects `i` and `j`. -/
theorem isZero_homObj_tensor_homObj_of_ne {i j j' l : PrimitiveUnitIdempotent k C} (X : j ⟶ i)
    (Y : l ⟶ j') (h : j ≠ j') : IsZero (homObj X ⊗ homObj Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hX : homObj X ◁ (j.1 : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 _ :=
    ((exists_homObj_eq_iff_mem (homObj X)).1 ⟨X, rfl⟩).2
  have hY : (j'.1 : 𝟙_ C ⟶ 𝟙_ C) ▷ homObj Y = 𝟙 _ :=
    ((exists_homObj_eq_iff_mem (homObj Y)).1 ⟨Y, rfl⟩).1
  have e1 : homObj X ◁ (j.1 : 𝟙_ C ⟶ 𝟙_ C) ▷ homObj Y = 𝟙 _ := by
    have h1 := whisker_assoc (homObj X) (j.1 : 𝟙_ C ⟶ 𝟙_ C) (homObj Y)
    rw [hX, MonoidalCategory.id_whiskerRight] at h1
    rw [← cancel_epi (α_ (homObj X) (𝟙_ C) (homObj Y)).hom,
      ← cancel_mono (α_ (homObj X) (𝟙_ C) (homObj Y)).inv, Category.assoc, ← h1,
      Category.comp_id, Iso.hom_inv_id]
  have e3 : 𝟙 (homObj X ⊗ 𝟙_ C ⊗ homObj Y) = 0 :=
    calc 𝟙 (homObj X ⊗ 𝟙_ C ⊗ homObj Y)
        = homObj X ◁ (j.1 : 𝟙_ C ⟶ 𝟙_ C) ▷ homObj Y ≫
            homObj X ◁ (j'.1 : 𝟙_ C ⟶ 𝟙_ C) ▷ homObj Y := by
          rw [e1, hY, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = homObj X ◁ ((j.1 : 𝟙_ C ⟶ 𝟙_ C) ≫ j'.1) ▷ homObj Y := by
          rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      _ = 0 := by
          rw [comp_eq_zero_of_ne h, MonoidalPreadditive.zero_whiskerRight,
            MonoidalPreadditive.whiskerLeft_zero]
  exact ((IsZero.iff_id_eq_zero _).2 e3).of_iso (whiskerLeftIso (homObj X) (λ_ (homObj Y)).symm)

/-- The objects of the bicategory are the components of the unit object: an object `p` gives
the component with idempotent `p` whose object is the identity 1-morphism `𝟙ₚ`. -/
theorem exists_unitComponent (p : PrimitiveUnitIdempotent k C) :
    ∃ c : UnitComponent C, c.idem = p.1 ∧ c.obj = homObj (𝟙 p) :=
  ⟨{  idem := p.1
      idem_comp_idem := p.2.isIdempotentElem.eq
      idem_ne_zero := p.2.ne_zero
      eq_zero_or_eq_zero := fun e f he hf hef hfe hs =>
        p.2.eq_zero_or_eq_zero e f he hf hfe hef hs
      obj := homObj (𝟙 p)
      π := (unitSummandRetract p).r
      ι := (unitSummandRetract p).i
      epi_π := inferInstanceAs (Epi (unitSummandRetract p).r)
      mono_ι := inferInstanceAs (Mono (unitSummandRetract p).i)
      π_comp_ι := unitSummandRetract_r_comp_i p }, rfl, rfl⟩

/-- Conversely the idempotent of every component of the unit object is an object `p` of the
bicategory, and the object of the component is isomorphic to the identity 1-morphism `𝟙ₚ`. -/
theorem exists_eq_idem (c : UnitComponent C) :
    ∃ p : PrimitiveUnitIdempotent k C, p.1 = c.idem ∧ Nonempty (c.obj ≅ homObj (𝟙 p)) := by
  let p : PrimitiveUnitIdempotent k C := ⟨c.idem, c.idem_comp_idem, c.idem_ne_zero,
    fun f g hf hg hfg hgf hs => c.eq_zero_or_eq_zero f g hf hg hgf hfg hs⟩
  obtain ⟨e, -⟩ := exists_iso_homObj_id p c.retract c.π_comp_ι
  exact ⟨p, rfl, ⟨e⟩⟩

/-- The inclusion of the summand `𝟙ₚ` followed by the projection onto another summand `𝟙_q` is
zero. -/
theorem unitSummandRetract_i_comp_r_of_ne {p q : PrimitiveUnitIdempotent k C} (h : p ≠ q) :
    (unitSummandRetract p).i ≫ (unitSummandRetract q).r = 0 := by
  have h0 := comp_eq_zero_of_ne h
  rw [← unitSummandRetract_r_comp_i p, ← unitSummandRetract_r_comp_i q] at h0
  have h2 := congrArg (fun t => (unitSummandRetract p).i ≫ t ≫ (unitSummandRetract q).r) h0
  simpa [Retract.retract_assoc] using h2

/-- The bicategory has finitely many objects, they add up to the identity of the unit object,
and the unit object is the direct sum of the identity 1-morphisms `𝟙ᵢ`. -/
theorem exists_fintype_sum_eq_id_and_isBilimit :
    ∃ _ : Fintype (PrimitiveUnitIdempotent k C),
      ∑ p : PrimitiveUnitIdempotent k C, (p.1 : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 (𝟙_ C) ∧
        ∃ b : Bicone fun p : PrimitiveUnitIdempotent k C => homObj (𝟙 p),
          b.pt = 𝟙_ C ∧ Nonempty b.IsBilimit := by
  classical
  have : Module.Finite k (End (𝟙_ C)) := IsLocallyFinite.finite_hom (𝟙_ C) (𝟙_ C)
  obtain ⟨hfin, hs⟩ := IsPrimitiveIdempotentElem.exists_fintype_sum_eq_one k
    (A := End (𝟙_ C)) fun a b => unit_end_comm b a
  let _ : Fintype (PrimitiveUnitIdempotent k C) := hfin
  have hs' : ∑ p : PrimitiveUnitIdempotent k C, (p.1 : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 (𝟙_ C) := hs
  refine ⟨inferInstance, hs', ⟨𝟙_ C, fun p => (unitSummandRetract p).r,
    fun p => (unitSummandRetract p).i, fun p q => ?_⟩, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · split_ifs with hpq
    · subst hpq
      exact (unitSummandRetract p).retract
    · exact unitSummandRetract_i_comp_r_of_ne hpq
  · exact (Finset.sum_congr rfl fun p _ => unitSummandRetract_r_comp_i p).trans hs'

/-- Every object `X` of `C` is the direct sum of the objects `𝟙ᵢ ⊗ X ⊗ 𝟙ⱼ`, over the pairs of
objects `i`, `j` of the bicategory; the summand at `(i, j)` is a 1-morphism from `j` to `i`. So
`C` is the direct sum of its components `C_ij`. -/
theorem exists_isBilimit_homObj_id_tensor (X : C) :
    ∃ (_ : Fintype (PrimitiveUnitIdempotent k C))
      (b : Bicone fun ij : PrimitiveUnitIdempotent k C × PrimitiveUnitIdempotent k C =>
        homObj (𝟙 ij.1) ⊗ X ⊗ homObj (𝟙 ij.2)),
      b.pt = X ∧ Nonempty b.IsBilimit := by
  suffices h : ∃ (_ : Fintype (PrimitiveUnitIdempotent k C))
      (b : Bicone fun ij : PrimitiveUnitIdempotent k C × PrimitiveUnitIdempotent k C =>
        unitSummand ij.1 ⊗ X ⊗ unitSummand ij.2), b.pt = X ∧ Nonempty b.IsBilimit from h
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨hfin, hs, -⟩ := exists_fintype_sum_eq_id_and_isBilimit (k := k) (C := C)
  let u : 𝟙_ C ⊗ X ⊗ 𝟙_ C ≅ X := λ_ (X ⊗ 𝟙_ C) ≪≫ ρ_ X
  refine ⟨hfin, ⟨X,
    fun ij => u.inv ≫ ((unitSummandRetract ij.1).r ⊗ₘ X ◁ (unitSummandRetract ij.2).r),
    fun ij => ((unitSummandRetract ij.1).i ⊗ₘ X ◁ (unitSummandRetract ij.2).i) ≫ u.hom,
    fun ij ij' => ?_⟩, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp]
    split_ifs with h
    · subst h
      rw [(unitSummandRetract ij.1).retract, (unitSummandRetract ij.2).retract,
        MonoidalCategory.whiskerLeft_id, tensorHom_id, MonoidalCategory.id_whiskerRight]
      rfl
    · by_cases h1 : ij.1 = ij'.1
      · have h2 : ij.2 ≠ ij'.2 := fun h2 => h (Prod.ext h1 h2)
        rw [unitSummandRetract_i_comp_r_of_ne h2, MonoidalPreadditive.whiskerLeft_zero,
          MonoidalPreadditive.tensor_zero]
      · rw [unitSummandRetract_i_comp_r_of_ne h1, MonoidalPreadditive.zero_tensor]
  · have key : ∀ ij : PrimitiveUnitIdempotent k C × PrimitiveUnitIdempotent k C,
        (u.inv ≫ ((unitSummandRetract ij.1).r ⊗ₘ X ◁ (unitSummandRetract ij.2).r)) ≫
            ((unitSummandRetract ij.1).i ⊗ₘ X ◁ (unitSummandRetract ij.2).i) ≫ u.hom =
          u.inv ≫ ((ij.1.1 : 𝟙_ C ⟶ 𝟙_ C) ⊗ₘ X ◁ (ij.2.1 : 𝟙_ C ⟶ 𝟙_ C)) ≫ u.hom := fun ij => by
      rw [Category.assoc, tensorHom_comp_tensorHom_assoc, ← MonoidalCategory.whiskerLeft_comp,
        unitSummandRetract_r_comp_i, unitSummandRetract_r_comp_i]
    calc ∑ ij : PrimitiveUnitIdempotent k C × PrimitiveUnitIdempotent k C,
          (u.inv ≫ ((unitSummandRetract ij.1).r ⊗ₘ X ◁ (unitSummandRetract ij.2).r)) ≫
            ((unitSummandRetract ij.1).i ⊗ₘ X ◁ (unitSummandRetract ij.2).i) ≫ u.hom
        = ∑ ij : PrimitiveUnitIdempotent k C × PrimitiveUnitIdempotent k C,
            u.inv ≫ ((ij.1.1 : 𝟙_ C ⟶ 𝟙_ C) ⊗ₘ X ◁ (ij.2.1 : 𝟙_ C ⟶ 𝟙_ C)) ≫ u.hom :=
          Finset.sum_congr rfl fun ij _ => key ij
      _ = u.inv ≫ ((∑ i : PrimitiveUnitIdempotent k C, (i.1 : 𝟙_ C ⟶ 𝟙_ C)) ⊗ₘ
            X ◁ ∑ j : PrimitiveUnitIdempotent k C, (j.1 : 𝟙_ C ⟶ 𝟙_ C)) ≫ u.hom := by
          rw [Fintype.sum_prod_type]
          simp only [sum_tensor, whiskerLeft_sum, tensor_sum, Preadditive.comp_sum,
            Preadditive.sum_comp]
          exact Finset.sum_comm
      _ = 𝟙 X := by
          rw [hs, MonoidalCategory.whiskerLeft_id, tensorHom_id, MonoidalCategory.id_whiskerRight,
            Category.id_comp, Iso.inv_hom_id]

end Decomposition

end ComponentBicategorySanity

end TensorCat
