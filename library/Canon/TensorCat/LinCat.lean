/-
The 2-category whose objects are finite linear categories over a fixed field.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.Basic
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The 2-category of finite linear categories

Over a field `𝕜`, finite linear abelian categories, right exact linear functors and natural
transformations make up a 2-category. It is the target of the functor that takes a
finite-dimensional algebra to its finite-dimensional modules.

## Main definitions

* `TensorCat.LinCat 𝕜`: finite `𝕜`-linear abelian categories, which are the objects.
* `TensorCat.LinCat.Hom C D`: right exact linear functors, which are the 1-morphisms.
* `TensorCat.LinCat.bicategory`: the resulting 2-category, whose operations are those of functors.
-/

namespace TensorCat

open CategoryTheory Bicategory CategoryTheory.Limits

universe w v u

variable (𝕜 : Type w) [Field 𝕜]

set_option linter.checkUnivs
  false in
/-- An object of the 2-category of finite linear categories over `𝕜`: an abelian `𝕜`-linear category
with finite-dimensional morphism spaces, objects of finite length, enough projectives, and finitely
many simple objects up to isomorphism. The 1-morphisms between two of these are the right exact
linear functors, and the 2-morphisms are all natural transformations.

See more: bdsv-modular-categories-bordism p.58 -/
structure LinCat where
  /-- The underlying type of objects. -/
  carrier : Type u
  /-- The category structure on the objects. -/
  [category :
    Category.{v} carrier]
  /-- The abelian group structure on morphisms, with biadditive composition. -/
  [preadditive :
    Preadditive carrier]
  /-- The `𝕜`-module structure on morphisms, with bilinear composition. -/
  [linear :
    Linear 𝕜 carrier]
  /-- The category is abelian and satisfies the finiteness conditions. -/
  [isFiniteAbelian :
    IsFiniteAbelian 𝕜 carrier]

namespace LinCat

variable {𝕜}

instance : CoeSort (LinCat.{w, v, u} 𝕜) (Type u) where
  coe := carrier

variable (C D : LinCat.{w, v, u} 𝕜)

instance instCategory : Category.{v} C := C.category

instance instPreadditive : Preadditive C := C.preadditive

instance instLinear : Linear 𝕜 C := C.linear

instance instIsFiniteAbelian : IsFiniteAbelian 𝕜 C := C.isFiniteAbelian

/-- A 1-morphism from `C` to `D` is a right exact linear functor, that is, a functor which is
`𝕜`-linear on morphisms and preserves finite colimits.

See more: bdsv-modular-categories-bordism p.58 -/
structure Hom where
  /-- The underlying functor. -/
  functor : C ⥤ D
  /-- The underlying functor is linear and right exact. -/
  isRightExactLinear :
    IsRightExactLinear 𝕜 functor

variable {C D}

/-- A 2-morphism from `P` to `Q` is an arbitrary natural transformation of the underlying
functors. -/
@[ext]
structure Hom₂ (P Q : Hom C D) where
  /-- The underlying natural transformation. -/
  natTrans : P.functor ⟶ Q.functor

variable (C D) in
/-- For fixed `C` and `D`, the 1-morphisms and 2-morphisms form a category, with natural
transformations composed vertically. -/
instance Hom.category : Category (Hom C D) where
  Hom P Q := Hom₂ P Q
  id P := ⟨𝟙 P.functor⟩
  comp φ ψ := ⟨φ.natTrans ≫ ψ.natTrans⟩

/-- A natural isomorphism of underlying functors gives an isomorphism of 1-morphisms. -/
def Hom.isoMk {F G : Hom C D} (i : F.functor ≅ G.functor) : F ≅ G where
  hom := ⟨i.hom⟩
  inv := ⟨i.inv⟩
  hom_inv_id := by
    refine Hom₂.ext ?_
    exact i.hom_inv_id
  inv_hom_id := by
    refine Hom₂.ext ?_
    exact i.inv_hom_id

/-- Identities and composition of 1-morphisms, both inherited from functors. -/
instance categoryStruct :
    CategoryStruct.{max u v} (LinCat.{w, v, u} 𝕜) where
  Hom := Hom
  id C := ⟨𝟭 C, isRightExactLinear_id⟩
  comp P Q := ⟨P.functor ⋙ Q.functor, P.isRightExactLinear.comp Q.isRightExactLinear⟩

variable (C) in
/-- The functor underlying an identity 1-morphism is the identity functor. -/
theorem id_functor : (𝟙 C : Hom C C).functor = 𝟭 C := rfl

/-- The functor underlying a composite 1-morphism is the composite of the functors. -/
theorem comp_functor {E : LinCat.{w, v, u} 𝕜} (P : C ⟶ D) (Q : D ⟶ E) :
    (P ≫ Q).functor = P.functor ⋙ Q.functor := rfl

/-- The transformation underlying an identity 2-morphism is the identity transformation. -/
theorem id_natTrans (P : Hom C D) : (𝟙 P : Hom₂ P P).natTrans = 𝟙 P.functor := rfl

/-- The transformation underlying a vertical composite is the composite of the transformations. -/
theorem comp_natTrans {P Q R : Hom C D} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    (φ ≫ ψ).natTrans = φ.natTrans ≫ ψ.natTrans := rfl

/-- The 2-category of finite linear categories over `𝕜`, right exact linear functors and natural
transformations. Its whiskerings, associators and unitors are those of functors, so that every
axiom reduces to an equation between components.

See more: bdsv-modular-categories-bordism p.58 -/
instance bicategory :
    Bicategory.{max u v, max u v} (LinCat.{w, v, u} 𝕜) where
  homCategory C D := Hom.category C D
  whiskerLeft P _ _ φ := ⟨Functor.whiskerLeft P.functor φ.natTrans⟩
  whiskerRight φ Q := ⟨Functor.whiskerRight φ.natTrans Q.functor⟩
  associator P Q R := Hom.isoMk (Functor.associator P.functor Q.functor R.functor)
  leftUnitor P := Hom.isoMk (Functor.leftUnitor P.functor)
  rightUnitor P := Hom.isoMk (Functor.rightUnitor P.functor)
  whiskerLeft_id _ _ := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    rfl
  whiskerLeft_comp _ _ _ _ _ _ := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    rfl
  id_whiskerLeft φ := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change φ.natTrans.app x = 𝟙 _ ≫ φ.natTrans.app x ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp]
  comp_whiskerLeft P Q _ _ φ := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change φ.natTrans.app (Q.functor.obj (P.functor.obj x)) =
      𝟙 _ ≫ φ.natTrans.app (Q.functor.obj (P.functor.obj x)) ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp]
  id_whiskerRight P Q := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    exact Q.functor.map_id (P.functor.obj x)
  comp_whiskerRight φ ψ R := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    exact R.functor.map_comp (φ.natTrans.app x) (ψ.natTrans.app x)
  whiskerRight_id φ := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change φ.natTrans.app x = 𝟙 _ ≫ φ.natTrans.app x ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp]
  whiskerRight_comp φ Q R := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change R.functor.map (Q.functor.map (φ.natTrans.app x)) =
      𝟙 _ ≫ R.functor.map (Q.functor.map (φ.natTrans.app x)) ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp]
  whisker_assoc P _ _ φ R := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change R.functor.map (φ.natTrans.app (P.functor.obj x)) =
      𝟙 _ ≫ R.functor.map (φ.natTrans.app (P.functor.obj x)) ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp]
  whisker_exchange φ ψ := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    -- this is the naturality square of `ψ` at the morphism `φ.natTrans.app x`
    exact (ψ.natTrans.naturality (φ.natTrans.app x)).symm
  pentagon P Q R S := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change S.functor.map (𝟙 (R.functor.obj (Q.functor.obj (P.functor.obj x)))) ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 (S.functor.obj (R.functor.obj (Q.functor.obj (P.functor.obj x)))) ≫ 𝟙 _
    simp only [Category.comp_id, CategoryTheory.Functor.map_id]
  triangle P Q := by
    refine Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change 𝟙 (Q.functor.obj (P.functor.obj x)) ≫ 𝟙 _ = Q.functor.map (𝟙 (P.functor.obj x))
    simp only [Category.comp_id, CategoryTheory.Functor.map_id]

end LinCat

end TensorCat
