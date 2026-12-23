/-
The 2-category of categories with an action of a group.
-/
import Canon.Published2.EquivariantFunctor.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The 2-category of categories with an action of a group

For a group `G`, the categories with an action of `G` are the objects of a 2-category, whose
1-morphisms are the `G`-equivariant functors and whose 2-morphisms are the morphisms between these.

## Main definitions

* `Published2.CategoryWithAction G`: the categories with an action of `G`.
* `Published2.CategoryWithAction.bicategory`: the 2-category that they form.
-/

namespace Published2

open CategoryTheory TensorCat

universe w v v' v'' v''' u u' u'' u'''

namespace EquivariantFunctor

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] {K : Type u'''} [Category.{v'''} K]
  {S : CategoryGroupAction G C} {T : CategoryGroupAction G D} {U : CategoryGroupAction G E}
  {V : CategoryGroupAction G K}

/-- An isomorphism of equivariant functors from a natural isomorphism that commutes with the
isomorphisms of the two functors. -/
def isoMk {F F' : EquivariantFunctor S T} (e : F.functor ≅ F'.functor)
    (h : ∀ g X, (F.iso g).hom.app X ≫ (T.F g).map (e.hom.app X) =
      e.hom.app ((S.F g).obj X) ≫ (F'.iso g).hom.app X) : F ≅ F' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun g X => by
    rw [← cancel_epi (e.hom.app ((S.F g).obj X)), ← reassoc_of% h g X, ← Functor.map_comp]
    simp⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The composite of an equivariant functor `F` with a morphism `τ` of equivariant functors: at an
object `X` it is `τ` at `F X`. -/
def whiskerLeft (F : EquivariantFunctor S T) {F' F'' : EquivariantFunctor T U} (τ : F' ⟶ F'') :
    F.comp F' ⟶ F.comp F'' :=
  ⟨Functor.whiskerLeft F.functor τ.natTrans, fun g X => by
    have h := τ.comm g (F.functor.obj X)
    simp [EquivariantFunctor.comp, h]⟩

/-- The composite of a morphism `τ` of equivariant functors with an equivariant functor `F''`: at an
object `X` it is `F''` applied to `τ` at `X`. -/
def whiskerRight {F F' : EquivariantFunctor S T} (τ : F ⟶ F') (F'' : EquivariantFunctor T U) :
    F.comp F'' ⟶ F'.comp F'' :=
  ⟨Functor.whiskerRight τ.natTrans F''.functor, fun g X => by
    have h := congrArg F''.functor.map (τ.comm g X)
    have h' := (F''.iso g).hom.naturality (τ.natTrans.app X)
    simp only [Functor.map_comp] at h
    simp only [Functor.comp_map] at h'
    simp [EquivariantFunctor.comp, ← h', reassoc_of% h]⟩

/-- The composition of equivariant functors is associative. -/
def associator (F : EquivariantFunctor S T) (F' : EquivariantFunctor T U)
    (F'' : EquivariantFunctor U V) : (F.comp F').comp F'' ≅ F.comp (F'.comp F'') :=
  isoMk (Functor.associator F.functor F'.functor F''.functor) fun g X => by
    simp [EquivariantFunctor.comp]

/-- The identity is a left unit for the composition of equivariant functors. -/
def leftUnitor (F : EquivariantFunctor S T) : (EquivariantFunctor.id S).comp F ≅ F :=
  isoMk (Functor.leftUnitor F.functor) fun g X => by
    simp [EquivariantFunctor.comp, EquivariantFunctor.id]

/-- The identity is a right unit for the composition of equivariant functors. -/
def rightUnitor (F : EquivariantFunctor S T) : F.comp (EquivariantFunctor.id T) ≅ F :=
  isoMk (Functor.rightUnitor F.functor) fun g X => by
    simp [EquivariantFunctor.comp, EquivariantFunctor.id]

end EquivariantFunctor

-- intended to be used with explicit universe parameters
set_option linter.checkUnivs false in
/-- The categories with an action of the group `G`: a category together with an action of `G` on it.
They are the objects of a 2-category, `CategoryWithAction.bicategory`.

See more: dgno-braided-fusion-i p.34
Convention: `G` is any group, and the categories need not be linear. -/
structure CategoryWithAction (G : Type w) [Group G] where
  /-- The objects of the category. -/
  carrier : Type u
  /-- The category. -/
  [category : Category.{v} carrier]
  /-- The action of `G` on the category. -/
  action : CategoryGroupAction G carrier

namespace CategoryWithAction

variable {G : Type w} [Group G]

instance categoryCarrier (X : CategoryWithAction.{w, v, u} G) : Category.{v} X.carrier :=
  X.category

instance categoryStruct : CategoryStruct (CategoryWithAction.{w, v, u} G) where
  Hom X Y := EquivariantFunctor X.action Y.action
  id X := EquivariantFunctor.id X.action
  comp F F' := F.comp F'

/-- The **2-category of categories with an action of the group `G`**: the 1-morphisms are the
`G`-equivariant functors, and the 2-morphisms are the morphisms of `G`-equivariant functors. The
compositions and the identities are those of the underlying functors and natural transformations.

See more: dgno-braided-fusion-i p.34
Convention: `G` is any group, and the categories and functors need not be linear. -/
instance bicategory : Bicategory (CategoryWithAction.{w, v, u} G) where
  homCategory X Y := inferInstanceAs (Category (EquivariantFunctor X.action Y.action))
  whiskerLeft F _ _ τ := EquivariantFunctor.whiskerLeft F τ
  whiskerRight τ F := EquivariantFunctor.whiskerRight τ F
  associator F F' F'' := EquivariantFunctor.associator F F' F''
  leftUnitor F := EquivariantFunctor.leftUnitor F
  rightUnitor F := EquivariantFunctor.rightUnitor F
  whiskerLeft_id _ _ := EquivariantFunctor.Hom.ext (Functor.whiskerLeft_id _)
  whiskerLeft_comp _ _ _ _ _ _ := EquivariantFunctor.Hom.ext (Functor.whiskerLeft_comp ..)
  id_whiskerLeft _ := EquivariantFunctor.Hom.ext (NatTrans.ext (funext fun _ =>
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  comp_whiskerLeft _ _ _ _ _ := EquivariantFunctor.Hom.ext (NatTrans.ext (funext fun _ =>
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  id_whiskerRight _ F := EquivariantFunctor.Hom.ext (Functor.whiskerRight_id' F.functor)
  comp_whiskerRight _ _ _ := EquivariantFunctor.Hom.ext (Functor.whiskerRight_comp ..)
  whiskerRight_id _ := EquivariantFunctor.Hom.ext (NatTrans.ext (funext fun _ =>
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  whiskerRight_comp _ _ _ := EquivariantFunctor.Hom.ext (NatTrans.ext (funext fun _ =>
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  whisker_assoc _ _ _ _ _ := EquivariantFunctor.Hom.ext (NatTrans.ext (funext fun _ =>
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  whisker_exchange τ τ' := EquivariantFunctor.Hom.ext (NatTrans.ext (funext fun X =>
    (τ'.natTrans.naturality (τ.natTrans.app X)).symm))
  pentagon F F' F'' F''' := EquivariantFunctor.Hom.ext
    (Functor.pentagon F.functor F'.functor F''.functor F'''.functor)
  triangle F F' := EquivariantFunctor.Hom.ext (Functor.triangle F.functor F'.functor)

end CategoryWithAction

end Published2
