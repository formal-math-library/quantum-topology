/-
Tests for the 2-category of categories with an action of a group.
-/
import Canon.Published2.EquivariantFunctor.Composition.Sanity
import Canon.Published2.EquivariantFunctor.ObjectMap.Sanity
import Canon.Published2.EquivariantFunctor.TwoCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Tests for `Published2.CategoryWithAction`

* Every category with an action of the group is an object of the 2-category, up to equivalence.
* The 2-category is strict.
* Its equivalences are the equivariant functors that are equivalences of categories.
* The 1-morphisms from a point to a set with an action of the group are the fixed points.
* Two characters of the group have a 2-morphism between them only if they are equal.
-/

namespace Published2.CategoryWithActionSanity

open CategoryTheory TensorCat Bicategory EquivariantFunctor
open EquivariantFunctorSanity EquivariantizationSanity

universe w v u

variable {G : Type w} [Group G]

/-- Every action of `G` on a category is, up to an equivariant equivalence, an object of the
2-category. -/
theorem exists_isEquivalence {C : Type u} [Category.{v} C] (T : CategoryGroupAction G C) :
    ∃ (X : CategoryWithAction.{w, v, u} G) (F : EquivariantFunctor T X.action),
      F.functor.IsEquivalence :=
  ⟨⟨C, T⟩, EquivariantFunctor.id T, inferInstanceAs (𝟭 C).IsEquivalence⟩

/-- The 2-morphism of an equality of equivariant functors is that of the underlying functors. -/
private theorem natTrans_eqToHom {X Y : CategoryWithAction.{w, v, u} G} {F F' : X ⟶ Y}
    (h : F = F') : EquivariantFunctor.Hom.natTrans (eqToHom h) = eqToHom (congrArg functor h) := by
  subst h
  rfl

/-- The 2-category of categories with an action of `G` is strict. -/
theorem strict : Bicategory.Strict (CategoryWithAction.{w, v, u} G) where
  id_comp := EquivariantFunctorSanity.id_comp
  comp_id := EquivariantFunctorSanity.comp_id
  assoc := comp_assoc
  leftUnitor_eqToIso _ := Iso.ext (EquivariantFunctor.Hom.ext (by
    rw [eqToIso.hom, natTrans_eqToHom]; rfl))
  rightUnitor_eqToIso _ := Iso.ext (EquivariantFunctor.Hom.ext (by
    rw [eqToIso.hom, natTrans_eqToHom]; rfl))
  associator_eqToIso _ _ _ := Iso.ext (EquivariantFunctor.Hom.ext (by
    rw [eqToIso.hom, natTrans_eqToHom]; rfl))

/-- A `G`-equivariant functor is an equivalence of the 2-category exactly if its underlying functor
is an equivalence of categories. -/
theorem exists_equivalence_iff {X Y : CategoryWithAction.{w, v, u} G} (F : X ⟶ Y) :
    (∃ e : Bicategory.Equivalence X Y, e.hom = F) ↔ F.functor.IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    have h {Z W : CategoryWithAction.{w, v, u} G} {F F' : Z ⟶ W} (e : F ≅ F') :
        F.functor ≅ F'.functor :=
      ⟨EquivariantFunctor.Hom.natTrans e.hom, EquivariantFunctor.Hom.natTrans e.inv,
        congrArg EquivariantFunctor.Hom.natTrans e.hom_inv_id,
        congrArg EquivariantFunctor.Hom.natTrans e.inv_hom_id⟩
    exact (CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor (h e.unit)
      (h e.counit)).isEquivalence_functor
  · intro h
    obtain ⟨η, -⟩ := exists_unit F.functor.asEquivalence F.iso F.isEquivariant
    obtain ⟨ε, -⟩ := exists_counit F.functor.asEquivalence F.iso F.isEquivariant
    exact ⟨.mkOfAdjointifyCounit (f := F) η ε, rfl⟩

/-- The 1-morphisms from a point to the discrete category of a set with an action of `G` are the
fixed points. So there is none to the group itself, if it has more than one element. -/
theorem nonempty_point_hom_iff (S : Type) [MulAction G S] :
    Nonempty (CategoryWithAction.mk _ (CategoryGroupAction.trivial G (Discrete PUnit.{1})) ⟶
      CategoryWithAction.mk _ (CategoryGroupAction.ofMulAction G S)) ↔
      (MulAction.fixedPoints G S).Nonempty := by
  constructor
  · rintro ⟨F⟩
    exact ⟨_, (exists_equivariantObject_iff _).1 ⟨(pointEquivalence _).functor.obj F, rfl⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨P, -⟩ := (exists_equivariantObject_iff s).2 hs
    exact ⟨(pointEquivalence _).inverse.obj P⟩

/-- The identity functors of a category with one object, made equivariant by two characters of `G`,
have a 2-morphism between them only if the characters are equal. -/
theorem nonempty_twoHom_iff {A : Type u} [CommGroup A] (c c' : G →* A) :
    let P : CategoryWithAction G := ⟨_, CategoryGroupAction.trivial G (SingleObj A)⟩
    let F : P ⟶ P := ofHom c
    let F' : P ⟶ P := ofHom c'
    Nonempty (F ⟶ F') ↔ c = c' :=
  nonempty_hom_iff c c'

end Published2.CategoryWithActionSanity
