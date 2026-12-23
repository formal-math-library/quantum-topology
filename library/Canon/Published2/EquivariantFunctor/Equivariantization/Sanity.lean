/-
Tests for equivariantization as a 2-functor.
-/
import Canon.Published2.EquivariantFunctor.Equivariantization
import Canon.Published2.EquivariantFunctor.InducedFunctor.Sanity
import Canon.Published2.EquivariantFunctor.TwoCategory.Sanity

/-!
# Tests for `Published2.CategoryWithAction.equivariantization`

* The equivariant objects are the 1-morphisms from a point with the trivial action.
* A set with an action of `G` has the fixed points as equivariant objects. A category with one
  object and a trivial action has the homomorphisms from `G` to the group of automorphisms.
* The isomorphisms for the identity functors and the composites are identities of the underlying
  objects.
* An equivariant equivalence induces an equivalence.
-/

namespace Published2.EquivariantizationSanity

open CategoryTheory TensorCat EquivariantFunctor EquivariantFunctorSanity CategoryWithAction

universe w v u

variable {G : Type w} [Group G]

/-- The category of equivariant objects is the category of 1-morphisms from a point. -/
theorem nonempty_point_hom_equivalence (X : CategoryWithAction.{w, 0, 0} G) :
    Nonempty ((CategoryWithAction.mk _ (CategoryGroupAction.trivial G (Discrete PUnit.{1})) ⟶ X) ≌
      (equivariantization G).obj X) :=
  ⟨pointEquivalence X.action⟩

/-- The equivariant objects of the discrete category of a set with an action of `G` are the fixed
points. -/
theorem exists_obj_iff {S : Type u} [MulAction G S] (s : S) :
    (∃ P : (equivariantization G).obj ⟨_, CategoryGroupAction.ofMulAction G S⟩,
      EquivariantObject.obj P = ⟨s⟩) ↔ s ∈ MulAction.fixedPoints G S :=
  exists_equivariantObject_iff s

/-- The discrete category of a set with an action of `G` has an equivariant object exactly if the
action has a fixed point. -/
theorem nonempty_obj_iff (S : Type u) [MulAction G S] :
    Nonempty ((equivariantization G).obj ⟨_, CategoryGroupAction.ofMulAction G S⟩) ↔
      (MulAction.fixedPoints G S).Nonempty :=
  ⟨fun ⟨P⟩ => ⟨_, (exists_obj_iff _).1 ⟨P, rfl⟩⟩, fun ⟨s, hs⟩ => ⟨((exists_obj_iff s).2 hs).choose⟩⟩

/-- Different homomorphisms from `G` to a commutative group `A` have no morphism between them as
equivariant objects of the category with one object and the automorphisms `A`. -/
theorem nonempty_charObj_hom_iff {A : Type u} [CommGroup A] (c c' : G →* A) :
    let C := (equivariantization G).obj ⟨_, CategoryGroupAction.trivial G (SingleObj A)⟩
    let P : C := charObj c
    let P' : C := charObj c'
    Nonempty (P ⟶ P') ↔ c = c' := by
  refine ⟨fun ⟨f⟩ => MonoidHom.ext fun g => ?_, ?_⟩
  · have h : (show A from f.hom) * c g = c' g * (show A from f.hom) :=
      f.comm g
    rwa [mul_comm, mul_left_inj] at h
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- The equivariant objects of a category with one object and a trivial action are the homomorphisms
from `G` to the group `A` of automorphisms. -/
theorem bijective_charObj {A : Type u} [CommGroup A] : Function.Bijective
    (charObj : (G →* A) →
      (equivariantization G).obj ⟨_, CategoryGroupAction.trivial G (SingleObj A)⟩) := by
  refine ⟨fun c c' h => (nonempty_charObj_hom_iff c c').1 ⟨eqToHom h⟩, fun ⟨X, u, h⟩ => ?_⟩
  exact ⟨MonoidHom.mk' (fun g => (u g).hom) fun g g' => (mul_one (M := A) _).symm.trans (h g g'),
    (EquivariantObject.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun g => Iso.ext rfl)⟩⟩

/-- For a nontrivial homomorphism from `G` to `A`, there are two equivariant objects without a
morphism between them, although the category has one object. -/
theorem exists_isEmpty_hom {A : Type u} [CommGroup A] {c : G →* A} (hc : c ≠ 1) :
    ∃ P P' : (equivariantization G).obj ⟨_, CategoryGroupAction.trivial G (SingleObj A)⟩,
      IsEmpty (P ⟶ P') :=
  ⟨charObj c, charObj 1, not_nonempty_iff.1 (mt (nonempty_charObj_hom_iff c 1).1 hc)⟩

/-- The isomorphism for the identity functor is the identity of the underlying objects. -/
theorem mapId_hom_app_hom (X : CategoryWithAction.{w, v, u} G) (P : EquivariantObject X.action) :
    EquivariantObject.Hom.hom (((equivariantization G).mapId X).hom.toNatTrans.app P) = 𝟙 P.obj :=
  rfl

/-- The isomorphism for a composite is the identity of the underlying objects. -/
theorem mapComp_hom_app_hom {X Y Z : CategoryWithAction.{w, v, u} G} (F : X ⟶ Y) (F' : Y ⟶ Z)
    (P : EquivariantObject X.action) :
    EquivariantObject.Hom.hom (((equivariantization G).mapComp F F').hom.toNatTrans.app P) =
      𝟙 (F'.functor.obj (F.functor.obj P.obj)) :=
  rfl

/-- An equivariant equivalence induces an equivalence between the equivariantizations. -/
theorem isEquivalence_equivariantization {X Y : CategoryWithAction.{w, v, u} G} (F : X ⟶ Y)
    (h : F.functor.IsEquivalence) :
    ((equivariantization G).map F).toFunctor.IsEquivalence := by
  obtain ⟨e, rfl⟩ := (CategoryWithActionSanity.exists_equivalence_iff F).2 h
  exact (CategoryTheory.Equivalence.mk ((equivariantization G).map e.hom).toFunctor
    ((equivariantization G).map e.inv).toFunctor
    (Cat.Hom.toNatIso (((equivariantization G).mapId X).symm ≪≫
      (equivariantization G).map₂Iso e.unit ≪≫ (equivariantization G).mapComp _ _))
    (Cat.Hom.toNatIso (((equivariantization G).mapComp _ _).symm ≪≫
      (equivariantization G).map₂Iso e.counit ≪≫
        (equivariantization G).mapId Y))).isEquivalence_functor

end Published2.EquivariantizationSanity
