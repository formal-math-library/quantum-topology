/-
Tests for natural isomorphisms of Burnside functors.
-/
import Canon.Lemmas.Links3.Burnside.ArrowIso
import Canon.Lemmas.Links3.Burnside.SquareFunctor
import Canon.Published3.Burnside.NaturalIso

/-!
# Tests for natural isomorphisms of Burnside functors

* They are the isomorphisms of diagrams `Burnside.LaxIso` of the library, so they can be composed
  from bijections on the edges of the cube.
* Every functor is naturally isomorphic to itself.
* On the cube of dimension one, they relabel the elements of two sets and of a correspondence.
* Naturally isomorphic functors have correspondences with equal numbers of elements between matched
  elements; a functor with empty sets is not isomorphic to one with an element.
* Equal numbers of elements are not enough: the composition of elements has to match, too.
-/

namespace Published3.BurnsideFunctor.Sanity

universe v₁ u₁ u

open CategoryTheory Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F G : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- The natural isomorphisms are the isomorphisms of diagrams of the library. -/
def naturalIsoEquiv : NaturalIso F G ≃ LaxIso F G where
  toFun T := ⟨T.obj, T.map, T.source_map, T.target_map, fun f g p => by
    obtain ⟨⟨b, a⟩, h⟩ := p
    exact T.map_comp f g b a h⟩
  invFun T := ⟨T.obj, T.map, T.source_map, T.target_map,
    fun f g b a h => T.map_comp f g ⟨(b, a), h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every functor is naturally isomorphic to itself. -/
theorem nonempty_naturalIso_self : Nonempty (NaturalIso F F) :=
  ⟨⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩⟩

/-- The functors on the cube of dimension one of two correspondences are naturally isomorphic
exactly if the second arises from the first by other labels of the elements of the two sets and of
the correspondence. -/
theorem nonempty_naturalIso_cubeArrowFunctor_iff {X Y X' Y' : FiniteSet.{u}} (A : X ⟶ Y)
    (B : X' ⟶ Y') :
    Nonempty (NaturalIso (cubeArrowFunctor A) (cubeArrowFunctor B)) ↔
      ∃ (α : X.carrier ≃ X'.carrier) (β : Y.carrier ≃ Y'.carrier) (γ : A.carrier ≃ B.carrier),
        (∀ a, B.source (γ a) = α (A.source a)) ∧ ∀ a, B.target (γ a) = β (A.target a) :=
  naturalIsoEquiv.nonempty_congr.trans (nonempty_laxIso_cubeArrowFunctor_iff A B)

/-- Between matched elements there are equally many elements of the correspondences. -/
theorem card_eq_card (T : NaturalIso F G) {x y : C} (f : x ⟶ y) (a : (F.obj ⟨x⟩).carrier)
    (b : (F.obj ⟨y⟩).carrier) :
    Nat.card {c : (F.map f.toLoc).carrier //
        (F.map f.toLoc).source c = a ∧ (F.map f.toLoc).target c = b} =
      Nat.card {c : (G.map f.toLoc).carrier //
        (G.map f.toLoc).source c = T.obj x a ∧ (G.map f.toLoc).target c = T.obj y b} := by
  refine Nat.card_congr ((T.map f).subtypeEquiv fun c => ?_)
  rw [T.source_map, T.target_map, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]

/-- A functor with an empty set is not naturally isomorphic to one with an element there. -/
theorem isEmpty_naturalIso (x : C) [IsEmpty (F.obj ⟨x⟩).carrier] [Nonempty (G.obj ⟨x⟩).carrier] :
    IsEmpty (NaturalIso F G) :=
  ⟨fun T => (T.obj x).symm.isEmpty.false (Classical.arbitrary _)⟩

/-- There are two functors on the square with one element at each vertex and with equal numbers of
elements on all morphisms that are not naturally isomorphic: they compose the elements of the edges
differently. -/
theorem exists_isEmpty_naturalIso :
    ∃ F G : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 2)) FiniteSet.{0},
      (∀ v, Nat.card (F.obj v).carrier = 1 ∧ Nat.card (G.obj v).carrier = 1) ∧
        (∀ {v w : Cube 2} (f : v ⟶ w), Nat.card (F.map f.toLoc).carrier =
          Nat.card (G.map f.toLoc).carrier) ∧ IsEmpty (NaturalIso F G) := by
  have h : Nat.card PUnit = 1 := Nat.card_unique
  exact ⟨_, _, fun _ => ⟨h, h⟩, card_squareFunctor _ _,
    ⟨fun T => isEmpty_laxIso_squareFunctor.false (naturalIsoEquiv T)⟩⟩

end Published3.BurnsideFunctor.Sanity
