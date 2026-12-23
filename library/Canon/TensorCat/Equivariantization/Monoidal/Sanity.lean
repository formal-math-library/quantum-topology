/-
Tests for the tensor product of equivariant objects.
-/
import Canon.TensorCat.Equivariantization.Monoidal
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for `TensorCat.Equivariant.monoidalCategory`

* The forgetful functor to the underlying category sends the tensor product, the unit, the
  associator and the unitors of equivariant objects to those of the underlying category, and
  is monoidal with identities as structure isomorphisms; the structure isomorphisms of a
  tensor product and of the unit.
* The trivial action: the tensor product is the tensor product of objects with an action of
  the group, each element acting on both factors; for finite dimensional vector spaces the
  equivariantization is tensor equivalent to the finite dimensional representations.
* Discrete monoidal categories: the tensor product of equivariant objects is the product in
  the monoid, in the same order, and is not commutative for the symmetric group on three
  letters.
* The tensor product is additive and linear in each variable when that of the underlying
  category is.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace Equivariant

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

/-- The forgetful functor sends a tensor product of equivariant objects to the tensor product
of the underlying objects. -/
theorem forget_obj_tensor (X Y : Equivariant T) :
    (forget T).obj (X ⊗ Y) = (forget T).obj X ⊗ (forget T).obj Y :=
  rfl

/-- The structure isomorphism of a tensor product at `g` is the comparison morphism
`T_g (X ⊗ Y) ⟶ T_g X ⊗ T_g Y` of the monoidal functor `T_g` followed by the tensor product of
the structure isomorphisms of the factors. -/
theorem tensor_u_hom (X Y : Equivariant T) (g : G) :
    ((X ⊗ Y).u g).hom = δ (T.F g) X.obj Y.obj ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom) :=
  rfl

/-- The forgetful functor sends the unit object to the unit object. -/
theorem forget_obj_unit : (forget T).obj (𝟙_ (Equivariant T)) = 𝟙_ C :=
  rfl

/-- The structure isomorphism of the unit object at `g` is the comparison morphism
`T_g 𝟙 ⟶ 𝟙` of the monoidal functor `T_g`. -/
theorem unit_u_hom (g : G) : ((𝟙_ (Equivariant T)).u g).hom = η (T.F g) :=
  rfl

/-- The forgetful functor sends tensor products of morphisms to tensor products. -/
theorem forget_map_tensorHom {X Y X' Y' : Equivariant T} (f : X ⟶ Y) (f' : X' ⟶ Y') :
    (forget T).map (f ⊗ₘ f') = (forget T).map f ⊗ₘ (forget T).map f' :=
  tensorHom_val f f'

/-- The forgetful functor sends the associator to the associator. -/
theorem forget_map_associator_hom (X Y Z : Equivariant T) :
    (forget T).map (α_ X Y Z).hom = (α_ X.obj Y.obj Z.obj).hom :=
  rfl

/-- The forgetful functor sends the left unitor to the left unitor. -/
theorem forget_map_leftUnitor_hom (X : Equivariant T) :
    (forget T).map (λ_ X).hom = (λ_ X.obj).hom :=
  rfl

/-- The forgetful functor sends the right unitor to the right unitor. -/
theorem forget_map_rightUnitor_hom (X : Equivariant T) :
    (forget T).map (ρ_ X).hom = (ρ_ X.obj).hom :=
  rfl

/-- The forgetful functor is monoidal, and its tensor comparison morphisms are identities. -/
theorem forget_μ_eq_id (X Y : Equivariant T) : μ (forget T) X Y = 𝟙 (X.obj ⊗ Y.obj) :=
  rfl

/-- The unit comparison morphism of the forgetful functor is the identity. -/
theorem forget_ε_eq_id : ε (forget T) = 𝟙 (𝟙_ C) :=
  rfl

/-- The forgetful functor from the equivariantization to the underlying category admits a
monoidal structure. -/
theorem nonempty_forget_monoidal (T : GroupAction G C) : Nonempty (forget T).Monoidal :=
  ⟨inferInstance⟩

end General

section Trivial

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For the trivial action, every element of the group acts on a tensor product by the tensor
product of its actions on the factors. -/
theorem trivial_tensor_u_hom (X Y : Equivariant (GroupAction.trivial G C)) (g : G) :
    ((X ⊗ Y).u g).hom = (X.u g).hom ⊗ₘ (Y.u g).hom :=
  trivial_tensorObj_u X Y g

/-- For the trivial action, every element of the group acts on the unit object by the
identity. -/
theorem trivial_unit_u_hom (g : G) :
    ((𝟙_ (Equivariant (GroupAction.trivial G C))).u g).hom = 𝟙 (𝟙_ C) :=
  rfl

/-- The functor of the equivalence of the equivariant objects for the trivial action with the
objects with an action of the group is the functor `trivialToAction`. -/
theorem trivialEquivAction_functor :
    (trivialEquivAction G C).functor = trivialToAction G C :=
  rfl

/-- The equivalence of the equivariant objects for the trivial action with the objects with
an action of the group is monoidal, and its tensor comparison morphisms are identities. -/
theorem trivialToAction_μ_hom (X Y : Equivariant (GroupAction.trivial G C)) :
    (μ (trivialToAction G C) X Y).hom = 𝟙 (X.obj ⊗ Y.obj) :=
  rfl

/-- The unit comparison morphism of the equivalence with objects with an action is the
identity. -/
theorem trivialToAction_ε_hom : (ε (trivialToAction G C)).hom = 𝟙 (𝟙_ C) :=
  rfl

/-- The equivariantization of the finite dimensional vector spaces for the trivial action of
a group is tensor equivalent to the finite dimensional representations of the group. -/
theorem trivial_fgModuleCat_isTensorEquivalent_fdRep (k G : Type u) [Field k] [Group G] :
    IsTensorEquivalent k (Equivariant (GroupAction.trivial G (FGModuleCat k))) (FDRep k G) :=
  isTensorEquivalent_equivariant_trivial_fdRep k G

end Trivial

section Discrete

variable {G : Type w} [Group G] {M : Type u} [Monoid M]

/-- In a discrete monoidal category the tensor product of equivariant objects is the product
of the underlying elements, in the same order. -/
theorem discrete_tensor_obj_as (T : GroupAction G (Discrete M)) (X Y : Equivariant T) :
    (X ⊗ Y).obj.as = X.obj.as * Y.obj.as :=
  rfl

/-- In a discrete monoidal category the unit equivariant object is the unit element. -/
theorem discrete_unit_obj_as (T : GroupAction G (Discrete M)) :
    (𝟙_ (Equivariant T)).obj.as = 1 :=
  rfl

/-- The tensor product of equivariant objects is not commutative: for the trivial action on
the discrete monoidal category of the symmetric group on three letters, two transpositions
give tensor products with different underlying objects. -/
theorem trivial_discrete_exists_tensor_ne :
    ∃ X Y : Equivariant (GroupAction.trivial G (Discrete (Equiv.Perm (Fin 3)))),
      (X ⊗ Y).obj ≠ (Y ⊗ X).obj := by
  refine ⟨⟨Discrete.mk (Equiv.swap 0 1), fun _ => Iso.refl _, fun _ _ => Subsingleton.elim _ _⟩,
    ⟨Discrete.mk (Equiv.swap 1 2), fun _ => Iso.refl _, fun _ _ => Subsingleton.elim _ _⟩,
    fun h => ?_⟩
  have h' : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    congrArg Discrete.as h
  revert h'
  decide

end Discrete

section Linear

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

/-- The tensor product of morphisms of equivariant objects is additive in the second
variable. -/
theorem tensorHom_add {W X Y Z : Equivariant T} (f : W ⟶ X) (g h : Y ⟶ Z) :
    f ⊗ₘ (g + h) = f ⊗ₘ g + f ⊗ₘ h :=
  MonoidalPreadditive.tensor_add f g h

/-- The tensor product of morphisms of equivariant objects is additive in the first
variable. -/
theorem add_tensorHom {W X Y Z : Equivariant T} (f g : W ⟶ X) (h : Y ⟶ Z) :
    (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h :=
  MonoidalPreadditive.add_tensor f g h

/-- The tensor product of morphisms of equivariant objects is linear in the second
variable. -/
theorem whiskerLeft_smul (k : Type w') [Semiring k] [Linear k C] [MonoidalLinear k C]
    [∀ g, (T.F g).Linear k] (X : Equivariant T) {Y Z : Equivariant T} (a : k) (f : Y ⟶ Z) :
    X ◁ (a • f) = a • (X ◁ f) :=
  MonoidalLinear.whiskerLeft_smul X a f

end Linear

end Equivariant

end TensorCat
