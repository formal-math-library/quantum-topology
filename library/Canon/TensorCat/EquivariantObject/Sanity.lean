/-
Tests for equivariant objects of a group action on a category.
-/
import Canon.Lemmas.CategoryTheory.ActionCentral
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Lemmas.TensorCat.EquivariantObjectLink
import Canon.TensorCat.CategoryGroupAction.Examples
import Canon.TensorCat.EquivariantObject
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for `TensorCat.EquivariantObject` and `TensorCat.EquivariantObject.Hom`

* General properties: the structure isomorphism at the unit element is the unit isomorphism
  of the action; the one at an inverse is determined; a morphism of equivariant objects that
  is an isomorphism of `C` is an isomorphism; the forgetful functor is faithful.
* Links: for an action on a monoidal category the notion is `TensorCat.Equivariant`; for a
  monoidal functor to autoequivalences it is `CategoryTheory.CategoryAction.EquivariantObject`.
* The trivial action: equivariant structures are representations of the group. Two structures
  on the set `Bool` between which the identity is not a morphism; the sign and the trivial
  representation of a group with two elements on the rational line, with no non-zero
  morphism between them.
* Discrete categories: an object carries an equivariant structure exactly when it is fixed by
  the group; translations of a group on itself have no equivariant object.
* An action by identity functors with a composition isomorphism that is not an identity: the
  structure isomorphism at the transposition is a square root of it, and the set `Bool` with
  its two elements exchanged carries no equivariant structure.
-/

namespace TensorCat.EquivariantObjectSanity

open CategoryTheory

universe w v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {T : CategoryGroupAction G C}

/-- The structure isomorphism of an equivariant object at the unit element is the unit
isomorphism of the action: it is not an additional datum. -/
theorem u_one (X : EquivariantObject T) : (X.u 1).hom = T.unitIso.hom.app X.obj :=
  X.u_one

/-- The structure isomorphism at the inverse of an element is determined by the one at the
element. -/
theorem map_u_inv_comp_u (X : EquivariantObject T) (g : G) :
    (T.F g).map (X.u g⁻¹).hom ≫ (X.u g).hom = (T.invCompIso g).hom.app X.obj := by
  rw [← X.comm, X.u_congr (mul_inv_cancel g), X.u_one]
  simp [CategoryGroupAction.invCompIso, CategoryGroupAction.congrIso_hom_app]

/-- A morphism of equivariant objects whose underlying morphism is an isomorphism is an
isomorphism. -/
theorem isIso_of_isIso_hom {X Y : EquivariantObject T} (f : X ⟶ Y) [IsIso f.hom] : IsIso f :=
  (EquivariantObject.isoMk (asIso f.hom) f.comm).isIso_hom

/-- Two morphisms of equivariant objects with the same underlying morphism are equal. -/
theorem forget_map_injective {X Y : EquivariantObject T} :
    Function.Injective ((EquivariantObject.forget T).map : (X ⟶ Y) → (X.obj ⟶ Y.obj)) :=
  (EquivariantObject.forget T).map_injective

/-- The identity of an equivariant object is the identity of the underlying object, and the
composite of two morphisms is the composite in `C`. -/
theorem id_hom_and_comp_hom {X Y Z : EquivariantObject T} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj ∧ (f ≫ f').hom = f.hom ≫ f'.hom :=
  ⟨rfl, rfl⟩

end General

section Links

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- For an action on a monoidal category, the equivariant objects of `TensorCat.Equivariant`
go to equivariant objects of the underlying action with the same object and the same structure
isomorphisms. -/
theorem equivalenceEquivariant_functor_obj [MonoidalCategory C] (T : GroupAction G C)
    (X : Equivariant T) (g : G) :
    ((EquivariantObject.equivalenceEquivariant T).functor.obj X).obj = X.obj ∧
      ((EquivariantObject.equivalenceEquivariant T).functor.obj X).u g = X.u g :=
  ⟨rfl, rfl⟩

/-- The equivalence with `TensorCat.Equivariant` does not change underlying morphisms. -/
theorem equivalenceEquivariant_map_hom [MonoidalCategory C] (T : GroupAction G C)
    {X Y : Equivariant T} (f : X ⟶ Y) :
    ((EquivariantObject.equivalenceEquivariant T).functor.map f).hom = f.1 :=
  rfl

/-- A morphism of `C` is a morphism of equivariant objects of the underlying action exactly
when it is one in the sense of `TensorCat.Equivariant`. -/
theorem exists_hom_eq_iff_isHom [MonoidalCategory C] (T : GroupAction G C) (X Y : Equivariant T)
    (f : X.obj ⟶ Y.obj) :
    (∃ f' : (EquivariantObject.equivalenceEquivariant T).functor.obj X ⟶
        (EquivariantObject.equivalenceEquivariant T).functor.obj Y, f'.hom = f) ↔
      Equivariant.IsHom X Y f :=
  ⟨fun ⟨f', hf⟩ g => hf ▸ (f'.comm g).symm, fun h => ⟨⟨f, fun g => (h g).symm⟩, rfl⟩⟩

/-- For a monoidal functor to the autoequivalences of `C`, the equivariant objects of
`CategoryTheory.CategoryAction.EquivariantObject` go to equivariant objects of the action that
it gives, with the same object and the same structure isomorphisms. -/
theorem equivalenceOfCategoryAction_functor_obj (T : CategoryAction G C)
    (X : T.Equivariantization) (g : G) :
    ((EquivariantObject.equivalenceOfCategoryAction T).functor.obj X).obj = X.obj ∧
      ((EquivariantObject.equivalenceOfCategoryAction T).functor.obj X).u g = X.iso g :=
  ⟨rfl, rfl⟩

/-- The equivalence with the equivariant objects of a monoidal functor to autoequivalences
does not change underlying morphisms. -/
theorem equivalenceOfCategoryAction_map_hom (T : CategoryAction G C)
    {X Y : T.Equivariantization} (f : X ⟶ Y) :
    ((EquivariantObject.equivalenceOfCategoryAction T).functor.map f).hom = f.hom :=
  rfl

end Links

section Trivial

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- For the trivial action the structure isomorphisms of an equivariant object are
multiplicative: they form a representation of the group on the object. -/
theorem trivial_u_mul (X : EquivariantObject (CategoryGroupAction.trivial G C)) (g h : G) :
    (X.u (g * h)).hom = (X.u h).hom ≫ (X.u g).hom := by
  have := X.comm g h
  simpa [CategoryGroupAction.trivial] using this

/-- For the trivial action the structure isomorphism at the unit element is the identity. -/
theorem trivial_u_one_eq_id (X : EquivariantObject (CategoryGroupAction.trivial G C)) :
    (X.u 1).hom = 𝟙 X.obj := by
  have h := trivial_u_mul X 1 1
  have h1 : (X.u (1 * 1)).hom = (X.u 1).hom := by
    rw [one_mul]
  rw [h1] at h
  exact (cancel_epi (X.u 1).hom).1 (h.symm.trans (Category.comp_id _).symm)

/-- For the trivial action, a family of automorphisms of an object that is multiplicative in
this sense is an equivariant structure. -/
theorem trivial_exists_of_mul (X : C) (a : G → (X ≅ X))
    (ha : ∀ g h, (a (g * h)).hom = (a h).hom ≫ (a g).hom) :
    ∃ E : EquivariantObject (CategoryGroupAction.trivial G C),
      E.obj = X ∧ ∀ g, HEq (E.u g) (a g) :=
  ⟨{ obj := X
     u := a
     comm := fun g h => by
       have := ha g h
       simpa [CategoryGroupAction.trivial] using this }, rfl, fun _ => HEq.rfl⟩

end Trivial

section TrivialTypes

/-- The set `Bool` with every permutation acting by itself, as an equivariant object for the
trivial action of the group of permutations of `Bool` on sets. -/
def boolPerm : EquivariantObject (CategoryGroupAction.trivial (Equiv.Perm Bool) Type) where
  obj := Bool
  u g := g.toIso
  comm _ _ := rfl

/-- The set `Bool` with every permutation acting by the identity. -/
def boolPlain : EquivariantObject (CategoryGroupAction.trivial (Equiv.Perm Bool) Type) where
  obj := Bool
  u _ := Iso.refl Bool
  comm _ _ := rfl

/-- The identity map of `Bool` is not a morphism between these two equivariant objects: not
every morphism of `C` between the underlying objects is a morphism of equivariant objects. -/
theorem not_exists_hom_boolPerm_boolPlain_hom_eq_id :
    ¬ ∃ f : boolPerm ⟶ boolPlain, f.hom = 𝟙 Bool := by
  rintro ⟨f, hf⟩
  have h := f.comm (Equiv.swap true false)
  rw [hf] at h
  have h' := congrArg (fun f : Bool ⟶ Bool => f true) h
  simp [boolPerm, boolPlain, CategoryGroupAction.trivial] at h'

/-- There is no morphism from `Bool` with the identity action to `Bool` with the permutation
action: its underlying map would take values in the points fixed by the transposition. -/
theorem isEmpty_hom_boolPlain_boolPerm : IsEmpty (boolPlain ⟶ boolPerm) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg (fun f : Bool ⟶ Bool => f true) (f.comm (Equiv.swap true false))
  have h2 : f.hom true = Equiv.swap true false (f.hom true) := h
  have key : ∀ b : Bool, b ≠ Equiv.swap true false b := by decide
  exact key _ h2

end TrivialTypes

section Rational

/-- The rational line with both units of `ℤ` acting by the identity, as an equivariant object
for the trivial action of the group of units of `ℤ`, a group with two elements, on the
rational vector spaces. -/
def rationalTriv : EquivariantObject (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) where
  obj := ModuleCat.of ℚ ℚ
  u _ := Iso.refl _
  comm _ _ := rfl

/-- The rational line with the unit `-1` of `ℤ` acting by `-1`: the sign representation. -/
def rationalSign : EquivariantObject (CategoryGroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) where
  obj := ModuleCat.of ℚ ℚ
  u g := (LinearEquiv.smulOfUnit (Units.map (Int.castRingHom ℚ).toMonoidHom g)).toModuleIso
  comm g h := by
    ext
    change Units.map (Int.castRingHom ℚ).toMonoidHom (g * h) • (1 : ℚ) =
      Units.map (Int.castRingHom ℚ).toMonoidHom g •
        Units.map (Int.castRingHom ℚ).toMonoidHom h • (1 : ℚ)
    rw [map_mul, mul_smul]

/-- Every morphism of equivariant objects from the sign representation to the trivial
representation is zero, although the underlying objects have non-zero morphisms. -/
theorem hom_rationalSign_rationalTriv_hom_eq_zero (f : rationalSign ⟶ rationalTriv) :
    f.hom = 0 := by
  let φ : ℚ →ₗ[ℚ] ℚ := (f.hom : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ).hom
  have h1 := congrArg (fun ψ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => ψ.hom (1 : ℚ))
    (f.comm (-1))
  change φ ((-1 : ℚ) • (1 : ℚ)) = φ 1 at h1
  have h2 : φ 1 = 0 := by
    rw [map_smul, smul_eq_mul] at h1
    linarith
  have h3 : φ = 0 := LinearMap.ext_ring (h2.trans (LinearMap.zero_apply 1).symm)
  exact ModuleCat.hom_ext (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) h3

/-- Every linear endomorphism of the rational line is an endomorphism of the sign
representation. -/
theorem exists_end_rationalSign_hom_eq (φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :
    ∃ f : rationalSign ⟶ rationalSign, f.hom = φ := by
  refine ⟨⟨φ, fun g => ?_⟩, rfl⟩
  ext
  change φ.hom (Units.map (Int.castRingHom ℚ).toMonoidHom g • (1 : ℚ)) =
    Units.map (Int.castRingHom ℚ).toMonoidHom g • φ.hom 1
  rw [Units.smul_def, Units.smul_def, map_smul]

end Rational

section Discrete

variable {G : Type w} [Group G] {X : Type u}

/-- In a discrete category the underlying object of an equivariant object is fixed by every
element of the group. -/
theorem discrete_obj_fixed (T : CategoryGroupAction G (Discrete X)) (E : EquivariantObject T)
    (g : G) : (T.F g).obj E.obj = E.obj :=
  Discrete.ext (Discrete.eq_of_hom (E.u g).hom)

/-- In a discrete category an object carries an equivariant structure exactly when every
element of the group fixes it. -/
theorem discrete_exists_obj_eq_iff (T : CategoryGroupAction G (Discrete X)) (x : Discrete X) :
    (∃ E : EquivariantObject T, E.obj = x) ↔ ∀ g : G, (T.F g).obj x = x := by
  constructor
  · rintro ⟨E, rfl⟩ g
    exact discrete_obj_fixed T E g
  · intro h
    exact ⟨{ obj := x, u := fun g => eqToIso (h g), comm := fun _ _ => Subsingleton.elim _ _ },
      rfl⟩

/-- For the action on a discrete category given by an action of the group on a type, the
objects that carry an equivariant structure are the fixed points. -/
theorem ofMulAction_exists_obj_eq_iff [MulAction G X] (x : X) :
    (∃ E : EquivariantObject (CategoryGroupAction.ofMulAction G X), E.obj = Discrete.mk x) ↔
      ∀ g : G, g • x = x := by
  rw [discrete_exists_obj_eq_iff]
  exact ⟨fun h g => congrArg Discrete.as (h g), fun h g => Discrete.ext (h g)⟩

/-- The action of a non-trivial group on its own discrete category by left translations has no
equivariant object. -/
theorem isEmpty_ofMulAction_self [Nontrivial G] :
    IsEmpty (EquivariantObject (CategoryGroupAction.ofMulAction G G)) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := (ofMulAction_exists_obj_eq_iff (G := G) (X := G) E.obj.as).1 ⟨E, rfl⟩ g
  exact hg (mul_eq_right.mp h)

end Discrete

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For the action of the group with two elements twisted by `z`, the structure isomorphism
of an equivariant object at the unit element is the identity. -/
theorem twist_u_one (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom)
    (X : EquivariantObject (GroupAction.twist z hz).toCategoryGroupAction) :
    (X.u 1).hom = 𝟙 X.obj := by
  have h := X.comm 1 1
  have h1 : (X.u (1 * 1)).hom = (X.u 1).hom := by
    rw [one_mul]
  rw [h1] at h
  have h2 : (X.u 1).hom = (X.u 1).hom ≫ (X.u 1).hom := by
    simpa [GroupAction.toCategoryGroupAction, GroupAction.twist, GroupAction.ofCocycle] using h
  exact (cancel_epi (X.u 1).hom).1 (h2.symm.trans (Category.comp_id _).symm)

/-- For the action of the group with two elements twisted by `z`, the structure isomorphism
of an equivariant object at the transposition is a square root of `z`. -/
theorem twist_u_swap_sq (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom)
    (X : EquivariantObject (GroupAction.twist z hz).toCategoryGroupAction) :
    (X.u (Equiv.swap true false)).hom ≫ (X.u (Equiv.swap true false)).hom =
      z.hom.app X.obj := by
  have hne : Equiv.swap true false ≠ (1 : Equiv.Perm Bool) := by decide
  have hsq : Equiv.swap true false * Equiv.swap true false = (1 : Equiv.Perm Bool) := by
    decide
  have h := X.comm (Equiv.swap true false) (Equiv.swap true false)
  have h1 : (X.u (Equiv.swap true false * Equiv.swap true false)).hom = 𝟙 X.obj := by
    rw [hsq]
    exact twist_u_one z hz X
  rw [h1] at h
  simpa [GroupAction.toCategoryGroupAction, GroupAction.twist, GroupAction.ofCocycle, hne]
    using h.symm

/-- On sets with an action of the group with two elements, twisted by the action of the
transposition, the set `Bool` with its two elements exchanged carries no equivariant
structure: the transposition has no square root among the maps from `Bool` to itself. -/
theorem twist_not_exists_obj_eq_bool
    (hs : ∀ g : Equiv.Perm Bool, Equiv.swap true false * g = g * Equiv.swap true false) :
    ¬ ∃ X : EquivariantObject (GroupAction.twist
        (ActionCentral.iso (Type) (Equiv.swap true false) hs)
          inferInstance).toCategoryGroupAction,
      X.obj = Action.ofMulAction (Equiv.Perm Bool) Bool := by
  rintro ⟨⟨obj, u, comm⟩, hX⟩
  subst hX
  have h := twist_u_swap_sq _ _ (⟨_, u, comm⟩ : EquivariantObject (GroupAction.twist
    (ActionCentral.iso (Type) (Equiv.swap true false) hs) inferInstance).toCategoryGroupAction)
  have key : ∀ f : Bool → Bool, ¬ ∀ b, f (f b) = !b := by decide
  refine key (fun b => (u (Equiv.swap true false)).hom.hom b) (fun b => ?_)
  have h' := congrArg (fun f => f.hom b) h
  simp only [ActionCentral.iso_hom_app_hom] at h'
  cases b <;> exact h'

end Twist

end TensorCat.EquivariantObjectSanity
