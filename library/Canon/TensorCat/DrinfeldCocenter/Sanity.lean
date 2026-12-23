import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Canon.Lemmas.TensorCat.DoubleDualChange
import Canon.Lemmas.TensorCat.HomSystemDoubleDual
import Canon.Lemmas.TensorCat.TwistedHalfBraiding
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Models.MonotoneMapCat
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCocenter
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests of the Drinfeld cocentre

The cocentre of a fusion category `C` is the category `DrinfeldCocenter.ofRigid C` of the
objects of `C` with a twisted half-braiding, which is defined for every monoidal category with
right duals; the tests of the construction are stated for it.  In the tests, "the cocentre" of
a monoidal category with right duals that is no fusion category means this category.

* The category of objects with a twisted half-braiding is a category over `C`: its morphisms
  are exactly the morphisms of `C` that commute with the twisted half-braidings
  (`forget_map_injective`, `halfBraiding_comm`, `forget_map_homMk`), and its identities and
  composition are those of `C` (`forget_map_id_comp`).
* The condition at the unit object follows from the other two (`ofTensor`).
* In the category of a system of morphism spaces indexed by a group, where every morphism is
  an element of a commutative ring, a twisted half-braiding is a family of units.  In the
  discrete category of a commutative group `A` the twisted half-braidings of every object are
  the characters of `A` (`characterEquiv`), and two objects with different characters are not
  isomorphic (`zmod_two_isEmpty_iso`); in the discrete category of the symmetric group on
  three letters a transposition has no twisted half-braiding (`perm_three_isEmpty`); in the
  category of the ordered group of integers every object has exactly one twisted half-braiding
  (`ofLE_int_eq_trivial`).
* In a pivotal category the half-braidings and the twisted half-braidings of an object
  correspond to each other (`halfBraidingEquiv`), and the Drinfeld centre is equivalent to the
  category of objects with a twisted half-braiding (`ofCenter_isEquivalence`); so the cocentre
  of a pivotal fusion category is equivalent to its centre
  (`exists_isEquivalence_drinfeldCenter`).
* The twisted half-braidings of the unit object are the pivotal structures (`pivotalOfUnit`,
  `unitOfPivotal`).
* The fusion category of finite-dimensional vector spaces over a field: the unit object has
  exactly one twisted half-braiding (`fgModuleCat_unit_unique`), so the cocentre has exactly
  one object over the unit object (`fgModuleCat_existsUnique_forget_obj_eq_unit`); every
  vector space underlies an object of the cocentre (`fgModuleCat_exists_forget_obj_eq`); the
  cocentre is equivalent to the centre (`fgModuleCat_exists_isEquivalence_drinfeldCenter`).
* The fusion category of the vector spaces graded by a finite group, with the associator of a
  3-cocycle: every character `χ` of the group gives the unit object the twisted half-braiding
  that is `χ g` times the canonical isomorphism at the line of degree `g`
  (`vecG_unitOfPivotal_characterPivotal_single`), and different characters give different
  objects of the cocentre over the unit object
  (`vecG_eq_of_mk_unitOfPivotal_characterPivotal_eq`).
* The objects of the cocentre of a fusion category are the pairs of an object and a twisted
  half-braiding (`exists_twistedHalfBraiding_eq_mk`).
* The link with `CategoryTheory.DrinfeldCocenter`, the twisted centre of the double dual
  functor `CategoryTheory.rightDoubleDual`: the twisted half-braidings are the same
  (`twistedHalfBraidingEquiv`), and the two categories have the same objects and morphisms
  (`toTwistedCenter_bijective`, `exists_bijective_categoryTheory_drinfeldCocenter`).
* A category in which the double dual is not the identity: in the category of the unbounded
  monotone maps of the integers, where the double dual of `Y` is `n ↦ Y (n + 1) - 1`, the map
  `n ↦ n + 1` is the only object with a twisted half-braiding (`monotoneMapCat_nonempty_iff`),
  while the unit object is the only object with a half-braiding
  (`monotoneMapCat_nonempty_halfBraiding_iff`); so the Drinfeld centre and the category of
  objects with a twisted half-braiding have no underlying object in common
  (`monotoneMapCat_forget_obj_ne`), and the category has no pivotal structure
  (`monotoneMapCat_isEmpty_pivotalCategory`).
* The right duals: two structures of right duals on `C` give equivalent categories of objects
  with a twisted half-braiding, by a functor that does not change the underlying objects and
  morphisms (`exists_isEquivalence_ofDuals`); so the cocentre of a fusion category does not
  depend on the chosen duals, up to such an equivalence
  (`exists_isEquivalence_cocenterOfDuals`).
-/

namespace TensorCat

namespace DrinfeldCocenterSanity

noncomputable section

open CategoryTheory MonoidalCategory

open DrinfeldCocenter (TwistedHalfBraiding)

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A twisted half-braiding is natural in the variable. -/
theorem twist_naturality {X : C} (γ : TwistedHalfBraiding X) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ (γ.1 Z).hom = (γ.1 Y).hom ≫ (fᘁ)ᘁ ▷ X :=
  γ.2.1 f

/-- The value of a twisted half-braiding at the unit object is the composite of the unitors
and the comparison of the double dual of the unit object with the unit object. -/
theorem twist_unit {X : C} (γ : TwistedHalfBraiding X) :
    (γ.1 (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ (doubleDualUnitIso C).inv ▷ X :=
  γ.2.2.1

/-- The value of a twisted half-braiding at a tensor product is the composite of its values at
the factors, followed by the comparison of double duals. -/
theorem twist_tensor {X : C} (γ : TwistedHalfBraiding X) (Y Z : C) :
    (γ.1 (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (γ.1 Y).hom ▷ Z ≫ (α_ ((Yᘁ : C)ᘁ : C) X Z).hom ≫
        ((Yᘁ : C)ᘁ : C) ◁ (γ.1 Z).hom ≫ (α_ ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C) X).inv ≫
          inv (doubleDualTensorHom Y Z) ▷ X :=
  γ.2.2.2 Y Z

/-- Two twisted half-braidings of an object with the same isomorphisms are equal. -/
theorem twist_ext {X : C} {γ γ' : TwistedHalfBraiding X}
    (h : ∀ Y : C, (γ.1 Y).hom = (γ'.1 Y).hom) : γ = γ' :=
  Subtype.ext (funext fun Y => Iso.ext (h Y))

/-- A morphism of the cocentre is determined by its underlying morphism of `C`: the forgetful
functor is faithful. -/
theorem forget_map_injective {X Y : DrinfeldCocenter.ofRigid C} :
    Function.Injective (fun f : X ⟶ Y => (DrinfeldCocenter.forget C).map f) :=
  fun _ _ h => Subtype.ext h

/-- A morphism of the cocentre commutes with the twisted half-braidings. -/
theorem halfBraiding_comm {X Y : DrinfeldCocenter.ofRigid C} (f : X ⟶ Y) (U : C) :
    (DrinfeldCocenter.forget C).map f ▷ U ≫ (DrinfeldCocenter.halfBraiding Y U).hom =
      (DrinfeldCocenter.halfBraiding X U).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (DrinfeldCocenter.forget C).map f :=
  f.2 U

/-- The morphism of the cocentre given by a morphism of `C` between the underlying objects
that commutes with the twisted half-braidings. -/
def homMk {X Y : DrinfeldCocenter.ofRigid C}
    (f : (DrinfeldCocenter.forget C).obj X ⟶ (DrinfeldCocenter.forget C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (DrinfeldCocenter.halfBraiding Y U).hom =
      (DrinfeldCocenter.halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f) : X ⟶ Y :=
  ⟨f, comm⟩

/-- The underlying morphism of the morphism of the cocentre made from a morphism of `C` that
commutes with the twisted half-braidings is that morphism: with `halfBraiding_comm` and
`forget_map_injective`, the morphisms of the cocentre are exactly the morphisms of `C` that
commute with the twisted half-braidings. -/
theorem forget_map_homMk {X Y : DrinfeldCocenter.ofRigid C}
    (f : (DrinfeldCocenter.forget C).obj X ⟶ (DrinfeldCocenter.forget C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (DrinfeldCocenter.halfBraiding Y U).hom =
      (DrinfeldCocenter.halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f) :
    (DrinfeldCocenter.forget C).map (homMk f comm) = f :=
  rfl

/-- The identities and the composition of the cocentre are those of `C`. -/
theorem forget_map_id_comp {X Y Z : DrinfeldCocenter.ofRigid C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (DrinfeldCocenter.forget C).map (𝟙 X) = 𝟙 ((DrinfeldCocenter.forget C).obj X) ∧
      (DrinfeldCocenter.forget C).map (f ≫ g) =
        (DrinfeldCocenter.forget C).map f ≫ (DrinfeldCocenter.forget C).map g :=
  ⟨rfl, rfl⟩

/-- An object of the cocentre is the pair of its underlying object and its twisted
half-braiding. -/
theorem forget_obj_mk (X : C) (γ : TwistedHalfBraiding X) (U : C) :
    (DrinfeldCocenter.forget C).obj (DrinfeldCocenter.mk X γ) = X ∧
      DrinfeldCocenter.halfBraiding (DrinfeldCocenter.mk X γ) U = γ.1 U :=
  ⟨rfl, rfl⟩

/-- A twisted half-braiding from a family of isomorphisms `X ⊗ Y ≅ Yᘁᘁ ⊗ X` that is natural in
`Y` and compatible with the tensor product: the condition at the unit object follows from
these two. -/
def ofTensor {X : C} (b : ∀ Y : C, X ⊗ Y ≅ ((Yᘁ : C)ᘁ : C) ⊗ X)
    (hn : ∀ {Y Z : C} (f : Y ⟶ Z), X ◁ f ≫ (b Z).hom = (b Y).hom ≫ (fᘁ)ᘁ ▷ X)
    (ht : ∀ Y Z : C, (b (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (b Y).hom ▷ Z ≫ (α_ ((Yᘁ : C)ᘁ : C) X Z).hom ≫
        ((Yᘁ : C)ᘁ : C) ◁ (b Z).hom ≫ (α_ ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C) X).inv ≫
          inv (doubleDualTensorHom Y Z) ▷ X) : TwistedHalfBraiding X :=
  ⟨b, fun _ _ f => hn f, twisted_unit_of_tensor b hn ht, ht⟩

end General

/-! ### Categories of systems of morphism spaces -/

section HomSystem

universe u₁ u₂ u₃

open HomSystem

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]
  {A : Type u₃} [AddGroup A] {H : HomSystem k S A}

/-- In the category of a system of morphism spaces, the value of a twisted half-braiding at a
tensor product is the product of its values at the factors. -/
theorem homSystem_val_tensor {X : H.Cat} (γ : TwistedHalfBraiding X) (Y Z : H.Cat) :
    (γ.1 (Y ⊗ Z)).hom.1 = (γ.1 Y).hom.1 * (γ.1 Z).hom.1 := by
  rw [twist_tensor]
  simp

/-- In the category of a system of morphism spaces, the value of a twisted half-braiding at
the unit object is `1`. -/
theorem homSystem_val_unit {X : H.Cat} (γ : TwistedHalfBraiding X) :
    (γ.1 (𝟙_ H.Cat)).hom.1 = 1 := by
  rw [twist_unit]
  simp

/-- In the category of a system of morphism spaces, a morphism from `Y` to `Z` intertwines
the values of a twisted half-braiding at `Y` and at `Z`. -/
theorem homSystem_val_naturality {X : H.Cat} (γ : TwistedHalfBraiding X) {Y Z : H.Cat}
    (f : Y ⟶ Z) : f.1 * (γ.1 Z).hom.1 = (γ.1 Y).hom.1 * f.1 := by
  have h := congrArg Subtype.val (twist_naturality γ f)
  simpa using h

/-- In the category of a system of morphism spaces, the values of a twisted half-braiding are
units. -/
theorem homSystem_val_mul_inv {X : H.Cat} (γ : TwistedHalfBraiding X) (Y : H.Cat) :
    (γ.1 Y).hom.1 * (γ.1 Y).inv.1 = 1 :=
  congrArg Subtype.val (γ.1 Y).hom_inv_id

/-- Two twisted half-braidings in the category of a system of morphism spaces with the same
values are equal. -/
theorem homSystem_eq_of_val_eq {X : H.Cat} {γ γ' : TwistedHalfBraiding X}
    (h : ∀ Y : H.Cat, (γ.1 Y).hom.1 = (γ'.1 Y).hom.1) : γ = γ' :=
  twist_ext fun Y => hom_ext (h Y)

/-- A morphism of the cocentre of the category of a system of morphism spaces intertwines the
values of the twisted half-braidings of its source and of its target. -/
theorem homSystem_hom_val_comm {P Q : DrinfeldCocenter.ofRigid H.Cat} (f : P ⟶ Q) (U : H.Cat) :
    ((DrinfeldCocenter.forget H.Cat).map f).1 * (DrinfeldCocenter.halfBraiding Q U).hom.1 =
      (DrinfeldCocenter.halfBraiding P U).hom.1 * ((DrinfeldCocenter.forget H.Cat).map f).1 := by
  have h := congrArg Subtype.val (halfBraiding_comm f U)
  simpa using h

/-- When the values lie in a domain, a morphism of the cocentre between two objects whose
twisted half-braidings have different values at some object is zero. -/
theorem homSystem_hom_val_eq_zero [IsDomain S] {P Q : DrinfeldCocenter.ofRigid H.Cat} (f : P ⟶ Q)
    (U : H.Cat)
    (h : (DrinfeldCocenter.halfBraiding P U).hom.1 ≠ (DrinfeldCocenter.halfBraiding Q U).hom.1) :
    ((DrinfeldCocenter.forget H.Cat).map f).1 = 0 := by
  have h1 := homSystem_hom_val_comm f U
  have h2 : ((DrinfeldCocenter.forget H.Cat).map f).1 *
      ((DrinfeldCocenter.halfBraiding Q U).hom.1 - (DrinfeldCocenter.halfBraiding P U).hom.1) =
        0 := by
    rw [mul_sub, h1, mul_comm, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd (sub_eq_zero.mp h3).symm h

/-- When the values lie in a domain, two objects of the cocentre of the category of a system of
morphism spaces whose twisted half-braidings have different values at some object are not
isomorphic. -/
theorem homSystem_isEmpty_iso [IsDomain S] {P Q : DrinfeldCocenter.ofRigid H.Cat} (U : H.Cat)
    (h : (DrinfeldCocenter.halfBraiding P U).hom.1 ≠ (DrinfeldCocenter.halfBraiding Q U).hom.1) :
    IsEmpty (P ≅ Q) := by
  refine ⟨fun e => ?_⟩
  have h0 := homSystem_hom_val_eq_zero e.hom U h
  have h1 := congrArg (fun f => ((DrinfeldCocenter.forget H.Cat).map f).1) e.hom_inv_id
  simp only [Functor.map_comp, comp_val] at h1
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- A twisted half-braiding in the category of a system of morphism spaces from a
multiplicative family of units of the ring of values that lie in the right spaces of
morphisms, with their inverses, and commute with the morphisms. -/
def ofUnits (X : H.Cat) (χ : A → Sˣ) (hmul : ∀ a b, χ (a + b) = χ a * χ b)
    (hmem : ∀ a, (χ a : S) ∈ H.hom (X.as + a) (- -a + X.as))
    (hinv : ∀ a, (((χ a)⁻¹ : Sˣ) : S) ∈ H.hom (- -a + X.as) (X.as + a))
    (hnat : ∀ {a b : A} {x : S}, x ∈ H.hom a b → x * χ b = χ a * x) : TwistedHalfBraiding X :=
  ofTensor
    (fun Y =>
      { hom := ⟨χ Y.as, hmem Y.as⟩
        inv := ⟨((χ Y.as)⁻¹ : Sˣ), hinv Y.as⟩
        hom_inv_id := hom_ext (by simp)
        inv_hom_id := hom_ext (by simp) })
    (fun {Y Z} f => hom_ext (by
      change f.1 * (χ Z.as : S) = (χ Y.as : S) * ((fᘁ)ᘁ).1
      rw [rightAdjointMate_val, rightAdjointMate_val]
      exact hnat f.2))
    (fun Y Z => hom_ext (by
      change (χ (Y.as + Z.as) : S) = _
      simp [hmul]))

/-- The values of the twisted half-braiding of a family of units are the units. -/
theorem ofUnits_val (X : H.Cat) (χ : A → Sˣ) (hmul : ∀ a b, χ (a + b) = χ a * χ b)
    (hmem : ∀ a, (χ a : S) ∈ H.hom (X.as + a) (- -a + X.as))
    (hinv : ∀ a, (((χ a)⁻¹ : Sˣ) : S) ∈ H.hom (- -a + X.as) (X.as + a))
    (hnat : ∀ {a b : A} {x : S}, x ∈ H.hom a b → x * χ b = χ a * x) (Y : H.Cat) :
    ((ofUnits X χ hmul hmem hinv hnat).1 Y).hom.1 = χ Y.as :=
  rfl

end HomSystem

/-! ### Discrete categories of groups -/

section Discrete

universe u₁ u₂ u₃

open HomSystem

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]

/-- In the discrete category of a group with values in a nontrivial ring, an object that does
not commute with some element of the group has no twisted half-braiding. -/
theorem discrete_isEmpty_of_not_commute [Nontrivial S] {A : Type u₃} [AddGroup A]
    (X : (discrete k S A).Cat) (a : A) (h : X.as + a ≠ a + X.as) :
    IsEmpty (TwistedHalfBraiding X) := by
  refine ⟨fun γ => ?_⟩
  have h0 : (γ.1 ⟨a⟩).hom.1 = 0 := (γ.1 ⟨a⟩).hom.2 (by
    change X.as + a ≠ - -a + X.as
    rwa [neg_neg])
  have h1 := homSystem_val_mul_inv γ ⟨a⟩
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- The transposition `(0 1)` of the symmetric group on three letters, an object of the
discrete category of this group with integer values, has no twisted half-braiding: it does not
commute with the transposition `(1 2)`. -/
theorem perm_three_isEmpty :
    IsEmpty (TwistedHalfBraiding
      (⟨Additive.ofMul (Equiv.swap 0 1)⟩ : (discrete ℤ ℤ (Additive (Equiv.Perm (Fin 3)))).Cat)) :=
  discrete_isEmpty_of_not_commute _ (Additive.ofMul (Equiv.swap 1 2)) (by decide)

variable {A : Type u₃} [AddCommGroup A]

/-- In the discrete category of a commutative group, a character of the group with values in
the units gives a twisted half-braiding on every object, with the values of the character. -/
def ofCharacter (X : (discrete k S A).Cat) (χ : Multiplicative A →* Sˣ) :
    TwistedHalfBraiding X :=
  ofUnits X (fun a => χ (Multiplicative.ofAdd a)) (fun _ _ => map_mul χ _ _)
    (fun a h => absurd (by rw [neg_neg, add_comm]) h)
    (fun a h => absurd (by rw [neg_neg, add_comm]) h)
    (fun {a b x} hx => by
      by_cases hab : a = b
      · rw [hab, mul_comm]
      · rw [hx hab, zero_mul, mul_zero])

/-- The values of the twisted half-braiding of a character are the values of the character. -/
theorem ofCharacter_val (X : (discrete k S A).Cat) (χ : Multiplicative A →* Sˣ)
    (Y : (discrete k S A).Cat) :
    ((ofCharacter X χ).1 Y).hom.1 = χ (Multiplicative.ofAdd Y.as) :=
  rfl

/-- The character of a twisted half-braiding in the discrete category of a commutative group:
its values, which are units and multiplicative. -/
def character {X : (discrete k S A).Cat} (γ : TwistedHalfBraiding X) :
    Multiplicative A →* Sˣ where
  toFun a := Units.mkOfMulEqOne (γ.1 ⟨a.toAdd⟩).hom.1 (γ.1 ⟨a.toAdd⟩).inv.1
    (homSystem_val_mul_inv γ ⟨a.toAdd⟩)
  map_one' := Units.ext (homSystem_val_unit γ)
  map_mul' a b := Units.ext (homSystem_val_tensor γ ⟨a.toAdd⟩ ⟨b.toAdd⟩)

/-- In the discrete category of a commutative group `A`, the twisted half-braidings of every
object are the characters of `A` with values in the units of the ring of values. -/
def characterEquiv (X : (discrete k S A).Cat) :
    TwistedHalfBraiding X ≃ (Multiplicative A →* Sˣ) where
  toFun := character
  invFun := ofCharacter X
  left_inv _ := homSystem_eq_of_val_eq fun _ => rfl
  right_inv _ := MonoidHom.ext fun _ => Units.ext rfl

/-- In the discrete category of the group with two elements, the square of every value of a
twisted half-braiding is `1`. -/
theorem zmod_two_val_sq {X : (discrete k S (ZMod 2)).Cat} (γ : TwistedHalfBraiding X)
    (Y : (discrete k S (ZMod 2)).Cat) : (γ.1 Y).hom.1 ^ 2 = 1 := by
  have h : Y ⊗ Y = 𝟙_ (discrete k S (ZMod 2)).Cat :=
    congrArg HomSystem.Cat.mk (CharTwo.add_self_eq_zero Y.as)
  have h1 := homSystem_val_tensor γ Y Y
  rw [h, homSystem_val_unit] at h1
  rw [sq, ← h1]

/-- The character of the group with two elements, with integer values, that sends the
element `1` to `-1`. -/
def signCharacter : Multiplicative (ZMod 2) →* ℤˣ where
  toFun a := if a.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- The unit object of the discrete category of the group with two elements, with integer
values, has two twisted half-braidings, of the trivial character and of the character with the
value `-1`, and the two objects of the cocentre so obtained are not isomorphic. -/
theorem zmod_two_isEmpty_iso :
    IsEmpty (DrinfeldCocenter.mk (𝟙_ (discrete ℤ ℤ (ZMod 2)).Cat) (ofCharacter _ 1) ≅
      DrinfeldCocenter.mk (𝟙_ (discrete ℤ ℤ (ZMod 2)).Cat) (ofCharacter _ signCharacter)) :=
  homSystem_isEmpty_iso ⟨1⟩ (by
    change ((1 : ℤˣ) : ℤ) ≠ ((-1 : ℤˣ) : ℤ)
    decide)

end Discrete

/-! ### The category of the ordered group of integers -/

section Order

universe u₁ u₂

open HomSystem

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]

/-- In the category of the ordered group of integers, where there is a morphism of value `1`
from `a` to `b` whenever `a ≤ b`, every value of a twisted half-braiding is `1`. -/
theorem ofLE_int_val_eq_one {X : (ofLE k S ℤ).Cat} (γ : TwistedHalfBraiding X)
    (Y : (ofLE k S ℤ).Cat) : (γ.1 Y).hom.1 = 1 := by
  rcases le_total Y.as 0 with h | h
  · have h1 := homSystem_val_naturality γ
      (HomSystem.homMk (1 : S) (mem_ofLE_of_le h 1) : Y ⟶ 𝟙_ (ofLE k S ℤ).Cat)
    rw [homMk_val, one_mul, mul_one, homSystem_val_unit] at h1
    exact h1.symm
  · have h1 := homSystem_val_naturality γ
      (HomSystem.homMk (1 : S) (mem_ofLE_of_le h 1) : 𝟙_ (ofLE k S ℤ).Cat ⟶ Y)
    rw [homMk_val, one_mul, mul_one, homSystem_val_unit] at h1
    exact h1

/-- The twisted half-braiding with all values `1` on an object of the category of the ordered
group of integers. -/
def ofLEIntTrivial (X : (ofLE k S ℤ).Cat) : TwistedHalfBraiding X :=
  ofUnits X (fun _ => 1) (fun _ _ => (one_mul 1).symm)
    (fun a => mem_ofLE_of_le (by rw [neg_neg, add_comm]) _)
    (fun a => mem_ofLE_of_le (by rw [neg_neg, add_comm]) _)
    (fun {_ _ x} _ => by rw [Units.val_one, mul_one, one_mul])

/-- Every object of the category of the ordered group of integers has exactly one twisted
half-braiding: the one with all values `1`. -/
theorem ofLE_int_eq_trivial {X : (ofLE k S ℤ).Cat} (γ : TwistedHalfBraiding X) :
    γ = ofLEIntTrivial X :=
  homSystem_eq_of_val_eq fun Y => by rw [ofLE_int_val_eq_one, ofLE_int_val_eq_one]

end Order

/-! ### Pivotal categories -/

section HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two half-braidings of an object with the same isomorphisms are equal. -/
theorem halfBraiding_eq_of_β_eq {X : C} {σ τ : HalfBraiding X}
    (h : ∀ Y : C, (σ.β Y).hom = (τ.β Y).hom) : σ = τ := by
  cases σ
  cases τ
  congr
  funext Y
  exact Iso.ext (h Y)

end HalfBraiding

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

open PivotalCategoryB

/-- The pivotal isomorphism of a tensor product is made of the pivotal isomorphisms of the
factors and the comparison of double duals. -/
theorem pivotalIso_tensor_hom (Y Z : C) :
    (pivotalIso (Y ⊗ Z)).hom =
      (pivotalIso Y).hom ▷ Z ≫ ((Yᘁ : C)ᘁ : C) ◁ (pivotalIso Z).hom ≫
        inv (doubleDualTensorHom Y Z) := by
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def, ← pivotalIso_tensor, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- The inverse of the pivotal isomorphism of a tensor product is made of the comparison of
double duals and the inverses of the pivotal isomorphisms of the factors. -/
theorem pivotalIso_tensor_inv (Y Z : C) :
    (pivotalIso (Y ⊗ Z)).inv =
      doubleDualTensorHom Y Z ≫ (pivotalIso Y).inv ▷ ((Zᘁ : C)ᘁ : C) ≫
        Y ◁ (pivotalIso Z).inv := by
  rw [← cancel_epi (pivotalIso (Y ⊗ Z)).hom, Iso.hom_inv_id, pivotalIso_tensor_hom]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv]

/-- In a pivotal category a half-braiding on `X` gives a twisted half-braiding on `X`: the
half-braiding followed by the pivotal isomorphism of the variable. -/
def ofHalfBraiding {X : C} (σ : HalfBraiding X) : TwistedHalfBraiding X :=
  ofTensor (fun Y => σ.β Y ≪≫ whiskerRightIso (pivotalIso Y) X)
    (fun {Y Z} f => by
      simp only [Iso.trans_hom, whiskerRightIso_hom]
      rw [← Category.assoc, σ.naturality, Category.assoc, Category.assoc, ← comp_whiskerRight,
        ← comp_whiskerRight, pivotalIso_naturality])
    (fun Y Z => by
      simp only [Iso.trans_hom, whiskerRightIso_hom]
      rw [σ.monoidal, pivotalIso_tensor_hom]
      calc _ = (α_ X Y Z).inv ≫ (σ.β Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
            (Y ◁ (σ.β Z).hom ≫ (pivotalIso Y).hom ▷ (Z ⊗ X)) ≫
            ((Yᘁ : C)ᘁ : C) ◁ (pivotalIso Z).hom ▷ X ≫
            (α_ ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C) X).inv ≫
            inv (doubleDualTensorHom Y Z) ▷ X := by
            monoidal
        _ = _ := by
            rw [whisker_exchange]
            monoidal)

/-- In a pivotal category a twisted half-braiding on `X` gives a half-braiding on `X`: the
twisted half-braiding followed by the inverse of the pivotal isomorphism of the variable. -/
def toHalfBraiding {X : C} (γ : TwistedHalfBraiding X) : HalfBraiding X where
  β Y := γ.1 Y ≪≫ whiskerRightIso (pivotalIso Y).symm X
  monoidal Y Z := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [twist_tensor, pivotalIso_tensor_inv]
    simp only [Category.assoc, comp_whiskerRight, inv_hom_whiskerRight'_assoc]
    calc _ = (α_ X Y Z).inv ≫ (γ.1 Y).hom ▷ Z ≫ (α_ ((Yᘁ : C)ᘁ : C) X Z).hom ≫
          (((Yᘁ : C)ᘁ : C) ◁ (γ.1 Z).hom ≫ (pivotalIso Y).inv ▷ (((Zᘁ : C)ᘁ : C) ⊗ X)) ≫
          Y ◁ (pivotalIso Z).inv ▷ X ≫ (α_ Y Z X).inv := by
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  naturality {Y Z} f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    have h : (fᘁ)ᘁ ≫ (pivotalIso Z).inv = (pivotalIso Y).inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, pivotalIso_naturality, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, twist_naturality, Category.assoc, Category.assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, h]

/-- The twisted half-braiding of a half-braiding is the half-braiding followed by the pivotal
isomorphism. -/
@[simp]
theorem ofHalfBraiding_hom {X : C} (σ : HalfBraiding X) (Y : C) :
    ((ofHalfBraiding σ).1 Y).hom = (σ.β Y).hom ≫ (pivotalIso Y).hom ▷ X :=
  rfl

/-- The half-braiding of a twisted half-braiding is the twisted half-braiding followed by the
inverse of the pivotal isomorphism. -/
@[simp]
theorem toHalfBraiding_hom {X : C} (γ : TwistedHalfBraiding X) (Y : C) :
    ((toHalfBraiding γ).β Y).hom = (γ.1 Y).hom ≫ (pivotalIso Y).inv ▷ X :=
  rfl

/-- In a pivotal category the half-braidings and the twisted half-braidings of an object
correspond to each other, through the pivotal isomorphisms. -/
def halfBraidingEquiv (X : C) : HalfBraiding X ≃ TwistedHalfBraiding X where
  toFun := ofHalfBraiding
  invFun := toHalfBraiding
  left_inv σ := halfBraiding_eq_of_β_eq fun Y => by simp
  right_inv γ := twist_ext fun Y => by simp

/-- In a pivotal category, turning a twisted half-braiding into a half-braiding and back
gives the twisted half-braiding again. -/
theorem ofHalfBraiding_toHalfBraiding {X : C} (γ : TwistedHalfBraiding X) :
    ofHalfBraiding (toHalfBraiding γ) = γ :=
  (halfBraidingEquiv X).right_inv γ

/-- In a pivotal category a morphism commutes with two half-braidings if and only if it
commutes with the twisted half-braidings that they give. -/
theorem comm_ofHalfBraiding_iff {X Y : C} (σ : HalfBraiding X) (τ : HalfBraiding Y) (f : X ⟶ Y)
    (U : C) :
    f ▷ U ≫ ((ofHalfBraiding τ).1 U).hom =
        ((ofHalfBraiding σ).1 U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f ↔
      f ▷ U ≫ (τ.β U).hom = (σ.β U).hom ≫ U ◁ f := by
  rw [ofHalfBraiding_hom, ofHalfBraiding_hom, Category.assoc, ← whisker_exchange,
    ← Category.assoc, ← Category.assoc, cancel_mono]

variable (C) in
/-- In a pivotal category, the functor from the Drinfeld centre to the Drinfeld cocentre: an
object with a half-braiding goes to the same object with the half-braiding followed by the
pivotal isomorphisms, and a morphism goes to itself. -/
def ofCenter : DrinfeldCenter C ⥤ DrinfeldCocenter.ofRigid C where
  obj X := DrinfeldCocenter.mk ((DrinfeldCenter.forget C).obj X)
    (ofHalfBraiding (Sigma.snd (show Center C from X)))
  map {X Y} f := homMk ((DrinfeldCenter.forget C).map f) (fun U =>
    (comm_ofHalfBraiding_iff _ _ _ U).mpr (DrinfeldCenter.halfBraiding_comm f U))

/-- The functor from the centre to the cocentre does not change the underlying object. -/
theorem forget_obj_ofCenter (X : DrinfeldCenter C) :
    (DrinfeldCocenter.forget C).obj ((ofCenter C).obj X) = (DrinfeldCenter.forget C).obj X :=
  rfl

/-- The functor from the centre to the cocentre does not change the underlying morphism. -/
theorem forget_map_ofCenter {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    (DrinfeldCocenter.forget C).map ((ofCenter C).map f) = (DrinfeldCenter.forget C).map f :=
  rfl

/-- The twisted half-braiding of the image of an object of the centre is its half-braiding
followed by the pivotal isomorphism. -/
theorem halfBraiding_ofCenter (X : DrinfeldCenter C) (U : C) :
    (DrinfeldCocenter.halfBraiding ((ofCenter C).obj X) U).hom =
      (DrinfeldCenter.halfBraiding X U).hom ≫
        (pivotalIso U).hom ▷ (DrinfeldCenter.forget C).obj X :=
  rfl

instance : (ofCenter C).Faithful where
  map_injective h := DrinfeldCenter.hom_ext (congrArg Subtype.val h)

instance : (ofCenter C).Full where
  map_surjective g :=
    ⟨DrinfeldCenter.homMk ((DrinfeldCocenter.forget C).map g) (fun U =>
      (comm_ofHalfBraiding_iff _ _ _ U).mp (halfBraiding_comm g U)), rfl⟩

instance : (ofCenter C).EssSurj where
  mem_essImage P :=
    ⟨DrinfeldCenter.mk ((DrinfeldCocenter.forget C).obj P)
      (toHalfBraiding (show (X : C) × TwistedHalfBraiding X from P).2),
      ⟨eqToIso (congrArg (DrinfeldCocenter.mk ((DrinfeldCocenter.forget C).obj P))
        (ofHalfBraiding_toHalfBraiding (show (X : C) × TwistedHalfBraiding X from P).2))⟩⟩

/-- In a pivotal category the functor from the Drinfeld centre to the Drinfeld cocentre is an
equivalence of categories: it is full, faithful and essentially surjective. -/
theorem ofCenter_isEquivalence : (ofCenter C).IsEquivalence where

end Pivotal

/-! ### The unit object -/

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A twisted half-braiding on the unit object is a pivotal structure: the isomorphisms
`Y ≅ 𝟙 ⊗ Y ≅ Yᘁᘁ ⊗ 𝟙 ≅ Yᘁᘁ` are natural and compatible with the tensor product. -/
@[reducible]
def pivotalOfUnit (γ : TwistedHalfBraiding (𝟙_ C)) : PivotalCategoryB C where
  pivotalIso Y := (λ_ Y).symm ≪≫ γ.1 Y ≪≫ ρ_ _
  pivotalIso_naturality {Y Z} f := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [leftUnitor_inv_naturality_assoc, ← Category.assoc ((𝟙_ C) ◁ f), twist_naturality]
    simp only [Category.assoc, rightUnitor_naturality]
  pivotalIso_tensor Y Z := by
    simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorHom_def]
    rw [twist_tensor]
    simp only [Category.assoc]
    rw [rightUnitor_naturality_assoc, IsIso.inv_hom_id, Category.comp_id]
    monoidal

/-- A pivotal structure gives the unit object a twisted half-braiding: the isomorphisms
`𝟙 ⊗ Y ≅ Y ≅ Yᘁᘁ ≅ Yᘁᘁ ⊗ 𝟙` made of the unitors and the pivotal isomorphism. -/
def unitOfPivotal (P : PivotalCategoryB C) : TwistedHalfBraiding (𝟙_ C) :=
  ofTensor (fun Y => λ_ Y ≪≫ P.pivotalIso Y ≪≫ (ρ_ _).symm)
    (fun {Y Z} f => by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [leftUnitor_naturality_assoc, ← Category.assoc f, P.pivotalIso_naturality,
        Category.assoc, rightUnitor_inv_naturality])
    (fun Y Z => by
      simp only [Iso.trans_hom, Iso.symm_hom]
      rw [@pivotalIso_tensor_hom _ _ _ _ P]
      simp only [Category.assoc]
      rw [rightUnitor_inv_naturality]
      monoidal)

/-- The pivotal structure of the twisted half-braiding of a pivotal structure is the pivotal
structure. -/
theorem pivotalOfUnit_unitOfPivotal (P : PivotalCategoryB C) :
    pivotalOfUnit (unitOfPivotal P) = P := by
  have h : (pivotalOfUnit (unitOfPivotal P)).pivotalIso = P.pivotalIso := funext fun Y =>
    Iso.ext (by
      change (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (P.pivotalIso Y).hom ≫ (ρ_ _).inv) ≫ (ρ_ _).hom = _
      simp)
  obtain ⟨p, hn, ht⟩ := P
  change PivotalCategoryB.mk _ _ _ = _
  congr 1

/-- The twisted half-braiding of the pivotal structure of a twisted half-braiding on the unit
object is the twisted half-braiding. -/
theorem unitOfPivotal_pivotalOfUnit (γ : TwistedHalfBraiding (𝟙_ C)) :
    unitOfPivotal (pivotalOfUnit γ) = γ :=
  twist_ext fun Y => by
    change (λ_ Y).hom ≫ ((λ_ Y).inv ≫ (γ.1 Y).hom ≫ (ρ_ _).hom) ≫ (ρ_ _).inv = _
    simp

end Unit

/-! ### The link with the twisted centre of the double dual functor -/

section Link

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The comparison of the double duals of a tensor product that makes the double dual functor
`CategoryTheory.rightDoubleDual` monoidal is the inverse of
`CategoryTheory.doubleDualTensorHom`. -/
theorem μ_rightDoubleDual (Y Z : C) :
    Functor.LaxMonoidal.μ (rightDoubleDual C) Y Z = inv (doubleDualTensorHom Y Z) :=
  IsIso.eq_inv_of_hom_inv_id (f := doubleDualTensorHom Y Z)
    (Functor.Monoidal.μIso (rightDoubleDual C) Y Z).inv_hom_id

/-- The link. The twisted half-braidings of an object are those of
`CategoryTheory.TwistedHalfBraiding` for the double dual functor
`CategoryTheory.rightDoubleDual`, with the same isomorphisms. -/
def twistedHalfBraidingEquiv (X : C) :
    TwistedHalfBraiding X ≃ CategoryTheory.TwistedHalfBraiding (rightDoubleDual C) X where
  toFun γ :=
    { β := γ.1
      monoidal := fun U U' => by
        rw [μ_rightDoubleDual]
        exact twist_tensor γ U U'
      naturality := fun f => twist_naturality γ f }
  invFun b := ofTensor b.β (fun f => b.naturality f) (fun U U' => by
    rw [← μ_rightDoubleDual]
    exact b.monoidal U U')
  left_inv γ := twist_ext fun _ => rfl
  right_inv b := rfl

/-- The isomorphisms of the twisted half-braiding of `CategoryTheory.TwistedHalfBraiding` that
corresponds to a twisted half-braiding are its isomorphisms. -/
theorem twistedHalfBraidingEquiv_β (X : C) (γ : TwistedHalfBraiding X) (U : C) :
    (twistedHalfBraidingEquiv X γ).β U = γ.1 U :=
  rfl

variable (C) in
/-- The link. The functor from the category of objects with a twisted half-braiding to
`CategoryTheory.DrinfeldCocenter`, the twisted centre of the double dual functor: it does not
change the underlying objects, the isomorphisms and the underlying morphisms. -/
def toTwistedCenter : DrinfeldCocenter.ofRigid C ⥤ CategoryTheory.DrinfeldCocenter C where
  obj P := ⟨(DrinfeldCocenter.forget C).obj P,
    twistedHalfBraidingEquiv _ (show (X : C) × TwistedHalfBraiding X from P).2⟩
  map f := ⟨(DrinfeldCocenter.forget C).map f, fun U => halfBraiding_comm f U⟩

/-- The link. The functor to `CategoryTheory.DrinfeldCocenter` is a bijection on objects and on
the morphisms between two objects: the category of objects with a twisted half-braiding is
`CategoryTheory.DrinfeldCocenter`, with the same objects and morphisms. -/
theorem toTwistedCenter_bijective :
    Function.Bijective (toTwistedCenter C).obj ∧
      ∀ P Q : DrinfeldCocenter.ofRigid C,
        Function.Bijective (fun f : P ⟶ Q => (toTwistedCenter C).map f) := by
  refine ⟨⟨fun P Q h => ?_, fun R => ?_⟩, fun P Q => ⟨fun f g h => ?_, fun g => ?_⟩⟩
  · obtain ⟨X, γ⟩ := P
    obtain ⟨Y, δ⟩ := Q
    have h1 : X = Y := congrArg Sigma.fst h
    subst h1
    have h2 : twistedHalfBraidingEquiv X γ = twistedHalfBraidingEquiv X δ :=
      eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk X) ((twistedHalfBraidingEquiv X).injective h2)
  · exact ⟨DrinfeldCocenter.mk R.1 ((twistedHalfBraidingEquiv R.1).symm R.2), rfl⟩
  · exact forget_map_injective (congrArg TwistedCenter.Hom.f h)
  · exact ⟨homMk g.f g.comm, rfl⟩

end Link

/-! ### Two structures of right duals -/

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The category of the objects of `C` with a twisted half-braiding when the right duals of
`C` are those of the structure `r`. -/
def ofDuals (r : RightRigidCategory C) : Cat.{v, max u v} :=
  @DrinfeldCocenter.ofRigid C _ _ r

/-- The functor to `C` that forgets the twisted half-braiding, when the right duals of `C` are
those of the structure `r`. -/
def forgetOfDuals (r : RightRigidCategory C) : ofDuals r ⥤ C :=
  @DrinfeldCocenter.forget C _ _ r

variable (r₁ r₂ : RightRigidCategory C)

open RightRigidCategory (doubleDualChange doubleDualChangeIso)

/-- A twisted half-braiding for the right duals of `r₁` gives a twisted half-braiding for the
right duals of `r₂`: the twisted half-braiding followed by the comparison of the double duals
of the variable for `r₁` and for `r₂`. -/
def changeDuals {X : C} (γ : @TwistedHalfBraiding C _ _ r₁ X) : @TwistedHalfBraiding C _ _ r₂ X :=
  @ofTensor C _ _ r₂ X (fun Y => γ.1 Y ≪≫ whiskerRightIso (doubleDualChangeIso r₁ r₂ Y) X)
    (fun {Y Z} f => by
      simp only [Iso.trans_hom, whiskerRightIso_hom, RightRigidCategory.doubleDualChangeIso_hom]
      rw [← Category.assoc, @twist_naturality C _ _ r₁ X γ, Category.assoc, Category.assoc,
        ← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (fun t => (γ.1 Y).hom ≫ t ▷ X)
        (RightRigidCategory.doubleDualChange_naturality r₁ r₂ f))
    (fun Y Z => by
      simp only [Iso.trans_hom, whiskerRightIso_hom, RightRigidCategory.doubleDualChangeIso_hom]
      rw [@twist_tensor C _ _ r₁ X γ Y Z]
      simp only [Category.assoc]
      rw [← comp_whiskerRight, RightRigidCategory.inv_doubleDualTensorHom_comp_doubleDualChange,
        MonoidalCategory.tensorHom_def, comp_whiskerRight, comp_whiskerRight]
      calc _ = (α_ X Y Z).inv ≫ (γ.1 Y).hom ▷ Z ≫ (α_ (r₁.dual (r₁.dual Y)) X Z).hom ≫
            (r₁.dual (r₁.dual Y) ◁ (γ.1 Z).hom ≫
              doubleDualChange r₁ r₂ Y ▷ (r₁.dual (r₁.dual Z) ⊗ X)) ≫
            r₂.dual (r₂.dual Y) ◁ doubleDualChange r₁ r₂ Z ▷ X ≫
            (α_ (r₂.dual (r₂.dual Y)) (r₂.dual (r₂.dual Z)) X).inv ≫
            inv (@doubleDualTensorHom C _ _ r₂ Y Z) ▷ X := by
            monoidal
        _ = _ := by
            rw [whisker_exchange]
            monoidal)

/-- The twisted half-braiding for the right duals of `r₂` given by a twisted half-braiding for
the right duals of `r₁` is that twisted half-braiding followed by the comparison of the double
duals. -/
theorem changeDuals_hom {X : C} (γ : @TwistedHalfBraiding C _ _ r₁ X) (Y : C) :
    ((changeDuals r₁ r₂ γ).1 Y).hom = (γ.1 Y).hom ≫ doubleDualChange r₁ r₂ Y ▷ X :=
  rfl

/-- Changing the right duals and changing them back gives the twisted half-braiding again. -/
theorem changeDuals_changeDuals {X : C} (γ : @TwistedHalfBraiding C _ _ r₁ X) :
    changeDuals r₂ r₁ (changeDuals r₁ r₂ γ) = γ :=
  @twist_ext C _ _ r₁ X _ _ fun Y => by
    rw [changeDuals_hom, changeDuals_hom, Category.assoc, ← comp_whiskerRight,
      RightRigidCategory.doubleDualChange_comp, RightRigidCategory.doubleDualChange_self,
      id_whiskerRight, Category.comp_id]

/-- A morphism commutes with two twisted half-braidings for the right duals of `r₁` if and
only if it commutes with the twisted half-braidings for the right duals of `r₂` that they
give. -/
theorem comm_changeDuals_iff {X Y : C} (γ : @TwistedHalfBraiding C _ _ r₁ X)
    (γ' : @TwistedHalfBraiding C _ _ r₁ Y) (f : X ⟶ Y) (U : C) :
    f ▷ U ≫ ((changeDuals r₁ r₂ γ').1 U).hom =
        ((changeDuals r₁ r₂ γ).1 U).hom ≫ r₂.dual (r₂.dual U) ◁ f ↔
      f ▷ U ≫ (γ'.1 U).hom = (γ.1 U).hom ≫ r₁.dual (r₁.dual U) ◁ f := by
  rw [changeDuals_hom, changeDuals_hom, Category.assoc, ← whisker_exchange,
    ← Category.assoc, ← Category.assoc]
  exact cancel_mono ((doubleDualChangeIso r₁ r₂ U).hom ▷ Y)

/-- The functor that changes the right duals from those of `r₁` to those of `r₂`: an object
with a twisted half-braiding goes to the same object with the twisted half-braiding followed
by the comparison of the double duals, and a morphism goes to itself. -/
def changeDualsFunctor : ofDuals r₁ ⥤ ofDuals r₂ where
  obj P := @DrinfeldCocenter.mk C _ _ r₂ ((forgetOfDuals r₁).obj P)
    (changeDuals r₁ r₂ (show (X : C) × @TwistedHalfBraiding C _ _ r₁ X from P).2)
  map {P Q} f := @homMk C _ _ r₂ _ _ ((forgetOfDuals r₁).map f) (fun U =>
    (comm_changeDuals_iff r₁ r₂ _ _ _ U).mpr (@halfBraiding_comm C _ _ r₁ P Q f U))

instance : (changeDualsFunctor r₁ r₂).Faithful where
  map_injective {P Q} f g h := @forget_map_injective C _ _ r₁ P Q f g
    (congrArg (fun t => (forgetOfDuals r₂).map t) h)

instance : (changeDualsFunctor r₁ r₂).Full where
  map_surjective {P Q} g :=
    ⟨@homMk C _ _ r₁ P Q ((forgetOfDuals r₂).map g) (fun U =>
      (comm_changeDuals_iff r₁ r₂ _ _ _ U).mp (@halfBraiding_comm C _ _ r₂ _ _ g U)), rfl⟩

instance : (changeDualsFunctor r₁ r₂).EssSurj where
  mem_essImage Q :=
    ⟨(changeDualsFunctor r₂ r₁).obj Q,
      ⟨eqToIso (congrArg (@DrinfeldCocenter.mk C _ _ r₂ ((forgetOfDuals r₂).obj Q))
        (changeDuals_changeDuals r₂ r₁
          (show (X : C) × @TwistedHalfBraiding C _ _ r₂ X from Q).2))⟩⟩

/-- The functor that changes the right duals is an equivalence of categories: it is full,
faithful and essentially surjective. -/
theorem changeDualsFunctor_isEquivalence : (changeDualsFunctor r₁ r₂).IsEquivalence where

/-- The category of objects with a twisted half-braiding does not depend on the right duals
that are chosen, up to an equivalence over `C`: for two structures `r₁` and `r₂` of right duals
on a monoidal category `C`, the categories for the duals of `r₁` and for the duals of `r₂` are
equivalent, by a functor that does not change the underlying objects and morphisms. -/
theorem exists_isEquivalence_ofDuals :
    ∃ F : ofDuals r₁ ⥤ ofDuals r₂,
      F.IsEquivalence ∧ F ⋙ forgetOfDuals r₂ = forgetOfDuals r₁ :=
  ⟨changeDualsFunctor r₁ r₂, changeDualsFunctor_isEquivalence r₁ r₂, rfl⟩

end Duals

section FusionDuals

universe w

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The Drinfeld cocentre of a fusion category `C` over `k` when the right duals of `C` are
those of the structure `r`. -/
def cocenterOfDuals (r : RightRigidCategory C) : Cat.{v, max u v} :=
  @DrinfeldCocenter k _ C _ _ _ _ _ r

/-- The Drinfeld cocentre of a fusion category does not depend on the right duals that are
chosen, up to an equivalence over the category: for two structures `r₁` and `r₂` of right duals
on a fusion category `C`, the Drinfeld cocentres of `C` with the duals of `r₁` and with the
duals of `r₂` are equivalent, by a functor that does not change the underlying objects and
morphisms. -/
theorem exists_isEquivalence_cocenterOfDuals (r₁ r₂ : RightRigidCategory C) :
    ∃ F : cocenterOfDuals k C r₁ ⥤ cocenterOfDuals k C r₂,
      F.IsEquivalence ∧ F ⋙ forgetOfDuals r₂ = forgetOfDuals r₁ :=
  exists_isEquivalence_ofDuals r₁ r₂

end FusionDuals

/-! ### Unbounded monotone maps of the integers -/

section MonotoneMap

open MonotoneMapCat

/-- In the category of unbounded monotone maps of the integers, where the double dual of `Y`
is the map `n ↦ Y (n + 1) - 1`, the components of a twisted half-braiding on `X` say that `X`
followed by `Y` is the double dual of `Y` followed by `X`. -/
theorem monotoneMapCat_toFun_toFun {X : MonotoneMapCat} (γ : TwistedHalfBraiding X)
    (Y : MonotoneMapCat) (n : ℤ) : Y.toFun (X.toFun n) = X.toFun (Y.toFun (n + 1) - 1) := by
  have h := toFun_eq_of_iso (γ.1 Y) n
  rw [tensorObj_toFun, tensorObj_toFun, rightDual_rightDual_toFun] at h
  exact h

/-- The twisted half-braiding on the map `n ↦ n + 1` in the category of unbounded monotone maps
of the integers: this map followed by `Y` is the double dual of `Y` followed by this map. -/
def translateOneBraiding : TwistedHalfBraiding (translate 1) :=
  ⟨fun Y => isoOfEq fun n => by
      rw [tensorObj_toFun, tensorObj_toFun, rightDual_rightDual_toFun, translate_toFun,
        translate_toFun]
      omega,
    fun _ _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- In the category of unbounded monotone maps of the integers, the map `n ↦ n + 1` is the only
object with a twisted half-braiding. -/
theorem monotoneMapCat_nonempty_iff (X : MonotoneMapCat) :
    Nonempty (TwistedHalfBraiding X) ↔ X = translate 1 := by
  constructor
  · rintro ⟨γ⟩
    have ht : ∀ c : ℤ, X.toFun c = c + X.toFun 0 := fun c => by
      have h := monotoneMapCat_toFun_toFun γ (translate c) 0
      simp only [translate_toFun] at h
      have hc : (0 + 1 + c - 1 : ℤ) = c := by omega
      rw [hc] at h
      omega
    have hd := monotoneMapCat_toFun_toFun γ double 0
    simp only [double_toFun] at hd
    rw [ht (2 * (0 + 1) - 1)] at hd
    exact MonotoneMapCat.ext fun n => by
      rw [ht n, translate_toFun]
      omega
  · rintro rfl
    exact ⟨translateOneBraiding⟩

/-- In the category of unbounded monotone maps of the integers, the unit object is the only
object with a half-braiding. -/
theorem monotoneMapCat_nonempty_halfBraiding_iff (X : MonotoneMapCat) :
    Nonempty (HalfBraiding X) ↔ X = 𝟙_ MonotoneMapCat := by
  constructor
  · rintro ⟨σ⟩
    have hY : ∀ (Y : MonotoneMapCat) (n : ℤ), Y.toFun (X.toFun n) = X.toFun (Y.toFun n) :=
      fun Y n => toFun_eq_of_iso (σ.β Y) n
    have ht : ∀ c : ℤ, X.toFun c = c + X.toFun 0 := fun c => by
      have h := hY (translate c) 0
      simp only [translate_toFun, zero_add] at h
      omega
    have hd := hY double 0
    simp only [double_toFun] at hd
    rw [ht (2 * 0)] at hd
    exact MonotoneMapCat.ext fun n => by
      rw [ht n, tensorUnit_toFun]
      omega
  · rintro rfl
    exact ⟨⟨fun U => isoOfEq fun _ => rfl, fun _ _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩⟩

/-- The unit object of the category of unbounded monotone maps of the integers has no twisted
half-braiding. -/
theorem monotoneMapCat_unit_isEmpty : IsEmpty (TwistedHalfBraiding (𝟙_ MonotoneMapCat)) :=
  ⟨fun γ => by
    have h := congrArg (fun f : MonotoneMapCat => f.toFun 0)
      ((monotoneMapCat_nonempty_iff _).mp ⟨γ⟩)
    simp only [tensorUnit_toFun, translate_toFun] at h
    omega⟩

/-- The category of unbounded monotone maps of the integers has no pivotal structure. -/
theorem monotoneMapCat_isEmpty_pivotalCategory : IsEmpty (PivotalCategoryB MonotoneMapCat) :=
  ⟨fun P => monotoneMapCat_unit_isEmpty.false (unitOfPivotal P)⟩

/-- Every object of the category of objects with a twisted half-braiding of the category of
unbounded monotone maps of the integers lies over the map `n ↦ n + 1`, and there is exactly
one such object. -/
theorem monotoneMapCat_existsUnique_forget_obj_eq :
    (∀ P : DrinfeldCocenter.ofRigid MonotoneMapCat,
        (DrinfeldCocenter.forget MonotoneMapCat).obj P = translate 1) ∧
      ∃! P : DrinfeldCocenter.ofRigid MonotoneMapCat,
        (DrinfeldCocenter.forget MonotoneMapCat).obj P = translate 1 := by
  have key : ∀ P : DrinfeldCocenter.ofRigid MonotoneMapCat,
      (DrinfeldCocenter.forget MonotoneMapCat).obj P = translate 1 := fun P =>
    (monotoneMapCat_nonempty_iff _).mp
      ⟨(show (X : MonotoneMapCat) × TwistedHalfBraiding X from P).2⟩
  refine ⟨key, DrinfeldCocenter.mk (translate 1) translateOneBraiding, rfl, fun Q _ => ?_⟩
  obtain ⟨X, γ⟩ := Q
  have hX : X = translate 1 := key ⟨X, γ⟩
  subst hX
  exact congrArg (Sigma.mk _) (twist_ext fun Y => Subsingleton.elim _ _)

/-- Every object of the Drinfeld centre of the category of unbounded monotone maps of the
integers lies over the unit object, and no object of the category of objects with a twisted
half-braiding does: the two categories have no underlying object in common. -/
theorem monotoneMapCat_forget_obj_ne (Z : DrinfeldCenter MonotoneMapCat)
    (P : DrinfeldCocenter.ofRigid MonotoneMapCat) :
    (DrinfeldCenter.forget MonotoneMapCat).obj Z = 𝟙_ MonotoneMapCat ∧
      (DrinfeldCocenter.forget MonotoneMapCat).obj P ≠ 𝟙_ MonotoneMapCat := by
  refine ⟨(monotoneMapCat_nonempty_halfBraiding_iff _).mp
    ⟨(show (X : MonotoneMapCat) × HalfBraiding X from Z).2⟩, fun h => ?_⟩
  obtain ⟨X, γ⟩ := P
  change X = _ at h
  subst h
  exact monotoneMapCat_unit_isEmpty.false γ

end MonotoneMap

/-! ### Vector spaces graded by a finite group -/

section Graded

variable {k : Type u} [Field k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- In the category of the vector spaces graded by a group `G`, with the associator of a
3-cocycle, every character `χ` of `G` gives the unit object a twisted half-braiding, that of
the pivotal structure twisted by `χ`: at the line of degree `g` it is `χ g` times the canonical
isomorphism from the line to its double dual, between the unitors. -/
theorem vecG_unitOfPivotal_characterPivotal_single (χ : G →* kˣ) (g : G) :
    ((unitOfPivotal (VecG.characterPivotal χ)).1 (VecG.single k ω g)).hom =
      (χ g : k) • ((λ_ (VecG.single k ω g)).hom ≫
        (PivotalCategoryB.pivotalIso (VecG.single k ω g)).hom ≫ (ρ_ _).inv) := by
  have h : (VecG.characterAut χ (VecG.single k ω g)).hom =
      (χ g : k) • 𝟙 (VecG.single k ω g) := by
    rw [VecG.single_hom_eq_smul_id (VecG.characterAut χ (VecG.single k ω g)).hom]
    rfl
  change (λ_ (VecG.single k ω g)).hom ≫
    ((VecG.characterAut χ (VecG.single k ω g)).hom ≫
      (PivotalCategoryB.pivotalIso (VecG.single k ω g)).hom) ≫ (ρ_ _).inv = _
  rw [h, Linear.smul_comp, Category.id_comp, Linear.smul_comp, Linear.comp_smul]

/-- Example. The vector spaces graded by a finite group `G`, with the associator of a
3-cocycle, are a fusion category, and an object of its Drinfeld cocentre over the unit object
that comes from a character of `G` determines the character: different characters give
different objects. -/
theorem vecG_eq_of_mk_unitOfPivotal_characterPivotal_eq [Finite G] (χ χ' : G →* kˣ)
    (P : DrinfeldCocenter k (VecG k ω))
    (hP : P = DrinfeldCocenter.mk (𝟙_ (VecG k ω)) (unitOfPivotal (VecG.characterPivotal χ)))
    (hP' : P = DrinfeldCocenter.mk (𝟙_ (VecG k ω)) (unitOfPivotal (VecG.characterPivotal χ'))) :
    χ = χ' := by
  have hγ : unitOfPivotal (VecG.characterPivotal (ω := ω) χ) =
      unitOfPivotal (VecG.characterPivotal χ') := eq_of_heq (Sigma.mk.inj (hP.symm.trans hP')).2
  refine MonoidHom.ext fun g => Units.ext ?_
  have h1 := vecG_unitOfPivotal_characterPivotal_single ω χ g
  rw [hγ, vecG_unitOfPivotal_characterPivotal_single ω χ' g] at h1
  have h2 := congrArg (fun f => f ≫ inv ((λ_ (VecG.single k ω g)).hom ≫
    (PivotalCategoryB.pivotalIso (VecG.single k ω g)).hom ≫ (ρ_ _).inv)) h1
  simp only [Linear.smul_comp, IsIso.hom_inv_id] at h2
  have h3 := congrArg (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h2
  simp only [VecG.mat_smul_apply, VecG.mat_id_apply_self, mul_one] at h3
  exact h3.symm

end Graded

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (K : Type u) [Field K]

attribute [local instance] fgModuleCat_isFusion

/-- In the category of finite-dimensional vector spaces over a field, which is a fusion
category, the unit object has exactly one twisted half-braiding: the canonical isomorphisms
from the spaces to their double duals, between the unitors. -/
theorem fgModuleCat_unit_unique :
    Nonempty (Unique (TwistedHalfBraiding (𝟙_ (FGModuleCat.{u} K)))) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  refine ⟨⟨⟨unitOfPivotal P⟩, fun γ => ?_⟩⟩
  have key : ∀ γ' : TwistedHalfBraiding (𝟙_ (FGModuleCat.{u} K)), ∀ Y : FGModuleCat.{u} K,
      (γ'.1 Y).hom = (λ_ Y).hom ≫ (fgModuleCatDoubleDualIso K Y).hom ≫ (ρ_ _).inv := by
    intro γ' Y
    have h : (λ_ Y).inv ≫ (γ'.1 Y).hom ≫ (ρ_ _).hom = _ :=
      congrArg Iso.hom (@fgModuleCat_pivotalIso_eq K _ (pivotalOfUnit γ') Y)
    rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  exact twist_ext fun Y => by rw [key, key]

/-- Example. In the Drinfeld cocentre of the fusion category of finite-dimensional vector spaces
over a field, every vector space is the underlying object of an object of the cocentre: it has
the twisted half-braiding made of the exchange of the two factors and the canonical
isomorphisms to the double duals. -/
theorem fgModuleCat_exists_forget_obj_eq (X : FGModuleCat.{u} K) :
    ∃ P : DrinfeldCocenter K (FGModuleCat.{u} K),
      (DrinfeldCocenter.forget (FGModuleCat.{u} K)).obj P = X := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  exact ⟨DrinfeldCocenter.mk X (@ofHalfBraiding _ _ _ _ P X (Center.ofBraidedObj X).2), rfl⟩

/-- Example. The Drinfeld cocentre of the fusion category of finite-dimensional vector spaces
over a field has exactly one object whose underlying object is the unit object. -/
theorem fgModuleCat_existsUnique_forget_obj_eq_unit :
    ∃! P : DrinfeldCocenter K (FGModuleCat.{u} K),
      (DrinfeldCocenter.forget (FGModuleCat.{u} K)).obj P = 𝟙_ (FGModuleCat.{u} K) := by
  obtain ⟨P, hP⟩ := fgModuleCat_exists_forget_obj_eq K (𝟙_ (FGModuleCat.{u} K))
  obtain ⟨hu⟩ := fgModuleCat_unit_unique K
  refine ⟨P, hP, fun Q hQ => ?_⟩
  obtain ⟨X, γ⟩ := Q
  obtain ⟨Y, δ⟩ := P
  change X = _ at hQ
  change Y = _ at hP
  subst hQ
  subst hP
  exact congrArg (Sigma.mk _) ((hu.uniq γ).trans (hu.uniq δ).symm)

/-- Example. The Drinfeld cocentre of the fusion category of finite-dimensional vector spaces
over a field is equivalent to its Drinfeld centre, by a functor that does not change the
underlying vector spaces. -/
theorem fgModuleCat_exists_isEquivalence_drinfeldCenter :
    ∃ F : DrinfeldCenter (FGModuleCat.{u} K) ⥤ DrinfeldCocenter K (FGModuleCat.{u} K),
      F.IsEquivalence ∧ ∀ X : DrinfeldCenter (FGModuleCat.{u} K),
        (DrinfeldCocenter.forget (FGModuleCat.{u} K)).obj (F.obj X) =
          (DrinfeldCenter.forget (FGModuleCat.{u} K)).obj X := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  exact ⟨@ofCenter _ _ _ _ P, @ofCenter_isEquivalence _ _ _ _ P, fun _ => rfl⟩

end Vec

/-! ### Fusion categories -/

section Fusion

universe w

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [RightRigidCategory C]

/-- The objects of the Drinfeld cocentre of a fusion category are the pairs of an object and a
twisted half-braiding on it: every object of the cocentre is made from its underlying object
and its twisted half-braiding, and two objects with the same underlying object and the same
isomorphisms are equal. -/
theorem exists_twistedHalfBraiding_eq_mk (P : DrinfeldCocenter k C) :
    ∃ γ : TwistedHalfBraiding ((DrinfeldCocenter.forget C).obj P),
      P = DrinfeldCocenter.mk ((DrinfeldCocenter.forget C).obj P) γ ∧
        ∀ U : C, γ.1 U = DrinfeldCocenter.halfBraiding P U :=
  ⟨(show (X : C) × TwistedHalfBraiding X from P).2, rfl, fun _ => rfl⟩

/-- The link. The Drinfeld cocentre of a fusion category is the category
`CategoryTheory.DrinfeldCocenter`, the twisted centre of the double dual functor: a functor
between them that does not change the underlying objects is a bijection on objects and on the
morphisms between two objects. -/
theorem exists_bijective_categoryTheory_drinfeldCocenter :
    ∃ F : DrinfeldCocenter k C ⥤ CategoryTheory.DrinfeldCocenter C,
      Function.Bijective F.obj ∧
        (∀ P Q : DrinfeldCocenter k C, Function.Bijective (fun f : P ⟶ Q => F.map f)) ∧
          ∀ P : DrinfeldCocenter k C, (F.obj P).1 = (DrinfeldCocenter.forget C).obj P :=
  ⟨toTwistedCenter C, toTwistedCenter_bijective.1, toTwistedCenter_bijective.2, fun _ => rfl⟩

/-- The Drinfeld cocentre of a pivotal fusion category is equivalent to its Drinfeld centre, by
a functor that does not change the underlying objects and composes the half-braidings with the
pivotal isomorphisms. -/
theorem exists_isEquivalence_drinfeldCenter [PivotalCategoryB C] :
    ∃ F : DrinfeldCenter C ⥤ DrinfeldCocenter k C, F.IsEquivalence ∧
      ∀ X : DrinfeldCenter C,
        (DrinfeldCocenter.forget C).obj (F.obj X) = (DrinfeldCenter.forget C).obj X :=
  ⟨ofCenter C, ofCenter_isEquivalence, fun _ => rfl⟩

end Fusion

end

end DrinfeldCocenterSanity

end TensorCat
