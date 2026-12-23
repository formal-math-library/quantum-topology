import Canon.TensorCat.DeltaCategory
import Canon.TensorCat.GrCategory
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the monoidal category `C_G(A)`

The category `C_G(A)` has one object `δ_g` for each element `g` of the monoid `G`, no morphisms
between distinct objects and `End δ_g = A` with the product of `A` as composition, so that it is
a skeletal groupoid.  Its tensor product is the product of `G` on objects and the product of `A`
on morphisms, and the associativity and unit constraints are identity morphisms.  For the
monoid of natural numbers under multiplication and the group `ℤˣ` of signs, the object `δ_2`
has two endomorphisms, `δ_2 ⊗ δ_3 = δ_6`, the object `δ_0` absorbs every object, and `δ_2` has
no inverse for the tensor product, whereas over a group every object has one.  For the
permutations of three points the tensor product of two objects depends on their order.  For a
group `G` the category is the Gr-category of the trivial action and the trivial 3-cocycle.
-/

namespace TensorCat

namespace DeltaCategorySanity

open CategoryTheory MonoidalCategory DeltaCategory

universe u w

section General

variable {G : Type u} {A : Type w}

/-- There is exactly one object `δ_g` for each element `g` of the monoid. -/
theorem bijective_of : Function.Bijective (of : G → DeltaCategory G A) :=
  Function.bijective_id

/-- The element of the monoid that the object `δ_g` is, is `g`. -/
theorem as_of (g : G) : (of g : DeltaCategory G A).as = g :=
  rfl

variable [CommGroup A]

/-- There is no morphism between distinct objects. -/
theorem isEmpty_hom_of_ne {X Y : DeltaCategory G A} (h : X.as ≠ Y.as) : IsEmpty (X ⟶ Y) :=
  ⟨fun f => h (congrArg DeltaCategory.as f.2)⟩

/-- The endomorphisms of an object are the elements of `A`. -/
theorem bijective_scalar (X : DeltaCategory G A) :
    Function.Bijective fun f : X ⟶ X => scalar f :=
  ⟨fun _ _ h => hom_ext h, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩

/-- Composition is the product of `A`. -/
theorem scalar_comp {X Y Z : DeltaCategory G A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scalar (f ≫ g) = scalar f * scalar g :=
  rfl

/-- The identity of an object is the unit of `A`. -/
theorem scalar_id (X : DeltaCategory G A) : scalar (𝟙 X) = 1 :=
  rfl

/-- The morphism that an equality of objects gives is the unit of `A`. -/
theorem scalar_eqToHom {X Y : DeltaCategory G A} (h : X = Y) : scalar (eqToHom h) = 1 := by
  subst h
  rfl

/-- Every morphism is an isomorphism. -/
theorem isIso_hom {X Y : DeltaCategory G A} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨(scalar f)⁻¹, f.2.symm⟩, hom_ext (mul_inv_cancel _), hom_ext (inv_mul_cancel _)⟩

/-- The objects are pairwise non-isomorphic: isomorphic objects are equal. -/
theorem eq_of_iso {X Y : DeltaCategory G A} (e : X ≅ Y) : X = Y :=
  e.hom.2

variable [Monoid G]

/-- The tensor product of objects is the product of the monoid: `δ_g ⊗ δ_h = δ_{g h}`. -/
theorem tensorObj_as (X Y : DeltaCategory G A) : (X ⊗ Y).as = X.as * Y.as :=
  rfl

/-- The unit object is `δ_1`. -/
theorem tensorUnit_as : (𝟙_ (DeltaCategory G A)).as = 1 :=
  rfl

/-- The tensor product of morphisms is the product of `A`. -/
theorem scalar_tensorHom {X₁ Y₁ X₂ Y₂ : DeltaCategory G A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    scalar (f ⊗ₘ g) = scalar f * scalar g :=
  rfl

/-- Tensoring a morphism with an object on either side does not change it as an element of
`A`. -/
theorem scalar_whisker {X Y : DeltaCategory G A} (f : X ⟶ Y) (Z : DeltaCategory G A) :
    scalar (Z ◁ f) = scalar f ∧ scalar (f ▷ Z) = scalar f :=
  ⟨rfl, rfl⟩

/-- The tensor product is strictly associative and unital on objects. -/
theorem tensorObj_assoc (X Y Z : DeltaCategory G A) :
    (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) ∧ 𝟙_ (DeltaCategory G A) ⊗ X = X ∧
      X ⊗ 𝟙_ (DeltaCategory G A) = X :=
  ⟨congrArg of (mul_assoc X.as Y.as Z.as), congrArg of (one_mul X.as),
    congrArg of (mul_one X.as)⟩

/-- The associativity constraint is the identity. -/
theorem associator_hom (X Y Z : DeltaCategory G A) :
    (α_ X Y Z).hom = eqToHom (tensorObj_assoc X Y Z).1 :=
  hom_ext (scalar_eqToHom _).symm

/-- The left unit constraint is the identity. -/
theorem leftUnitor_hom (X : DeltaCategory G A) :
    (λ_ X).hom = eqToHom (tensorObj_assoc X X X).2.1 :=
  hom_ext (scalar_eqToHom _).symm

/-- The right unit constraint is the identity. -/
theorem rightUnitor_hom (X : DeltaCategory G A) :
    (ρ_ X).hom = eqToHom (tensorObj_assoc X X X).2.2 :=
  hom_ext (scalar_eqToHom _).symm

/-- The endomorphisms of the unit object commute with every morphism under the tensor product:
`a ⊗ f` and `f ⊗ a` are the same element of `A`. -/
theorem scalar_tensorHom_comm {X Y : DeltaCategory G A}
    (a : 𝟙_ (DeltaCategory G A) ⟶ 𝟙_ (DeltaCategory G A)) (f : X ⟶ Y) :
    scalar (a ⊗ₘ f) = scalar (f ⊗ₘ a) :=
  mul_comm _ _

end General

section Group

variable {G : Type u} {A : Type w} [Group G] [CommGroup A]

/-- Over a group every object has an inverse for the tensor product. -/
theorem tensorObj_inv (g : G) :
    (of g ⊗ of g⁻¹ : DeltaCategory G A) = 𝟙_ (DeltaCategory G A) ∧
      (of g⁻¹ ⊗ of g : DeltaCategory G A) = 𝟙_ (DeltaCategory G A) :=
  ⟨congrArg of (mul_inv_cancel g), congrArg of (inv_mul_cancel g)⟩

/-- For a group `G` the category `C_G(A)` is the Gr-category of the trivial action of `G` on `A`
and the trivial 3-cocycle: the functor that is the identity on the elements of `G` and of `A` is
bijective on objects and on morphisms, and it carries the tensor product, the unit object and
the associativity and unit constraints of the one to those of the other. -/
theorem exists_functor_grCategory :
    ∃ F : DeltaCategory G A ⥤ GrCategory (1 : G →* MulAut A) 1,
      Function.Bijective F.obj ∧ (∀ X Y, Function.Bijective (F.map : (X ⟶ Y) → _)) ∧
      (∀ X Y, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y) ∧ F.obj (𝟙_ _) = 𝟙_ _ ∧
      (∀ {X₁ Y₁ X₂ Y₂} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        GrCategory.scalar (F.map (f ⊗ₘ g)) = GrCategory.scalar (F.map f ⊗ₘ F.map g)) ∧
      (∀ X Y Z, GrCategory.scalar (F.map (α_ X Y Z).hom) =
        GrCategory.scalar (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) ∧
      (∀ X, GrCategory.scalar (F.map (λ_ X).hom) = GrCategory.scalar (λ_ (F.obj X)).hom) ∧
      ∀ X, GrCategory.scalar (F.map (ρ_ X).hom) = GrCategory.scalar (ρ_ (F.obj X)).hom := by
  refine ⟨{ obj := fun X => GrCategory.of X.as
            map := fun f => ⟨scalar f, congrArg (fun X => GrCategory.of X.as) f.2⟩
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }, Function.bijective_id, fun X Y => ⟨?_, ?_⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => inv_one.symm, fun _ => rfl⟩
  · intro f g h
    exact hom_ext (congrArg GrCategory.scalar h)
  · intro f
    exact ⟨⟨GrCategory.scalar f, f.2⟩, rfl⟩

end Group

section Examples

/-- The category `C_G(A)` of the natural numbers under multiplication, with the two signs as
endomorphisms of every object. -/
abbrev SignedNat : Type :=
  DeltaCategory ℕ ℤˣ

/-- The endomorphism of the object `δ_n` that a sign is. -/
def sign (n : ℕ) (a : ℤˣ) : (of n : SignedNat) ⟶ of n :=
  ⟨a, rfl⟩

/-- In the category of the natural numbers under multiplication, `δ_2 ⊗ δ_3 = δ_6`. -/
theorem signedNat_two_tensor_three : (of 2 ⊗ of 3 : SignedNat) = of 6 :=
  rfl

/-- The object `δ_2` has exactly two endomorphisms. -/
theorem card_end_signedNat_two : Nat.card ((of 2 : SignedNat) ⟶ of 2) = 2 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective_scalar (of 2 : SignedNat))),
    Nat.card_eq_fintype_card]
  rfl

/-- There is no morphism from `δ_2` to `δ_3`. -/
theorem isEmpty_hom_signedNat_two_three : IsEmpty ((of 2 : DeltaCategory ℕ ℤˣ) ⟶ of 3) :=
  isEmpty_hom_of_ne (by decide)

/-- The tensor product of the endomorphism `-1` of `δ_2` and the endomorphism `-1` of `δ_3` is
the identity of `δ_6`, and the composite of `-1` with itself is the identity of `δ_2`. -/
theorem sign_tensor_sign :
    sign 2 (-1) ⊗ₘ sign 3 (-1) = 𝟙 (of 6 : SignedNat) ∧ sign 2 (-1) ≫ sign 2 (-1) = 𝟙 _ :=
  ⟨hom_ext (by decide), hom_ext (by decide)⟩

/-- The endomorphism `-1` of `δ_2` is not the identity. -/
theorem sign_neg_one_ne_id : sign 2 (-1) ≠ 𝟙 (of 2 : SignedNat) :=
  fun h => absurd (congrArg scalar h) (by decide)

/-- The object `δ_0` absorbs every object under the tensor product. -/
theorem signedNat_zero_tensor (X : SignedNat) : of 0 ⊗ X = of 0 ∧ X ⊗ of 0 = of 0 :=
  ⟨congrArg of (zero_mul X.as), congrArg of (mul_zero X.as)⟩

/-- A monoid that is not a group gives objects with no inverse: no object `Y` has `δ_2 ⊗ Y`
isomorphic to the unit object. -/
theorem not_exists_signedNat_two_tensor_iso :
    ¬ ∃ Y : SignedNat, Nonempty (of 2 ⊗ Y ≅ 𝟙_ SignedNat) := by
  rintro ⟨Y, ⟨e⟩⟩
  have h : 2 * Y.as = 1 := congrArg DeltaCategory.as (eq_of_iso e)
  omega

/-- For the monoid of the permutations of three points, the tensor product of the objects of
the transpositions `(0 1)` and `(1 2)` is the object of the rotation `i ↦ i + 1`, which is their
product in this order. -/
theorem perm_swap_tensor_swap :
    (of (Equiv.swap (0 : Fin 3) 1) ⊗ of (Equiv.swap (1 : Fin 3) 2) :
      DeltaCategory (Equiv.Perm (Fin 3)) ℤˣ) = of (finRotate 3) :=
  congrArg of (by decide)

/-- The tensor product of two objects depends on their order: for the permutations of three
points, `δ_{(0 1)} ⊗ δ_{(1 2)}` and `δ_{(1 2)} ⊗ δ_{(0 1)}` are not isomorphic. -/
theorem perm_swap_tensor_swap_not_iso :
    IsEmpty ((of (Equiv.swap (0 : Fin 3) 1) ⊗ of (Equiv.swap (1 : Fin 3) 2) :
      DeltaCategory (Equiv.Perm (Fin 3)) ℤˣ) ≅ of (Equiv.swap 1 2) ⊗ of (Equiv.swap 0 1)) :=
  ⟨fun e => absurd (congrArg DeltaCategory.as (eq_of_iso e)) (by decide)⟩

/-- For a monoid that is not commutative the endomorphisms still multiply in the commutative
group: over the permutations of three points, the tensor product of the endomorphism `-1` of
`δ_{(0 1)}` and the endomorphism `-1` of `δ_{(1 2)}` is the identity of the tensor product. -/
theorem perm_neg_one_tensor_neg_one
    (f : (of (Equiv.swap (0 : Fin 3) 1) : DeltaCategory (Equiv.Perm (Fin 3)) ℤˣ) ⟶
      of (Equiv.swap 0 1))
    (g : (of (Equiv.swap (1 : Fin 3) 2) : DeltaCategory (Equiv.Perm (Fin 3)) ℤˣ) ⟶
      of (Equiv.swap 1 2))
    (hf : scalar f = -1) (hg : scalar g = -1) : f ⊗ₘ g = 𝟙 _ :=
  hom_ext (by rw [scalar_tensorHom, hf, hg]; rfl)

end Examples

end DeltaCategorySanity

end TensorCat
