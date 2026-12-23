/-
The monoidal category of a monoid with the elements of a commutative group as endomorphisms.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal category `C_G(A)`

Let `G` be a monoid and let `A` be a commutative group, written multiplicatively.  The category
`C_G(A)` has one object `δ_g` for each element `g` of `G`, no morphisms between distinct
objects, and the elements of `A` as the endomorphisms of each object, composed by the product of
`A`.  Its tensor product is the product of `G` on objects and the product of `A` on morphisms;
the unit object is `δ_1` and the associativity and unit constraints are identities.

## Main definitions

* `TensorCat.DeltaCategory G A`: the type of objects, a copy of `G`, with its category structure.
* `TensorCat.DeltaCategory.monoidalCategory`: the monoidal structure.

The objects `δ_{(g h) k}` and `δ_{g (h k)}` are equal, but not by definition, so the constraints
are given as the unit of `A`; that they are the identity morphisms is proved with the tests.
-/

universe u w

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {G : Type u} {A : Type w}

/-- The type of objects of the category `C_G(A)` of a monoid `G` and a commutative group `A`:
a copy of `G`. -/
def DeltaCategory (G : Type u) (_A : Type w) : Type u :=
  G

namespace DeltaCategory

/-- The object `δ_g` of `C_G(A)` that an element `g` of the monoid gives. -/
def of (g : G) : DeltaCategory G A :=
  g

/-- The element of the monoid that an object of `C_G(A)` is. -/
def as (X : DeltaCategory G A) : G :=
  X

/-- The morphisms of `C_G(A)` from `X` to `Y`: the elements of `A`, and only when `X` and `Y`
are the same object. -/
def Hom (X Y : DeltaCategory G A) : Type w :=
  { _a : A // X = Y }

variable [CommGroup A]

/-- The category structure of `C_G(A)`: composition is the product of `A` and the identities
are the unit of `A`. -/
instance category : Category.{w} (DeltaCategory G A) where
  Hom := Hom
  id _ := ⟨1, rfl⟩
  comp a b := ⟨a.1 * b.1, a.2.trans b.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The element of `A` that a morphism of `C_G(A)` is. -/
def scalar {X Y : DeltaCategory G A} (a : X ⟶ Y) : A :=
  a.1

/-- The morphism `δ_g ⟶ δ_h` given by an element of `A`, for `g = h`. -/
def homMk {X Y : DeltaCategory G A} (h : X.as = Y.as) (a : A) : X ⟶ Y :=
  ⟨a, by obtain rfl : X = Y := h; trivial⟩

/-- A morphism of `C_G(A)` joins objects of the same element of the monoid. -/
theorem as_eq_of_hom {X Y : DeltaCategory G A} (f : X ⟶ Y) : X.as = Y.as :=
  congrArg as f.2

/-- The element of `A` of `homMk h a` is `a`. -/
@[simp] theorem scalar_homMk {X Y : DeltaCategory G A} (h : X.as = Y.as) (a : A) :
    scalar (homMk h a) = a :=
  rfl

/-- Two morphisms of `C_G(A)` that are the same element of `A` are equal. -/
theorem hom_ext {X Y : DeltaCategory G A} {a b : X ⟶ Y} (h : scalar a = scalar b) : a = b :=
  Subtype.ext h

variable [Monoid G]

/-- The monoidal category `C_G(A)` of a monoid `G` and a commutative group `A`: the monoidal
structure on the category with one object `δ_g` for each element `g` of `G`, with no morphisms
between distinct objects and with `End δ_g = A` for every `g`, composition being the product of
`A`.  The tensor product of objects is `δ_g ⊗ δ_h = δ_{g h}` and the unit object is `δ_1`; the
tensor product of an endomorphism `a` of `δ_g` and an endomorphism `b` of `δ_h` is the
endomorphism `a * b` of `δ_{g h}`.  The associativity constraint
`(δ_g ⊗ δ_h) ⊗ δ_k ⟶ δ_g ⊗ (δ_h ⊗ δ_k)` and the two unit constraints are the unit of `A`, that
is, the identity morphisms.

See more: standard textbooks -/
instance monoidalCategory : MonoidalCategory (DeltaCategory G A) where
  tensorObj X Y := of (X.as * Y.as)
  tensorUnit := of 1
  tensorHom a b :=
    ⟨scalar a * scalar b, congrArg₂ (fun X Y : DeltaCategory G A => of (X.as * Y.as)) a.2 b.2⟩
  whiskerLeft X _ _ b :=
    ⟨scalar b, congrArg (fun Y : DeltaCategory G A => of (X.as * Y.as)) b.2⟩
  whiskerRight a Y := ⟨scalar a, congrArg (fun X : DeltaCategory G A => of (X.as * Y.as)) a.2⟩
  associator X Y Z :=
    { hom := ⟨1, congrArg of (mul_assoc X.as Y.as Z.as)⟩
      inv := ⟨1, (congrArg of (mul_assoc X.as Y.as Z.as)).symm⟩
      hom_inv_id := hom_ext (mul_one _)
      inv_hom_id := hom_ext (mul_one _) }
  leftUnitor X :=
    { hom := ⟨1, congrArg of (one_mul X.as)⟩
      inv := ⟨1, (congrArg of (one_mul X.as)).symm⟩
      hom_inv_id := hom_ext (mul_one _)
      inv_hom_id := hom_ext (mul_one _) }
  rightUnitor X :=
    { hom := ⟨1, congrArg of (mul_one X.as)⟩
      inv := ⟨1, (congrArg of (mul_one X.as)).symm⟩
      hom_inv_id := hom_ext (mul_one _)
      inv_hom_id := hom_ext (mul_one _) }
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := hom_ext (one_mul _)
  tensorHom_comp_tensorHom a₁ a₂ b₁ b₂ :=
    hom_ext (mul_mul_mul_comm (scalar a₁) (scalar a₂) (scalar b₁) (scalar b₂))
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality a₁ a₂ a₃ :=
    hom_ext ((mul_one _).trans ((mul_assoc (scalar a₁) (scalar a₂) (scalar a₃)).trans
      (one_mul _).symm))
  leftUnitor_naturality a := hom_ext (mul_comm (scalar a) 1)
  rightUnitor_naturality a := hom_ext (mul_comm (scalar a) 1)
  pentagon _ _ _ _ := hom_ext (congrArg ((1 : A) * ·) (mul_one 1))
  triangle _ _ := hom_ext (mul_one 1)

end DeltaCategory

end TensorCat
