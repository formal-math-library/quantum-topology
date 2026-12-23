/-
The Gr-category of a 3-cocycle of a group with coefficients in a module.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The Gr-category of a 3-cocycle

Let `G` be a group acting by automorphisms, through `ρ : G →* MulAut A`, on a commutative group
`A` written multiplicatively, and let `ω` be a 3-cocycle of `G` with coefficients in `A`.  The
Gr-category `C_G^ω(A)` is the skeletal monoidal category whose objects are the elements of `G`,
whose only morphisms are the endomorphisms, `End g = A`, whose tensor product is the product of
`G` on objects and `a ⊗ b = a * ρ g b` on endomorphisms `a` of `g` and `b` of `h`, and whose
associativity constraint is `ω`.

## Main definitions

* `TensorCat.GrCategory ρ ω`: the type of objects, a copy of `G`, with its category structure.
* `TensorCat.GrCategory.monoidalCategory`: the monoidal structure.

The cocycle is not assumed to be normalized, so the unit constraints are not identities: they are
`(ω 1 1 g)⁻¹` on the left and `ω g 1 1` on the right.
-/

universe u w

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

variable {G : Type u} {A : Type w} [Group G] [CommGroup A]

/-- The type of objects of the Gr-category `C_G^ω(A)` of a 3-cocycle `ω` of the group `G` with
coefficients in `A`, on which `G` acts through `ρ`: a copy of `G`. -/
def GrCategory (ρ : G →* MulAut A) (_ω : mulCocyclesOf₃ ρ) : Type u :=
  G

namespace GrCategory

variable {ρ : G →* MulAut A} {ω : mulCocyclesOf₃ ρ}

/-- The object of the Gr-category that an element of the group is. -/
def of (g : G) : GrCategory ρ ω :=
  g

/-- The element of the group that an object of the Gr-category is. -/
def as (X : GrCategory ρ ω) : G :=
  X

/-- The morphisms of the Gr-category from `X` to `Y`: the elements of `A`, and only when `X` and
`Y` are the same object. -/
def Hom (X Y : GrCategory ρ ω) : Type w :=
  { _a : A // X = Y }

/-- The category structure of the Gr-category: composition is the product of `A` and the
identities are the unit of `A`. -/
instance category : Category.{w} (GrCategory ρ ω) where
  Hom := Hom
  id _ := ⟨1, rfl⟩
  comp a b := ⟨a.1 * b.1, a.2.trans b.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The element of `A` that a morphism of the Gr-category is. -/
def scalar {X Y : GrCategory ρ ω} (a : X ⟶ Y) : A :=
  a.1

/-- Two morphisms of the Gr-category that are the same element of `A` are equal. -/
theorem hom_ext {X Y : GrCategory ρ ω} {a b : X ⟶ Y} (h : scalar a = scalar b) : a = b :=
  Subtype.ext h

/-- The Gr-category `C_G^ω(A)` of a group `G`, a commutative group `A` on which `G` acts by
automorphisms through `ρ`, and a 3-cocycle `ω` of `G` with coefficients in `A`: the monoidal
structure on the category whose objects are the elements of `G`, with no morphisms between
distinct elements and with `End g = A` for every `g`, composition being the product of `A`.
The tensor product of objects is the product of `G` and the unit object is `1`; the tensor
product of an endomorphism `a` of `g` and an endomorphism `b` of `h` is the endomorphism
`a * ρ g b` of `g * h`.  The associativity constraint `(g₁ ⊗ g₂) ⊗ g₃ ⟶ g₁ ⊗ (g₂ ⊗ g₃)` is the
element `ω g₁ g₂ g₃`, the left unit constraint `1 ⊗ g ⟶ g` is `(ω 1 1 g)⁻¹` and the right unit
constraint `g ⊗ 1 ⟶ g` is `ω g 1 1`.  The pentagon axiom is the cocycle equation of `ω`, and the
triangle axiom is this equation at `(g, 1, 1, h)`.

See more: egno-tensor-categories p.61 -/
instance monoidalCategory : MonoidalCategory (GrCategory ρ ω) where
  tensorObj X Y := of (X.as * Y.as)
  tensorUnit := of 1
  tensorHom {X _ _ _} a b :=
    ⟨scalar a * ρ X.as (scalar b),
      congrArg₂ (fun X Y : GrCategory ρ ω => of (X.as * Y.as)) a.2 b.2⟩
  whiskerLeft X _ _ b :=
    ⟨ρ X.as (scalar b), congrArg (fun Y : GrCategory ρ ω => of (X.as * Y.as)) b.2⟩
  whiskerRight a Y := ⟨scalar a, congrArg (fun X : GrCategory ρ ω => of (X.as * Y.as)) a.2⟩
  associator X Y Z :=
    { hom := ⟨ω.1 X.as Y.as Z.as, congrArg of (mul_assoc X.as Y.as Z.as)⟩
      inv := ⟨(ω.1 X.as Y.as Z.as)⁻¹, (congrArg of (mul_assoc X.as Y.as Z.as)).symm⟩
      hom_inv_id := hom_ext (mul_inv_cancel _)
      inv_hom_id := hom_ext (inv_mul_cancel _) }
  leftUnitor X :=
    { hom := ⟨(ω.1 1 1 X.as)⁻¹, congrArg of (one_mul X.as)⟩
      inv := ⟨ω.1 1 1 X.as, (congrArg of (one_mul X.as)).symm⟩
      hom_inv_id := hom_ext (inv_mul_cancel _)
      inv_hom_id := hom_ext (mul_inv_cancel _) }
  rightUnitor X :=
    { hom := ⟨ω.1 X.as 1 1, congrArg of (mul_one X.as)⟩
      inv := ⟨(ω.1 X.as 1 1)⁻¹, (congrArg of (mul_one X.as)).symm⟩
      hom_inv_id := hom_ext (mul_inv_cancel _)
      inv_hom_id := hom_ext (inv_mul_cancel _) }
  tensorHom_def := by
    rintro X _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rfl
  id_tensorHom_id _ _ := hom_ext ((one_mul _).trans (map_one _))
  tensorHom_comp_tensorHom := by
    rintro X _ _ _ _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
    exact hom_ext ((congrArg (a₁ * b₁ * ·) (map_mul (ρ X.as) a₂ b₂)).trans
      (mul_mul_mul_comm a₁ b₁ (ρ X.as a₂) (ρ X.as b₂))).symm
  whiskerLeft_id _ _ := hom_ext (map_one _)
  id_whiskerRight _ _ := hom_ext rfl
  associator_naturality := by
    rintro X Y Z _ _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩ ⟨a₃, rfl⟩
    refine hom_ext ?_
    change a₁ * ρ X.as a₂ * ρ (X.as * Y.as) a₃ * ω.1 X.as Y.as Z.as =
      ω.1 X.as Y.as Z.as * (a₁ * ρ X.as (a₂ * ρ Y.as a₃))
    rw [map_mul, map_mul, MulAut.mul_apply]
    exact (mul_comm _ _).trans (congrArg _ (mul_assoc _ _ _))
  leftUnitor_naturality := by
    rintro X _ ⟨a, rfl⟩
    refine hom_ext ?_
    change ρ 1 a * (ω.1 1 1 X.as)⁻¹ = (ω.1 1 1 X.as)⁻¹ * a
    rw [map_one, MulAut.one_apply, mul_comm]
  rightUnitor_naturality := by
    rintro X _ ⟨a, rfl⟩
    exact hom_ext (mul_comm a (ω.1 X.as 1 1))
  pentagon W X Y Z := hom_ext <| by
    change ω.1 W.as X.as Y.as * (ω.1 W.as (X.as * Y.as) Z.as * ρ W.as (ω.1 X.as Y.as Z.as)) =
      ω.1 (W.as * X.as) Y.as Z.as * ω.1 W.as X.as (Y.as * Z.as)
    rw [← mul_assoc]
    exact (ω.2 W.as X.as Y.as Z.as).symm
  triangle X Y := hom_ext <| by
    change ω.1 X.as 1 Y.as * ρ X.as (ω.1 1 1 Y.as)⁻¹ = ω.1 X.as 1 1
    have e := ω.2 X.as 1 1 Y.as
    simp only [mul_one, one_mul] at e
    rw [map_inv, mul_inv_eq_iff_eq_mul]
    exact mul_right_cancel (e.trans (mul_right_comm _ _ _))

end GrCategory

end TensorCat
