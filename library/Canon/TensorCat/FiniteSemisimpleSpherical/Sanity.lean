/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.FiniteSemisimpleSpherical
import Canon.TensorCat.SemisimpleSpherical.Sanity

/-!
# Tests for finite semisimple spherical categories given by a finite list of simple objects

The property `CategoryTheory.IsFiniteSemisimpleSphericalCategory k C` is tested as follows.

* The link: it holds exactly when `C` is a semisimple spherical category whose simple objects
  fall into finitely many isomorphism classes (`CategoryTheory.IsFiniteSemisimpleSpherical`);
  for a system of representatives of the simple objects, exactly when the system is finite; and
  exactly when there are finitely many isomorphism classes of simple objects in the sense of
  Mathlib.
* Examples: finite-dimensional vector spaces, where the ground field alone is the list; the
  pointed category of a finite abelian group with the pivotal structure of a character with
  values `±1`, in particular that of `ℤ/2` with the sign character, whose two simple objects
  have the dimensions `1` and `-1`; the finite-dimensional representations of a finite group.
* Something that fails: the pointed category of `ℤ` is a semisimple spherical category with
  infinitely many simple objects up to isomorphism; and the pointed category of `ℤ` with the
  pivotal structure of the character `n ↦ 2 ^ n` is not spherical at all.
* Properties: the unit object is simple, so the list is never empty; a finite semisimple
  spherical category is non-degenerate.
-/

namespace CategoryTheory

namespace FiniteSemisimpleSphericalSanity

open MonoidalCategory TensorCat

universe w v u

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

open Classical in
/-- **The link with isomorphism classes.**  A finite list of objects contains an isomorphic copy
of every simple object exactly when the isomorphism classes of simple objects form a finite
set: the property is that of being a finite semisimple spherical category in the sense of
`CategoryTheory.IsFiniteSemisimpleSpherical`. -/
theorem isFiniteSemisimpleSphericalCategory_iff :
    IsFiniteSemisimpleSphericalCategory k C ↔ IsFiniteSemisimpleSpherical k C := by
  constructor
  · rintro ⟨hC, s, hs⟩
    refine ⟨hC, (s.finite_toSet.image (_root_.Quotient.mk (isIsomorphicSetoid C))).subset ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨Y, hY, ⟨e⟩⟩ := hs X hX
    exact ⟨Y, hY, _root_.Quotient.sound ⟨e.symm⟩⟩
  · rintro ⟨hC, hfin⟩
    refine ⟨hC, hfin.toFinset.image _root_.Quotient.out, fun X hX => ?_⟩
    refine ⟨_root_.Quotient.out (_root_.Quotient.mk (isIsomorphicSetoid C) X), ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨X, hX, rfl⟩)
    · obtain ⟨e⟩ := _root_.Quotient.exact (_root_.Quotient.out_eq (_root_.Quotient.mk (isIsomorphicSetoid C) X))
      exact ⟨e.symm⟩

variable {C}

/-- A semisimple spherical category has a finite list of simple objects up to isomorphism
exactly when a system of representatives of the isomorphism classes of its simple objects is
finite. -/
theorem isFiniteSemisimpleSphericalCategory_iff_finite (hC : IsSemisimpleSpherical k C)
    {J : Type*} {S : J → C} (hS : ∀ j, IsSimpleObject k (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsFiniteSemisimpleSphericalCategory k C ↔ Finite J :=
  (isFiniteSemisimpleSphericalCategory_iff k C).trans
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_iff_finite k hC hS hSinj hSall)

/-- A semisimple spherical category has a finite list of simple objects up to isomorphism
exactly when it has finitely many isomorphism classes of simple objects in the sense of
Mathlib, the objects without proper subobjects. -/
theorem isFiniteSemisimpleSphericalCategory_iff_finite_simpleClass
    (hC : IsSemisimpleSpherical k C) :
    IsFiniteSemisimpleSphericalCategory k C ↔ Finite (TensorCat.SimpleClass C) :=
  (isFiniteSemisimpleSphericalCategory_iff k C).trans
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_iff_finite_simpleClass k hC)

/-- In a finite semisimple spherical category the unit object is simple, so that a finite list
of objects that contains a copy of every simple object is not empty. -/
theorem finset_nonempty (h : IsFiniteSemisimpleSphericalCategory k C) (s : Finset C)
    (hs : ∀ X : C, IsSimpleObject k X → ∃ Y ∈ s, Nonempty (X ≅ Y)) : s.Nonempty := by
  obtain ⟨Y, hY, -⟩ := hs (𝟙_ C) (SemisimpleSphericalSanity.isSimpleObject_unit k h.1)
  exact ⟨Y, hY⟩

/-- A finite semisimple spherical category is non-degenerate. -/
theorem isNonDegenerate (h : IsFiniteSemisimpleSphericalCategory k C) : IsNonDegenerate C :=
  h.1.2.1

end General

/-! ### Examples -/

section Vec

variable (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Finite-dimensional vector spaces over a field, with their pivotal structure, form a finite
semisimple spherical category: every simple object is isomorphic to the ground field. -/
theorem isFiniteSemisimpleSphericalCategory_fgModuleCat :
    IsFiniteSemisimpleSphericalCategory K (FGModuleCat.{u} K) :=
  (isFiniteSemisimpleSphericalCategory_iff K _).2
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_fgModuleCat K)

end Vec

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The pointed category of a finite abelian group over a field, with the pivotal structure of
a character with values `±1`, is a finite semisimple spherical category: its simple objects are
the objects of the finitely many degrees. -/
theorem isFiniteSemisimpleSphericalCategory_pointed [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsFiniteSemisimpleSphericalCategory k (Pointed c) := by
  intro _
  exact (isFiniteSemisimpleSphericalCategory_iff k _).2
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_pointed c κ hκ h2)

/-- The pointed category of an infinite abelian group is not a finite semisimple spherical
category, whatever the character: it has infinitely many simple objects up to isomorphism. -/
theorem not_isFiniteSemisimpleSphericalCategory_pointed [Infinite G] :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    ¬ IsFiniteSemisimpleSphericalCategory k (Pointed c) := by
  intro _ h
  exact SemisimpleSphericalSanity.not_isFiniteSemisimpleSpherical_pointed c κ hκ
    ((isFiniteSemisimpleSphericalCategory_iff k _).1 h)

end Pointed

section Examples

/-- The pointed category of `ℤ/2` over `ℚ` with the pivotal structure of the sign character,
the category of `ℤ/2`-graded vector spaces, is a finite semisimple spherical category; it has
two simple objects up to isomorphism, of dimensions `1` and `-1`. -/
theorem isFiniteSemisimpleSphericalCategory_sign :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsFiniteSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
  isFiniteSemisimpleSphericalCategory_pointed _ _ _ Pointed.signCharacter_mul_self

/-- Something that fails: the pointed category of `ℤ` over `ℚ` with the trivial pivotal
structure is a semisimple spherical category, and it is not finite. -/
theorem not_isFiniteSemisimpleSphericalCategory_int :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    IsSemisimpleSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) ∧
      ¬ IsFiniteSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) :=
  ⟨SemisimpleSphericalSanity.not_isFiniteSemisimpleSpherical_int.1,
    not_isFiniteSemisimpleSphericalCategory_pointed _ _ _⟩

/-- Something that fails: the pointed category of `ℤ` over `ℚ` with the pivotal structure of the
character `n ↦ 2 ^ n` is not a finite semisimple spherical category: its left and right traces
differ, so that it is not spherical. -/
theorem not_isFiniteSemisimpleSphericalCategory_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ¬ IsFiniteSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) :=
  fun h => SemisimpleSphericalSanity.not_isSemisimpleSpherical_twoPowB h.1

end Examples

section GroupAlgebra

/-- The finite-dimensional representations of a finite group `G` over an algebraically closed
field in which the order of `G` is not zero, with the pivotal structure of the unit element of
the group algebra, form a finite semisimple spherical category. -/
theorem isFiniteSemisimpleSphericalCategory_fdRep_monoidAlgebra (k : Type u) [Field k]
    [IsAlgClosed k] (G : Type v) [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    let _ := Hopf.FDRep.pivotalCategory
      (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra k G))
    IsFiniteSemisimpleSphericalCategory k (Hopf.FDRep k (MonoidAlgebra k G)) := by
  intro _
  exact (isFiniteSemisimpleSphericalCategory_iff k _).2
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_fdRep_monoidAlgebra k G hG)

end GroupAlgebra

end FiniteSemisimpleSphericalSanity

end CategoryTheory
