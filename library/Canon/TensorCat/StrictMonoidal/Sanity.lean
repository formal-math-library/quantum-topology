/-
Tests for strict monoidal categories.
-/
import Canon.TensorCat.StrictMonoidal
import Canon.Lemmas.TensorCat.SemionSkel
import Canon.Lemmas.TensorCat.CodiscreteMonoidal
import Canon.Lemmas.TensorCat.CodiscreteProjMonoidal
import Canon.Lemmas.TensorCat.SignUnitor
import Canon.Lemmas.TensorCat.PointedSkel
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Tests for strict monoidal categories

* Real examples: the discrete monoidal category of a monoid; the endofunctors of a category,
  with composition as tensor product; the skeletal pointed category of a monoid.
* Failures: the free monoidal category, in which `1 ⊗ 1` and `1` are different objects; the
  skeletal semion category, whose tensor product of objects is associative and unital on the
  nose while the associator of the object of degree `1` with itself three times is `-1`; a
  monoidal category with a constant tensor product, whose associativity isomorphisms are
  identities while its unit object is not a unit on the nose.
* One side at a time: on the natural numbers with exactly one morphism between any two of
  them, the first projection is a tensor product that is associative and has `0` as a right
  unit on the nose, while `0 ⊗ 1` is `0`; the second projection has `0` as a left unit on
  the nose, while `1 ⊗ 0` is `0`.  Neither monoidal category is strict.
* Unit isomorphisms alone: a monoidal category with one object, identity associator and unit
  isomorphisms `-1` is not strict, although its objects satisfy the three equalities.
* Link with Mathlib: the category is strict exactly when the bicategory with one object that
  it defines is a strict bicategory (`isStrictMonoidal_iff_strict_monoidalSingleObj`).
* The form of the source: the category is strict exactly when the objects satisfy the three
  equalities and each of the isomorphisms is, as a morphism, the identity
  (`isStrictMonoidal_iff_heq_id`).
* Properties: the inverses of the three families, among them the unit isomorphisms
  `A → A ⊗ 1` and `A → 1 ⊗ A`, are identities as well; the tensor product of morphisms is
  associative on the nose, and tensoring a morphism with the unit object does not change it.
-/

namespace TensorCat

namespace StrictMonoidalSanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### Examples -/

/-- The discrete monoidal category of a monoid is strict. -/
theorem isStrictMonoidal_discrete (M : Type u) [Monoid M] : IsStrictMonoidal (Discrete M) where
  tensor_assoc A B D := congrArg Discrete.mk (mul_assoc A.as B.as D.as)
  tensor_unit A := congrArg Discrete.mk (mul_one A.as)
  unit_tensor A := congrArg Discrete.mk (one_mul A.as)
  associator_eq _ _ _ := Subsingleton.elim _ _
  unitor_tensor_unit_eq _ := Subsingleton.elim _ _
  unitor_unit_tensor_eq _ := Subsingleton.elim _ _

section Endofunctors

attribute [local instance] endofunctorMonoidalCategory

/-- The endofunctors of a category, with composition as tensor product and the identity
functor as unit object, form a strict monoidal category. -/
theorem isStrictMonoidal_endofunctor (C : Type u) [Category.{v} C] :
    IsStrictMonoidal (C ⥤ C) where
  tensor_assoc _ _ _ := rfl
  tensor_unit _ := rfl
  unit_tensor _ := rfl
  associator_eq _ _ _ := rfl
  unitor_tensor_unit_eq _ := rfl
  unitor_unit_tensor_eq _ := rfl

end Endofunctors

/-- The skeletal pointed category of a monoid, whose associativity and unit isomorphisms
have scalar `1`, is strict. -/
theorem isStrictMonoidal_pointedSkel (k : Type w) [CommRing k] (A : Type u) [Monoid A] :
    IsStrictMonoidal (PointedSkel k A) where
  tensor_assoc X Y Z := congrArg PointedSkel.mk (mul_assoc X.as Y.as Z.as)
  tensor_unit X := congrArg PointedSkel.mk (mul_one X.as)
  unit_tensor X := congrArg PointedSkel.mk (one_mul X.as)
  associator_eq _ _ _ := PointedSkel.hom_ext (by simp)
  unitor_tensor_unit_eq _ := PointedSkel.hom_ext (by simp)
  unitor_unit_tensor_eq _ := PointedSkel.hom_ext (by simp)

/-! ### Failures -/

/-- The free monoidal category on any type is not strict: `1 ⊗ 1` and `1` are different
objects. -/
theorem not_isStrictMonoidal_freeMonoidalCategory (C : Type u) :
    ¬ IsStrictMonoidal (FreeMonoidalCategory C) := fun h => by
  have h1 : FreeMonoidalCategory.tensor FreeMonoidalCategory.unit FreeMonoidalCategory.unit =
      (FreeMonoidalCategory.unit : FreeMonoidalCategory C) :=
    h.tensor_unit (𝟙_ (FreeMonoidalCategory C))
  cases h1

/-- In the skeletal semion category the tensor product of objects is associative and unital
on the nose. -/
theorem semionSkel_tensorObj_eq (x y z : SemionSkel) :
    (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z) ∧ x ⊗ 𝟙_ SemionSkel = x ∧ 𝟙_ SemionSkel ⊗ x = x :=
  ⟨SemionSkel.tensorObj_assoc x y z, SemionSkel.tensorObj_unit x, SemionSkel.unit_tensorObj x⟩

/-- The skeletal semion category is not strict: the associator of the object of degree `1`
with itself three times is `-1` times the identity. -/
theorem not_isStrictMonoidal_semionSkel : ¬ IsStrictMonoidal SemionSkel := fun h => by
  have h1 := congrArg SemionSkel.scalar (h.associator_eq ⟨1⟩ ⟨1⟩ ⟨1⟩)
  rw [SemionSkel.scalar_associator_one, SemionSkel.scalar_eqToHom] at h1
  exact absurd h1 (by decide)

/-- The monoidal structure with constant tensor product `0` on the codiscrete category on the
natural numbers is not strict: `1 ⊗ 0` is `0`, and not `1`. -/
theorem not_isStrictMonoidal_codiscrete :
    ¬ @IsStrictMonoidal (Codiscrete ℕ) _ codiscreteZeroMonoidal := fun h => by
  have h1 := @IsStrictMonoidal.tensor_unit (Codiscrete ℕ) _ codiscreteZeroMonoidal h ⟨1⟩
  have h2 : (0 : ℕ) = 1 := congrArg Codiscrete.as h1
  exact absurd h2 (by decide)

/-! ### Failures on one side only -/

/-- `CodiscreteFst`, the natural numbers with exactly one morphism between any two of them and
the first projection as tensor product, is strict on the right only: its tensor product of
objects is associative and has the unit object `0` as a right unit on the nose, with
identities as associativity and right unit isomorphisms, while `0 ⊗ 1` is not `1`; so it is
not strict. -/
theorem not_isStrictMonoidal_codiscreteFst :
    (∀ x y z : CodiscreteFst,
        ∃ (h₁ : (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)) (h₂ : x ⊗ 𝟙_ CodiscreteFst = x),
          (α_ x y z).hom = eqToHom h₁ ∧ (ρ_ x).hom = eqToHom h₂) ∧
      𝟙_ CodiscreteFst ⊗ (⟨1⟩ : CodiscreteFst) ≠ ⟨1⟩ ∧ ¬ IsStrictMonoidal CodiscreteFst := by
  have h0 : 𝟙_ CodiscreteFst ⊗ (⟨1⟩ : CodiscreteFst) ≠ ⟨1⟩ := fun h =>
    absurd (congrArg CodiscreteFst.as h : (0 : ℕ) = 1) (by decide)
  exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, h0, fun h => h0 (h.unit_tensor ⟨1⟩)⟩

/-- `CodiscreteSnd`, the natural numbers with exactly one morphism between any two of them and
the second projection as tensor product, is strict on the left only: its tensor product of
objects is associative and has the unit object `0` as a left unit on the nose, with
identities as associativity and left unit isomorphisms, while `1 ⊗ 0` is not `1`; so it is
not strict. -/
theorem not_isStrictMonoidal_codiscreteSnd :
    (∀ x y z : CodiscreteSnd,
        ∃ (h₁ : (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)) (h₂ : 𝟙_ CodiscreteSnd ⊗ x = x),
          (α_ x y z).hom = eqToHom h₁ ∧ (λ_ x).hom = eqToHom h₂) ∧
      (⟨1⟩ : CodiscreteSnd) ⊗ 𝟙_ CodiscreteSnd ≠ ⟨1⟩ ∧ ¬ IsStrictMonoidal CodiscreteSnd := by
  have h0 : (⟨1⟩ : CodiscreteSnd) ⊗ 𝟙_ CodiscreteSnd ≠ ⟨1⟩ := fun h =>
    absurd (congrArg CodiscreteSnd.as h : (0 : ℕ) = 1) (by decide)
  exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, h0, fun h => h0 (h.tensor_unit ⟨1⟩)⟩

/-- `SignUnitor`, the monoidal category with one object, the integers as its endomorphisms,
identity associator and unit isomorphisms `-1`, is not strict: its objects satisfy the three
equalities and its associator is an identity, while its unit isomorphisms are not
identities. -/
theorem not_isStrictMonoidal_signUnitor :
    (∀ x y z : SignUnitor,
        ∃ (h₁ : (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)) (h₂ : x ⊗ 𝟙_ SignUnitor = x)
          (h₃ : 𝟙_ SignUnitor ⊗ x = x),
          (α_ x y z).hom = eqToHom h₁ ∧ (ρ_ x).hom ≠ eqToHom h₂ ∧ (λ_ x).hom ≠ eqToHom h₃) ∧
      ¬ IsStrictMonoidal SignUnitor := by
  have key : ∀ {x y : SignUnitor} (f : x ⟶ y) (h : x = y), SignUnitor.scalar f = -1 →
      f ≠ eqToHom h := fun f h hf e =>
    absurd ((congrArg SignUnitor.scalar e).symm.trans hf)
      (by rw [SignUnitor.scalar_eqToHom]; decide)
  refine ⟨fun x y z => ⟨rfl, rfl, rfl, rfl, key _ _ rfl, key _ _ rfl⟩, fun h => ?_⟩
  exact key _ _ (SignUnitor.scalar_leftUnitor_hom ⟨⟩) (h.unitor_unit_tensor_eq ⟨⟩)

/-! ### The form of the source, and properties -/

section Strict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal category is strict exactly when its objects satisfy `(A ⊗ B) ⊗ D = A ⊗ (B ⊗ D)`,
`A ⊗ 1 = A` and `1 ⊗ A = A`, and each associativity and unit isomorphism is the identity
morphism. -/
theorem isStrictMonoidal_iff_heq_id :
    IsStrictMonoidal C ↔
      (∀ A B D : C, (A ⊗ B) ⊗ D = A ⊗ (B ⊗ D) ∧ (α_ A B D).hom ≍ 𝟙 ((A ⊗ B) ⊗ D)) ∧
        (∀ A : C, A ⊗ 𝟙_ C = A ∧ (ρ_ A).hom ≍ 𝟙 (A ⊗ 𝟙_ C)) ∧
          ∀ A : C, 𝟙_ C ⊗ A = A ∧ (λ_ A).hom ≍ 𝟙 (𝟙_ C ⊗ A) := by
  have key : ∀ {X Y : C} (f : X ⟶ Y) (h : X = Y), f ≍ 𝟙 X → f = eqToHom h := by
    intro X Y f h hf
    subst h
    exact eq_of_heq hf
  constructor
  · intro h
    refine ⟨fun A B D => ⟨h.tensor_assoc A B D, ?_⟩, fun A => ⟨h.tensor_unit A, ?_⟩,
      fun A => ⟨h.unit_tensor A, ?_⟩⟩
    · rw [h.associator_eq]
      exact eqToHom_heq_id_dom _ _ _
    · rw [h.unitor_tensor_unit_eq]
      exact eqToHom_heq_id_dom _ _ _
    · rw [h.unitor_unit_tensor_eq]
      exact eqToHom_heq_id_dom _ _ _
  · rintro ⟨h₁, h₂, h₃⟩
    exact
      { tensor_assoc := fun A B D => (h₁ A B D).1
        tensor_unit := fun A => (h₂ A).1
        unit_tensor := fun A => (h₃ A).1
        associator_eq := fun A B D => key _ _ (h₁ A B D).2
        unitor_tensor_unit_eq := fun A => key _ _ (h₂ A).2
        unitor_unit_tensor_eq := fun A => key _ _ (h₃ A).2 }

/-- A monoidal category is strict exactly when the bicategory with one object that it defines,
whose 1-morphisms are the objects of `C` with the tensor product as composition, is a strict
bicategory of Mathlib. -/
theorem isStrictMonoidal_iff_strict_monoidalSingleObj :
    IsStrictMonoidal C ↔ Bicategory.Strict (MonoidalSingleObj C) := by
  constructor
  · intro h
    exact
      { id_comp := fun f => h.unit_tensor f
        comp_id := fun f => h.tensor_unit f
        assoc := fun f g k => h.tensor_assoc f g k
        leftUnitor_eqToIso := fun f => Iso.ext (h.unitor_unit_tensor_eq f)
        rightUnitor_eqToIso := fun f => Iso.ext (h.unitor_tensor_unit_eq f)
        associator_eqToIso := fun f g k => Iso.ext (h.associator_eq f g k) }
  · intro h
    have s := MonoidalSingleObj.star C
    exact
      { tensor_assoc := fun A B D => h.assoc (a := s) (b := s) (c := s) (d := s) A B D
        tensor_unit := fun A => h.comp_id (a := s) (b := s) A
        unit_tensor := fun A => h.id_comp (a := s) (b := s) A
        associator_eq := fun A B D =>
          congrArg Iso.hom (h.associator_eqToIso (a := s) (b := s) (c := s) (d := s) A B D)
        unitor_tensor_unit_eq := fun A =>
          congrArg Iso.hom (h.rightUnitor_eqToIso (a := s) (b := s) A)
        unitor_unit_tensor_eq := fun A =>
          congrArg Iso.hom (h.leftUnitor_eqToIso (a := s) (b := s) A) }

variable [IsStrictMonoidal C]

/-- In a strict monoidal category the inverses of the associativity isomorphisms are
identities. -/
theorem associator_inv_eq (A B D : C) :
    (α_ A B D).inv = eqToHom (IsStrictMonoidal.tensor_assoc A B D).symm := by
  rw [← cancel_epi (α_ A B D).hom, Iso.hom_inv_id, IsStrictMonoidal.associator_eq,
    eqToHom_trans, eqToHom_refl]

/-- In a strict monoidal category the unit isomorphisms `A → A ⊗ 1` are identities. -/
theorem rightUnitor_inv_eq (A : C) :
    (ρ_ A).inv = eqToHom (IsStrictMonoidal.tensor_unit A).symm := by
  rw [← cancel_epi (ρ_ A).hom, Iso.hom_inv_id, IsStrictMonoidal.unitor_tensor_unit_eq,
    eqToHom_trans, eqToHom_refl]

/-- In a strict monoidal category the unit isomorphisms `A → 1 ⊗ A` are identities. -/
theorem leftUnitor_inv_eq (A : C) :
    (λ_ A).inv = eqToHom (IsStrictMonoidal.unit_tensor A).symm := by
  rw [← cancel_epi (λ_ A).hom, Iso.hom_inv_id, IsStrictMonoidal.unitor_unit_tensor_eq,
    eqToHom_trans, eqToHom_refl]

/-- In a strict monoidal category the tensor product of morphisms is associative on the
nose. -/
theorem tensorHom_assoc_heq {A A' B B' D D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    (f ⊗ₘ g) ⊗ₘ h ≍ f ⊗ₘ (g ⊗ₘ h) := by
  have key := associator_naturality f g h
  rw [IsStrictMonoidal.associator_eq, IsStrictMonoidal.associator_eq] at key
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq key).trans (eqToHom_comp_heq _ _))

/-- In a strict monoidal category, tensoring a morphism with the unit object on the right
does not change it. -/
theorem whiskerRight_unit_heq {A B : C} (f : A ⟶ B) : f ▷ 𝟙_ C ≍ f := by
  have key := rightUnitor_naturality f
  rw [IsStrictMonoidal.unitor_tensor_unit_eq, IsStrictMonoidal.unitor_tensor_unit_eq] at key
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq key).trans (eqToHom_comp_heq _ _))

/-- In a strict monoidal category, tensoring a morphism with the unit object on the left
does not change it. -/
theorem whiskerLeft_unit_heq {A B : C} (f : A ⟶ B) : 𝟙_ C ◁ f ≍ f := by
  have key := leftUnitor_naturality f
  rw [IsStrictMonoidal.unitor_unit_tensor_eq, IsStrictMonoidal.unitor_unit_tensor_eq] at key
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq key).trans (eqToHom_comp_heq _ _))

end Strict

end StrictMonoidalSanity

end TensorCat
