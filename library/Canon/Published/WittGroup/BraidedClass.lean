import Canon.Lemmas.Links.WittGroup.BraidedProducts

/-!
# The monoid of non-degenerate braided fusion categories

The non-degenerate braided fusion categories over an algebraically closed field `k` of
characteristic zero, taken up to braided equivalence, form a commutative monoid: the product of
the classes of `C` and `D` is the class of their Deligne product `C ⊠ D`, and the neutral element
is the class of the category of finite-dimensional vector spaces. The classes of the Drinfeld
centres of fusion categories form a submonoid. The quotient of the monoid by this submonoid is the
Witt group `TensorCat.WittGroup k`.

## Main definitions

* `Published.WittGroup.braidedSetoid k`: braided equivalence as an equivalence relation.
* `Published.WittGroup.BraidedClass k`: the set of classes, a commutative monoid.
* `Published.WittGroup.braidedClass C`: the class of `C`.
* `Published.WittGroup.drinfeldCenters k`: the submonoid of the classes of Drinfeld centres.
-/

open CategoryTheory TensorCat TensorCat.NondegenerateBraidedFusionCat

universe w v

namespace Published.WittGroup

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

/-- Braided equivalence as an equivalence relation on the non-degenerate braided fusion categories
over a field `k`: `C` and `D` are related when there is a `k`-linear braided monoidal functor from
`C` to `D` that is an equivalence of categories.

Convention: the equivalences are `k`-linear, as the categories are.

See more: egno-tensor-categories p.213 -/
def braidedSetoid (k : Type w) [Field k] : Setoid (NondegenerateBraidedFusionCat.{w, v} k) where
  r C D := IsBraidedEquivalent k C.Obj D.Obj
  iseqv := ⟨fun C => .refl k C.Obj, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The set of the non-degenerate braided fusion categories over `k` up to braided equivalence.
For `k` algebraically closed of characteristic zero it is a commutative monoid, and its quotient
by the submonoid of the Drinfeld centres is the Witt group.

Convention: the objects of a category form a type in the universe above that of its morphisms.

See more: dmno-witt-group-non p.3
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.73 -/
def BraidedClass (k : Type w) [Field k] : Type max w (v + 2) :=
  Quotient (braidedSetoid.{w, v} k)

/-- The class of a non-degenerate braided fusion category `C`, to which the categories belong that
are braided equivalent to `C`.

See more: dmno-witt-group-non p.3
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.73 -/
def braidedClass {k : Type w} [Field k] (C : NondegenerateBraidedFusionCat.{w, v} k) :
    BraidedClass.{w, v} k :=
  Quotient.mk (braidedSetoid k) C

/-- Two non-degenerate braided fusion categories have the same class exactly when they are braided
equivalent. -/
theorem braidedClass_eq_iff {k : Type w} [Field k] {C D : NondegenerateBraidedFusionCat.{w, v} k} :
    braidedClass C = braidedClass D ↔ IsBraidedEquivalent k C.Obj D.Obj :=
  Quotient.eq

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- The commutative monoid of the non-degenerate braided fusion categories over an algebraically
closed field `k` of characteristic zero, up to braided equivalence. The product of the classes of
`C` and `D` is the class of a Deligne product of `C` and `D` with the product braiding, and the
neutral element is the class of the category of finite-dimensional vector spaces.

See more: dmno-witt-group-non p.3
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.73 -/
noncomputable instance instCommMonoidBraidedClass : CommMonoid (BraidedClass.{v, v} k) where
  mul := Quotient.map₂ (fun C D => (exists_isProduct C D).choose) fun C C' hC D D' hD =>
    isBraidedEquivalent_of_isProduct (exists_isProduct C D).choose_spec
      (exists_isProduct C' D').choose_spec hC hD
  mul_assoc := by
    rintro ⟨C⟩ ⟨D⟩ ⟨E⟩
    exact Quotient.sound (isBraidedEquivalent_of_isProduct
      (isProduct_assoc (exists_isProduct C D).choose_spec (exists_isProduct _ E).choose_spec
        (exists_isProduct D E).choose_spec) (exists_isProduct C _).choose_spec (.refl k _)
      (.refl k _))
  one := braidedClass (vectorSpaces k)
  one_mul := by
    rintro ⟨C⟩
    exact Quotient.sound
      (isBraidedEquivalent_of_isProduct_vectorSpaces (exists_isProduct _ C).choose_spec).symm
  mul_one := by
    rintro ⟨C⟩
    exact Quotient.sound (isBraidedEquivalent_of_isProduct_vectorSpaces
      (isProduct_symm (exists_isProduct C _).choose_spec)).symm
  mul_comm := by
    rintro ⟨C⟩ ⟨D⟩
    exact Quotient.sound (isBraidedEquivalent_of_isProduct (exists_isProduct C D).choose_spec
      (isProduct_symm (exists_isProduct D C).choose_spec) (.refl k _) (.refl k _))

/-- The product of the classes of `C` and `D` is the class of every Deligne product of `C` and
`D`. -/
theorem braidedClass_mul {C D P : NondegenerateBraidedFusionCat.{v, v} k} (h : IsProduct C D P) :
    braidedClass C * braidedClass D = braidedClass P :=
  Quotient.sound (isBraidedEquivalent_of_isProduct (exists_isProduct C D).choose_spec h
    (.refl k _) (.refl k _))

variable (k) in
/-- The submonoid of the Drinfeld centres in the monoid of the non-degenerate braided fusion
categories over an algebraically closed field `k` of characteristic zero: a class belongs to it
when its categories are braided equivalent to the Drinfeld centre of a fusion category over `k`.

See more: dmno-witt-group-non p.3
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.73 -/
def drinfeldCenters : Submonoid (BraidedClass.{v, v} k) where
  carrier := {a | ∃ Z : NondegenerateBraidedFusionCat.{v, v} k, IsFusionCenter k Z.Obj ∧
    braidedClass Z = a}
  mul_mem' := by
    rintro _ _ ⟨Z, hZ, rfl⟩ ⟨W, hW, rfl⟩
    obtain ⟨P, hP⟩ := exists_isProduct Z W
    exact ⟨P, isFusionCenter_of_isProduct hP hZ hW, (braidedClass_mul hP).symm⟩
  one_mem' := ⟨vectorSpaces k, isFusionCenter_vectorSpaces k, rfl⟩

end Published.WittGroup
