import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.Lemmas.TensorCat.WittGroup.RelativeCentreProducts
import Canon.Lemmas.TensorCat.WittGroup.SuperClasses

/-!
# The monoid of braided fusion categories over super vector spaces

Let `k` be an algebraically closed field of characteristic zero and `sVec` the category of super
vector spaces over `k`. The braided fusion categories whose Müger centre is a copy of `sVec`, taken
up to braided equivalence, form a commutative monoid under the tensor product over `sVec`, and the
relative centres of fusion categories over `sVec` form a submonoid. Davydov, Nikshych and Ostrik
obtain the super Witt group from it by putting the relative centres equal to one.

## Main definitions

* `Published.WittGroup.SuperBraidedClass k`: the braided equivalence classes, a commutative monoid.
* `Published.WittGroup.SuperBraidedClass.mk D`: the class of `D`.
* `Published.WittGroup.SuperBraidedClass.relativeCenters k`: the submonoid of the relative centres.
* `Published.WittGroup.superReverse D`: the category `D` with the reversed braiding.
-/

universe v

open CategoryTheory MonoidalCategory TensorCat

namespace Published.WittGroup

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- Braided equivalence, as an equivalence relation on the braided fusion categories over
`sVec`. -/
def superBraidedSetoid (k : Type v) [Field k] : Setoid (SuperBraidedFusionCat.{v, v} k) where
  r D E := IsBraidedEquivalent k D.Obj E.Obj
  iseqv := ⟨fun D => .refl k D.Obj, .symm, .trans⟩

/-- The classes of braided fusion categories over the field `k` with Müger centre `sVec`, up to
braided equivalence. Such a category comes with a braided embedding of the super vector spaces onto
its Müger centre. When `k` is algebraically closed of characteristic zero the classes form a
commutative monoid, the product being the tensor product over `sVec`: the monoid `NBFC(E)` of the
first source for `E = sVec`.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.73
See more: dno-structure-witt-group p.19
See more: dmno-witt-group-non p.3
See more: dno-structure-witt-group p.22
Convention: the equivalences need not respect the embeddings of `sVec`; they do so up to a monoidal isomorphism, since `sVec` is embedded onto the Müger centre. -/
def SuperBraidedClass (k : Type v) [Field k] : Type (v + 2) :=
  Quotient (superBraidedSetoid k)

namespace SuperBraidedClass

variable {k : Type v} [Field k]

/-- The class of a braided fusion category over `sVec`. -/
def mk (D : SuperBraidedFusionCat.{v, v} k) : SuperBraidedClass k :=
  Quotient.mk (superBraidedSetoid k) D

/-- Two categories have the same class exactly when they are braided equivalent. -/
theorem mk_eq_mk_iff {D E : SuperBraidedFusionCat.{v, v} k} :
    mk D = mk E ↔ IsBraidedEquivalent k D.Obj E.Obj :=
  Quotient.eq (r := superBraidedSetoid k)

/-- Every class is the class of a category. -/
theorem mk_surjective : Function.Surjective (mk : SuperBraidedFusionCat.{v, v} k → _) :=
  Quotient.exists_rep

variable [IsAlgClosed k]

/-- The neutral class is that of `sVec` itself. -/
noncomputable instance : One (SuperBraidedClass k) where
  one := mk (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose

/-- A category has the neutral class exactly when it is braided equivalent to `sVec`. -/
theorem mk_eq_one_iff {D : SuperBraidedFusionCat.{v, v} k} :
    mk D = 1 ↔ IsBraidedEquivalent k D.Obj (SuperVec k).1 := by
  have h := (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose_spec.1
  exact mk_eq_mk_iff.trans ⟨fun hD => hD.trans h, fun hD => hD.trans h.symm⟩

variable [CharZero k]

/-- The multiplication of the classes is the tensor product over `sVec`. -/
noncomputable instance : Mul (SuperBraidedClass k) where
  mul := Quotient.lift₂ (s₁ := superBraidedSetoid k) (s₂ := superBraidedSetoid k)
    (fun D E => mk (SuperBraidedFusionCat.exists_isSuperTensorProduct D E).choose)
    fun D E D' E' hD hE => mk_eq_mk_iff.2 <|
      SuperBraidedFusionCat.isBraidedEquivalent_of_isSuperTensorProduct
        (SuperBraidedFusionCat.exists_isSuperTensorProduct D E).choose_spec
        (SuperBraidedFusionCat.isSuperTensorProduct_congr
          (SuperBraidedFusionCat.exists_isSuperTensorProduct D' E').choose_spec hD hE (.refl _ _))

/-- The product of the classes of `D` and `E` is the class of `P` exactly when `P` is a tensor
product of `D` and `E` over `sVec`. -/
theorem mk_mul_mk_eq_iff {D E P : SuperBraidedFusionCat.{v, v} k} :
    mk D * mk E = mk P ↔ IsSuperTensorProduct k D.emb E.emb P.Obj := by
  have h := (SuperBraidedFusionCat.exists_isSuperTensorProduct D E).choose_spec
  refine mk_eq_mk_iff.trans ⟨fun hP => ?_, fun hP => ?_⟩
  · exact SuperBraidedFusionCat.isSuperTensorProduct_congr h (.refl _ _) (.refl _ _) hP
  · exact SuperBraidedFusionCat.isBraidedEquivalent_of_isSuperTensorProduct h hP

/-- Every product of two classes is the class of a tensor product over `sVec`. -/
theorem exists_mk_mul_mk (D E : SuperBraidedFusionCat.{v, v} k) :
    ∃ P, IsSuperTensorProduct k D.emb E.emb P.Obj ∧ mk D * mk E = mk P := by
  obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct D E
  exact ⟨P, hP, mk_mul_mk_eq_iff.2 hP⟩

/-- The multiplication of the classes is commutative. -/
theorem mul_comm' (x y : SuperBraidedClass k) : x * y = y * x := by
  obtain ⟨D, rfl⟩ := mk_surjective x
  obtain ⟨E, rfl⟩ := mk_surjective y
  obtain ⟨P, hP, h⟩ := exists_mk_mul_mk D E
  exact h.trans (mk_mul_mk_eq_iff.2 (SuperBraidedFusionCat.isSuperTensorProduct_comm hP)).symm

/-- The class of `sVec` is neutral. -/
theorem mul_one' (x : SuperBraidedClass k) : x * 1 = x := by
  obtain ⟨D, rfl⟩ := mk_surjective x
  have hU := (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose_spec
  obtain ⟨P, hP, h⟩ := exists_mk_mul_mk D
    (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose
  exact h.trans (mk_eq_mk_iff.2
    (SuperBraidedFusionCat.isBraidedEquivalent_of_FPdimCat_eq_two hP hU.2).symm)

/-- The braided fusion categories over `sVec` form a commutative monoid under the tensor product
over `sVec`, with `sVec` as neutral element. -/
noncomputable instance : CommMonoid (SuperBraidedClass k) where
  mul_comm := mul_comm'
  mul_assoc x y z := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    obtain ⟨E, rfl⟩ := mk_surjective y
    obtain ⟨F, rfl⟩ := mk_surjective z
    obtain ⟨P, hP, h⟩ := exists_mk_mul_mk D E
    obtain ⟨Q, hQ, h'⟩ := exists_mk_mul_mk P F
    obtain ⟨R, hR, h''⟩ := exists_mk_mul_mk E F
    rw [h, h', h'']
    exact (mk_mul_mk_eq_iff.2 (SuperBraidedFusionCat.isSuperTensorProduct_assoc hP hQ hR)).symm
  one_mul x := (mul_comm' 1 x).trans (mul_one' x)
  mul_one := mul_one'

variable (k) in
/-- The submonoid of the relative centres: the classes of the braided fusion categories over `sVec`
that are the relative centre `Z(A, sVec)` of a fusion category `A` over `sVec`, which is the
centralizer of `sVec` in the Drinfeld centre of `A`. The quotient by this submonoid is the super
Witt group.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.73
See more: dno-structure-witt-group p.18
See more: dno-structure-witt-group p.19 -/
def relativeCenters : Submonoid (SuperBraidedClass k) where
  carrier := {x | ∃ D, mk D = x ∧ IsSuperWittEquivalent.IsRelativeCenter k D.emb}
  mul_mem' := by
    rintro _ _ ⟨D, rfl, hD⟩ ⟨E, rfl, hE⟩
    obtain ⟨P, hP, h⟩ := exists_mk_mul_mk D E
    exact ⟨P, h.symm, SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct hD hE hP⟩
  one_mem' := by
    have hU := (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose_spec
    obtain ⟨P, hP, -⟩ := exists_mk_mul_mk
      (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose
      (SuperBraidedFusionCat.exists_isBraidedEquivalent_superVec k).choose.reverse
    exact ⟨P, mk_eq_mk_iff.2
      (SuperBraidedFusionCat.isBraidedEquivalent_of_FPdimCat_eq_two hP hU.2).symm,
      SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hP⟩

end SuperBraidedClass

variable {k : Type v} [Field k]

/-- The reverse of a braided fusion category over `sVec`: the same fusion category with the
braiding `X ⊗ Y ≅ Y ⊗ X` that is inverse to the braiding `Y ⊗ X ≅ X ⊗ Y`, and the same embedding of
`sVec`.

See more: dno-structure-witt-group p.4
See more: dno-structure-witt-group p.18 -/
def superReverse (D : SuperBraidedFusionCat.{v, v} k) : SuperBraidedFusionCat.{v, v} k :=
  ⟨D.Obj, D.category, D.preadditive, D.linear, D.monoidalCategory, reverseBraidedCategory D.Obj,
    D.emb,
    @Functor.Braided.mk _ _ _ _ _ _ _ (reverseBraidedCategory D.Obj) D.emb
      D.embBraided.toMonoidal fun X Y => by
        change _ = (β_ (D.emb.obj Y) (D.emb.obj X)).inv ≫ _
        rw [Iso.eq_inv_comp, ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc,
          ← Functor.map_comp, SymmetricCategory.symmetry, CategoryTheory.Functor.map_id,
          Category.comp_id],
    D.isFusion, D.embAdditive, D.embLinear, D.embFull, D.embFaithful, by
      rw [SuperBraidedFusionCat.essImage_emb_eq_mugerCenter]
      ext X
      refine forall₂_congr fun Y _ => ?_
      change (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ ↔ (β_ Y X).inv ≫ (β_ X Y).inv = 𝟙 _
      rw [← IsIso.inv_eq_inv, IsIso.inv_comp, IsIso.Iso.inv_hom, IsIso.Iso.inv_hom, IsIso.inv_id]⟩

end Published.WittGroup
