import Canon.TensorCat.SuperWitt
import Mathlib.GroupTheory.PresentedGroup

/-!
# The super Witt group

Let `k` be an algebraically closed field of characteristic zero and `sVec` the category of super
vector spaces over `k`.  The super Witt group `sW` is formed by the classes of the braided fusion
categories over `sVec`, those with a braided full embedding of `sVec` onto the Müger centre,
modulo Witt equivalence over `sVec`, multiplied by the tensor product over `sVec`.  For a
non-degenerate braided fusion category `C` the category `C ⊠ sVec`, with `sVec` embedded as the
second factor, is one of them; this gives the homomorphism from the Witt group to `sW`.

The group is given by generators and relations: one generator for each braided fusion category
over `sVec`, the relation `[D] = [D']` for super Witt equivalent `D` and `D'`, and the relation
`[P] = [D] · [D']` for every tensor product `P` of `D` and `D'` over `sVec`.  The super Witt
classes form a group under the tensor product over `sVec`, so every element of the presented group
is the class of a category, and two classes are equal exactly for super Witt equivalent
categories (when `k` lies in the universe of the morphisms).

## Main definitions

* `TensorCat.SuperBraidedFusionCat k`: the braided fusion categories over `sVec`.
* `TensorCat.SuperWittGroup k`: the super Witt group of `k`.
* `TensorCat.superWittClass k e`: the class of the category in which `sVec` is embedded by `e`.
* `TensorCat.IsSuperization k C e`: the category in which `sVec` is embedded by `e` is
  `C ⊠ sVec`.
-/

universe w v u u₁

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The braided fusion categories over `sVec` over the field `k`: the braided fusion categories
`Obj` with a full and faithful `k`-linear braided functor `emb` from the super vector spaces
whose image is the Müger centre of `Obj`.  The objects form a type in the universe above that
of the morphisms. -/
def SuperBraidedFusionCat (k : Type w) [Field k] : Type max w (v + 2) :=
  Σ' (Obj : Type (v + 1)) (_ : Category.{v} Obj) (_ : Preadditive Obj) (_ : Linear k Obj)
    (_ : MonoidalCategory Obj) (_ : BraidedCategory Obj) (emb : (SuperVec k).1 ⥤ Obj)
    (_ : emb.Braided),
    IsFusion k Obj ∧ emb.Additive ∧ emb.Linear k ∧ emb.Full ∧ emb.Faithful ∧
      emb.essImage = mugerCenter Obj

namespace SuperBraidedFusionCat

variable {k : Type w} [Field k]

/-- The type of objects of a braided fusion category over `sVec`. -/
abbrev Obj (D : SuperBraidedFusionCat.{w, v} k) : Type (v + 1) :=
  D.1

/-- The morphisms of a braided fusion category over `sVec` and their composition. -/
abbrev category (D : SuperBraidedFusionCat.{w, v} k) : Category.{v} D.Obj :=
  D.2.1

attribute [local instance] category

/-- The sums of morphisms of a braided fusion category over `sVec`. -/
abbrev preadditive (D : SuperBraidedFusionCat.{w, v} k) : Preadditive D.Obj :=
  D.2.2.1

attribute [local instance] preadditive

/-- The multiples of the morphisms of a braided fusion category over `sVec` by scalars. -/
abbrev linear (D : SuperBraidedFusionCat.{w, v} k) : Linear k D.Obj :=
  D.2.2.2.1

/-- The tensor product of a braided fusion category over `sVec`. -/
abbrev monoidalCategory (D : SuperBraidedFusionCat.{w, v} k) : MonoidalCategory D.Obj :=
  D.2.2.2.2.1

attribute [local instance] linear monoidalCategory

/-- The braiding of a braided fusion category over `sVec`. -/
abbrev braidedCategory (D : SuperBraidedFusionCat.{w, v} k) : BraidedCategory D.Obj :=
  D.2.2.2.2.2.1

attribute [local instance] braidedCategory

/-- The embedding of `sVec` in a braided fusion category over it. -/
abbrev emb (D : SuperBraidedFusionCat.{w, v} k) : (SuperVec k).1 ⥤ D.Obj :=
  D.2.2.2.2.2.2.1

/-- The embedding of `sVec` is a braided functor. -/
abbrev embBraided (D : SuperBraidedFusionCat.{w, v} k) : D.emb.Braided :=
  D.2.2.2.2.2.2.2.1

/-- A braided fusion category over `sVec` is a fusion category. -/
theorem isFusion (D : SuperBraidedFusionCat.{w, v} k) : IsFusion k D.Obj :=
  D.2.2.2.2.2.2.2.2.1

/-- The embedding of `sVec` is additive. -/
theorem embAdditive (D : SuperBraidedFusionCat.{w, v} k) : D.emb.Additive :=
  D.2.2.2.2.2.2.2.2.2.1

/-- The embedding of `sVec` is `k`-linear. -/
theorem embLinear (D : SuperBraidedFusionCat.{w, v} k) : D.emb.Linear k :=
  D.2.2.2.2.2.2.2.2.2.2.1

/-- The embedding of `sVec` is full. -/
theorem embFull (D : SuperBraidedFusionCat.{w, v} k) : D.emb.Full :=
  D.2.2.2.2.2.2.2.2.2.2.2.1

/-- The embedding of `sVec` is faithful. -/
theorem embFaithful (D : SuperBraidedFusionCat.{w, v} k) : D.emb.Faithful :=
  D.2.2.2.2.2.2.2.2.2.2.2.2.1

end SuperBraidedFusionCat

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The relators of the super Witt group, in the free group on the braided fusion categories
over `sVec`, whose generators are written `[D]`: `[D] · [D']⁻¹` for `D` and `D'` Witt equivalent
over `sVec`, and `[P] · ([D] · [D'])⁻¹` for every tensor product `P` of `D` and `D'` over
`sVec`. -/
def superWittRelators (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    Set (FreeGroup (SuperBraidedFusionCat.{w, v} k)) :=
  {r | ∃ D D' : SuperBraidedFusionCat.{w, v} k, IsSuperWittEquivalent k D.emb D'.emb ∧
      r = FreeGroup.of D * (FreeGroup.of D')⁻¹} ∪
    {r | ∃ D D' P : SuperBraidedFusionCat.{w, v} k, IsSuperTensorProduct k D.emb D'.emb P.Obj ∧
      r = FreeGroup.of P * (FreeGroup.of D * FreeGroup.of D')⁻¹}

/-- The super Witt group `sW` of an algebraically closed field `k` of characteristic zero: the
group generated by the classes `[D]` of the braided fusion categories `D` over `sVec`, two
categories having the same class when they are Witt equivalent over `sVec`
(`TensorCat.IsSuperWittEquivalent`), with the multiplication given on the classes by the
tensor product over `sVec`, `[D] · [D'] = [D ⊠_sVec D']` (`TensorCat.IsSuperTensorProduct`).

See more: egno-tensor-categories p.280
See more: egno-tensor-categories p.280
Convention: presented by generators `[D]` with `[D] = [D']` for super Witt equivalent categories and `[D ⊠_sVec D'] = [D] · [D']`; for `k` in the universe of the morphisms it is the group of classes, each element exactly one class. Over `sVec`: the image of `sVec` is the whole Müger centre. -/
abbrev SuperWittGroup (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] : Type max w (v + 2) :=
  PresentedGroup (superWittRelators.{w, v} k)

/-- The group structure of the super Witt group, that of the presented group, as an instance. -/
instance instGroupSuperWittGroup (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    Group (SuperWittGroup.{w, v} k) :=
  inferInstanceAs (Group (PresentedGroup (superWittRelators.{w, v} k)))

/-- The super Witt class of a braided fusion category `D` over `sVec`, with `sVec` embedded by
`e` onto the Müger centre: the element of `TensorCat.SuperWittGroup k` that is the generator
belonging to `D` and `e`.

Convention: the objects of `D` form a type in the universe above that of the morphisms, as in the set of categories from which the super Witt group is built.

See more: egno-tensor-categories p.280 -/
def superWittClass (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {D : Type (v + 1)}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [hD : IsFusion k D] (e : (SuperVec k).1 ⥤ D) [e.Braided] [ha : e.Additive]
    [hl : e.Linear k] [hf : e.Full] [hi : e.Faithful] (h : e.essImage = mugerCenter D) :
    SuperWittGroup.{w, v} k :=
  PresentedGroup.of ⟨D, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, e, ‹_›, hD, ha, hl, hf, hi, h⟩

/-- The braided category `P`, with the functor `e` from `sVec` to `P`, is the category
`C ⊠ sVec` over `sVec`: a monoidal functor `T : C × sVec ⥤ P`, braided for the product
braiding, exhibits `P` as the Deligne product of `C` and `sVec`, and `e` is isomorphic to the
second embedding `V ↦ T (𝟙, V)`.

See more: egno-tensor-categories p.280 -/
def IsSuperization (k : Type v) [Field k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [BraidedCategory P] (e : (SuperVec k).1 ⥤ P) : Prop :=
  ∃ (T : C × (SuperVec k).1 ⥤ P) (_ : T.Monoidal),
    IsDeligneProduct k T ∧ IsProdBraided T ∧
      Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T)

end TensorCat
