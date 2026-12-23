import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The categorical Witt group

The Witt group of an algebraically closed field `k` of characteristic zero is the set of the
classes `[C]` of the non-degenerate braided fusion categories `C` over `k` modulo Witt
equivalence, with the Deligne tensor product as multiplication, `[C] · [D] = [C ⊠ D]`.  The
Drinfeld centres of fusion categories form the neutral class, and the inverse of `[C]` is the class
of `C` with the reversed braiding (Davydov–Müger–Nikshych–Ostrik 2013, §5.1).

## Main definitions

* `TensorCat.WittGroup k`: the categorical Witt group of `k`.
* `TensorCat.wittClass k C`: the class `[C]` of `C` in it.

The first properties of the classes are in `Canon.Lemmas.TensorCat.WittGroup.Basic`.
-/

universe w v

noncomputable section

namespace TensorCat

open CategoryTheory NondegenerateBraidedFusionCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

/-- The set of the **Witt classes** of an algebraically closed field `k`: the non-degenerate braided
fusion categories over `k` modulo Witt equivalence (`TensorCat.IsWittEquivalent`).

In characteristic zero Witt equivalence is an equivalence relation (`TensorCat.wittSetoid`), so that
two categories are in the same class exactly when they are Witt equivalent, and the classes form a
group, the Witt group `TensorCat.WittGroup k`.

See more: dmno-witt-group-non p.25
Convention: for a field of any characteristic, where the classes are those of the equivalence relation that Witt equivalence generates; in characteristic 0, the case of the source, this is Witt equivalence itself. The objects of a category form a type in the universe above that of the morphisms. -/
def WittClasses (k : Type w) [Field k] [IsAlgClosed k] : Type max w (v + 2) :=
  Quot fun C D : NondegenerateBraidedFusionCat.{w, v} k => IsWittEquivalent k C.Obj D.Obj

/-- Witt equivalence, as an equivalence relation on the non-degenerate braided fusion categories
over an algebraically closed field `k` of characteristic zero. -/
def wittSetoid (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    Setoid (NondegenerateBraidedFusionCat.{w, v} k) where
  r C D := IsWittEquivalent k C.Obj D.Obj
  iseqv :=
    { refl := fun C =>
        have := small C
        wittClass_eq_iff_isWittEquivalent.1 rfl
      symm := fun {C _} h =>
        have := small C
        wittClass_eq_iff_isWittEquivalent.1 (wittClass_eq_iff_isWittEquivalent.2 h).symm
      trans := fun {C _ _} h h' =>
        have := small C
        wittClass_eq_iff_isWittEquivalent.1 ((wittClass_eq_iff_isWittEquivalent.2 h).trans
          (wittClass_eq_iff_isWittEquivalent.2 h')) }

namespace WittGroup

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]
  {C C' D D' P P' : NondegenerateBraidedFusionCat.{w, v} k}

/-- Deligne products of Witt equivalent categories are Witt equivalent. -/
theorem isProduct_congr (hC : wittSetoid k C C') (hD : wittSetoid k D D') (h : IsProduct C D P)
    (h' : IsProduct C' D' P') : wittSetoid k P P' :=
  wittClass_eq_iff_isWittEquivalent.1 <| by
    rw [wittClass_eq_mul h, wittClass_eq_mul h', wittClass_eq_iff_isWittEquivalent.2 hC,
      wittClass_eq_iff_isWittEquivalent.2 hD]

/-- Witt equivalent categories remain Witt equivalent when both braidings are reversed. -/
theorem reverse_congr (h : wittSetoid k C D) : wittSetoid k C.reverse D.reverse :=
  wittClass_eq_iff_isWittEquivalent.1 <| by
    rw [wittClass_reverse, wittClass_reverse, wittClass_eq_iff_isWittEquivalent.2 h]

/-- Categories with the same class modulo the Drinfeld centres are Witt equivalent. -/
theorem of_wittClass_eq (h : NondegenerateBraidedFusionCat.wittClass C =
    NondegenerateBraidedFusionCat.wittClass D) : wittSetoid k C D :=
  wittClass_eq_iff_isWittEquivalent.1 h

variable (k) in
/-- Some non-degenerate braided fusion category is the Drinfeld centre of a fusion category. -/
theorem exists_isCenter : ∃ Z : NondegenerateBraidedFusionCat.{w, v} k, IsCenter Z :=
  let ⟨Z, _, hZ⟩ := one_mem (BraidedClass.centers.{w, v} k)
  ⟨Z, hZ⟩

/-- The group law on the Witt classes: `[C] · [D]` is the class of a Deligne product of `C` and
`D`, the neutral element is the class of a Drinfeld centre, and the inverse of `[C]` is the class of
`C` with the reversed braiding.  All Deligne products of `C` and `D` have the same class, and so
have all Drinfeld centres of fusion categories, one of which is the category of vector spaces. -/
instance commGroup : CommGroup (WittClasses.{w, v} k) where
  mul := Quotient.map₂ (fun C D => Classical.choose (p := IsProduct C D) (exists_isProduct C D))
    fun _ _ hC _ _ hD => isProduct_congr hC hD (Classical.choose_spec (exists_isProduct _ _))
      (Classical.choose_spec (exists_isProduct _ _))
  one := Quotient.mk (wittSetoid k) (Classical.choose (p := IsCenter) (exists_isCenter k))
  inv := Quotient.map NondegenerateBraidedFusionCat.reverse fun _ _ => reverse_congr
  mul_assoc := by
    rintro ⟨C⟩ ⟨D⟩ ⟨E⟩
    refine Quotient.sound (of_wittClass_eq ?_)
    simp only [wittClass_eq_mul (exists_isProduct _ _).choose_spec, mul_assoc]
  one_mul := by
    rintro ⟨C⟩
    refine Quotient.sound (of_wittClass_eq ?_)
    rw [wittClass_eq_mul (exists_isProduct _ _).choose_spec,
      wittClass_eq_one_iff.2 (exists_isCenter k).choose_spec, one_mul]
  mul_one := by
    rintro ⟨C⟩
    refine Quotient.sound (of_wittClass_eq ?_)
    rw [wittClass_eq_mul (exists_isProduct _ _).choose_spec,
      wittClass_eq_one_iff.2 (exists_isCenter k).choose_spec, mul_one]
  inv_mul_cancel := by
    rintro ⟨C⟩
    refine Quotient.sound (of_wittClass_eq ?_)
    rw [wittClass_eq_mul (exists_isProduct _ _).choose_spec, wittClass_reverse, inv_mul_cancel,
      wittClass_eq_one_iff.2 (exists_isCenter k).choose_spec]
  mul_comm := by
    rintro ⟨C⟩ ⟨D⟩
    refine Quotient.sound (of_wittClass_eq ?_)
    simp only [wittClass_eq_mul (exists_isProduct _ _).choose_spec, mul_comm]

end WittGroup

/-- The categorical Witt group of an algebraically closed field `k` of characteristic zero: the
group of the classes `[C]` of the non-degenerate braided fusion categories `C` over `k` modulo Witt
equivalence (`TensorCat.IsWittEquivalent`: some Deligne products `C ⊠ Z(A₁)` and `D ⊠ Z(A₂)` with
Drinfeld centres of fusion categories are braided equivalent), with the multiplication given on the
classes by the Deligne tensor product, `[C] · [D] = [C ⊠ D]`, and with the class of the Drinfeld
centres of fusion categories as neutral element (`TensorCat.WittGroup.commGroup`).

The categories have their objects in `Type (v + 1)` and their morphisms in `Type v`, as the
finite-dimensional vector spaces over a field `k : Type v` have; `k` has a copy in `Type v`, as it
has whenever there is a fusion category of this size.

See more: egno-tensor-categories p.279
See more: egno-tensor-categories p.279
Convention: `k` has characteristic 0 and a copy in the universe of the morphisms; then the Witt classes form a group under the Deligne product. The objects of a category form a type in the next universe. Non-degenerate means that the Müger centre is trivial. -/
abbrev WittGroup (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k] :
    Type max w (v + 2) :=
  CommGrpCat.of (WittClasses.{w, v} k)

/-- The class `[C]` of a non-degenerate braided fusion category in the Witt group. -/
def WittGroup.mk {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]
    (C : NondegenerateBraidedFusionCat.{w, v} k) : WittGroup.{w, v} k :=
  Quotient.mk (wittSetoid k) C

/-- The Witt class `[C]` of a non-degenerate braided fusion category `C` over an algebraically
closed field `k`: the set of the non-degenerate braided fusion categories that are Witt equivalent
to `C`, as an element of the set `TensorCat.WittClasses k` of all Witt classes.  In characteristic
zero these are the elements of the Witt group `TensorCat.WittGroup k`.

See more: egno-tensor-categories p.279
See more: dmno-witt-group-non p.25
Convention: for a field of any characteristic, as for `TensorCat.WittClasses`; the objects of `C` form a type in the universe above that of the morphisms, as in the set of categories whose classes form the Witt group. -/
def wittClass (k : Type w) [Field k] [IsAlgClosed k] (C : Type (v + 1)) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (hC : IsFusion k C)
    (h : HasTrivialMugerCenter C) : WittClasses.{w, v} k :=
  Quot.mk _ ⟨C, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hC, h⟩

end TensorCat
