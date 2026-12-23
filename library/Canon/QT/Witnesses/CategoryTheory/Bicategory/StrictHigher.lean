import Canon.CategoryTheory.Bicategory.StrictHigher
import Canon.CategoryTheory.Bicategory.StrictHigher.Sanity

universe u

namespace QT.Witnesses.CategoryTheory.Bicategory.StrictHigher

open _root_.CategoryTheory
open _root_.CategoryTheory.StrictHigherSanity (ZTwo)

/-- The two objects of the 2-groupoid. -/
inductive TwoObj : Type
  | a : TwoObj
  | b : TwoObj
  deriving DecidableEq

/-- `TwoObj` is finite. -/
instance : Fintype TwoObj where
  elems := {TwoObj.a, TwoObj.b}
  complete x := by cases x <;> simp

/-- The group law `η = (1 * η) * 1` of `ℤ/2`, which is every unitor and associator
axiom of `TwoObj` once `≫` in `B(ℤ/2)` is read as the product. -/
theorem unitLaw (η : ZTwo) : η = (1 * η) * 1 := ((mul_one (1 * η)).trans (one_mul η)).symm

/-- The 2-groupoid: one 1-morphism `star` between any two objects, 2-morphisms `ℤ/2`
(vertical composition the product), whiskering the identity on 2-morphisms, and identity
associators and unitors. -/
instance : Bicategory.{0, 0} TwoObj where
  Hom _ _ := SingleObj ZTwo
  id _ := SingleObj.star ZTwo
  comp _ _ := SingleObj.star ZTwo
  homCategory _ _ := inferInstanceAs (Category (SingleObj ZTwo))
  whiskerLeft := fun {_ _ _} _ {_ _} η => η
  whiskerRight := fun {_ _ _} {_ _} η _ => η
  associator := fun {_ _ _ _} _ _ _ => Iso.refl _
  leftUnitor := fun {_ _} _ => Iso.refl _
  rightUnitor := fun {_ _} _ => Iso.refl _
  whiskerLeft_id := fun {_ _ _} _ _ => rfl
  whiskerLeft_comp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  id_whiskerLeft := fun {_ _} {_ _} η => unitLaw η
  comp_whiskerLeft := fun {_ _ _ _} _ _ {_ _} η => unitLaw η
  id_whiskerRight := fun {_ _ _} _ _ => rfl
  comp_whiskerRight := fun {_ _ _} {_ _ _} _ _ _ => rfl
  whiskerRight_id := fun {_ _} {_ _} η => unitLaw η
  whiskerRight_comp := fun {_ _ _ _} {_ _} η _ _ => unitLaw η
  whisker_assoc := fun {_ _ _ _} _ {_ _} η _ => unitLaw η
  whisker_exchange := fun {_ _ _} {_ _} {_ _} η θ => mul_comm (@id ZTwo η) (@id ZTwo θ)
  pentagon := fun {_ _ _ _ _} _ _ _ _ => mul_one ((1 : ZTwo) * 1)
  triangle := fun {_ _ _} _ _ => mul_one (1 : ZTwo)

/-- The two objects are distinct. -/
theorem a_ne_b : TwoObj.a ≠ TwoObj.b := by decide

/-- `TwoObj` is not locally discrete: the generator of `ℤ/2` is a non-identity 2-morphism of
the identity 1-morphism of `a`. -/
theorem exists_twoCell_ne_id : ∃ η : 𝟙 TwoObj.a ⟶ 𝟙 TwoObj.a, η ≠ 𝟙 (𝟙 TwoObj.a) :=
  ⟨((Multiplicative.ofAdd (1 : ZMod 2) : ZTwo) : 𝟙 TwoObj.a ⟶ 𝟙 TwoObj.a), fun h =>
    absurd (congrArg (fun k : ZTwo => Multiplicative.toAdd k) h) (by decide)⟩

/-- Model (Schommer-Pries §2, the sentence defining 2-groupoids after Example 2.4): `TwoObj` is
a 2-groupoid — every hom-category `B(ℤ/2)` is a groupoid and the unique 1-morphism `b ⟶ a`
is a strict inverse of the unique 1-morphism `a ⟶ b`. Two objects, non-identity 2-morphisms. -/
theorem isTwoGroupoid_twoObj : Bicategory.IsTwoGroupoid TwoObj :=
  ⟨fun _ _ => inferInstanceAs (IsGroupoid (SingleObj ZTwo)),
    fun _ => ⟨SingleObj.star ZTwo, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩

/-- A 1-cell: an ordered pair (source, target) of objects. -/
abbrev OneCell : Type := TwoObj × TwoObj

/-- A cell of dimension `≥ 2`: a parallel pair of objects with an element of `ℤ/2`. -/
abbrev HighCell : Type := TwoObj × TwoObj × ZTwo

/-- Helper cells: the objects, the 1-cells, and `HighCell` in every dimension `≥ 2` (each
cell of dimension `≥ 3` is its own identity). -/
def twoObjCell : ℕ → Type
  | 0 => TwoObj
  | 1 => OneCell
  | _ + 2 => HighCell

/-- Sources. -/
def twoObjSrc : (l : ℕ) → twoObjCell (l + 1) → twoObjCell l
  | 0, p => _root_.Prod.fst (β := TwoObj) p
  | 1, x => ((x : HighCell).1, (x : HighCell).2.1)
  | _ + 2, x => x

/-- Targets. -/
def twoObjTgt : (l : ℕ) → twoObjCell (l + 1) → twoObjCell l
  | 0, p => _root_.Prod.snd (α := TwoObj) p
  | 1, x => ((x : HighCell).1, (x : HighCell).2.1)
  | _ + 2, x => x

/-- Identities; the identity 2-cell carries `1 ∈ ℤ/2`. -/
def twoObjId : (l : ℕ) → twoObjCell l → twoObjCell (l + 1)
  | 0, x => ((x, x) : OneCell)
  | 1, p => (((p : OneCell).1, (p : OneCell).2, 1) : HighCell)
  | _ + 2, x => x

/-- Composition; 1-cells compose by taking the outer objects, 2-cells by the product
in `ℤ/2`, higher cells trivially. -/
def twoObjComp : (l : ℕ) → twoObjCell (l + 1) → twoObjCell (l + 1) → twoObjCell (l + 1)
  | 0, f, g => (((f : OneCell).1, (g : OneCell).2) : OneCell)
  | 1, f, g => (((f : HighCell).1, (f : HighCell).2.1, (f : HighCell).2.2 * (g : HighCell).2.2) :
      HighCell)
  | _ + 2, f, _ => f

/-- Model (Schommer-Pries §3.3): the 2-groupoid `TwoObj` as an ∞-category — two 0-cells, a
1-cell between any two of them, `ℤ/2` as the 2-cells of every 1-cell, identity cells above
dimension 2; the unit and associativity laws of 2-cells hold by the group laws of `ℤ/2`. -/
def infinityCategory_twoObj : InfinityCategory.{0} where
  cell := twoObjCell
  src := twoObjSrc
  tgt := twoObjTgt
  src_src l x := by rcases l with _ | _ | l <;> rfl
  tgt_tgt l x := by rcases l with _ | _ | l <;> rfl
  id := twoObjId
  src_id l x := by rcases l with _ | _ | l <;> rfl
  tgt_id l x := by rcases l with _ | _ | l <;> rfl
  comp l f g _ := twoObjComp l f g
  src_comp l f g h := by rcases l with _ | _ | l <;> rfl
  tgt_comp l f g h := by
    rcases l with _ | _ | l
    · rfl
    · exact h
    · exact h
  id_comp l f := by
    rcases l with _ | _ | l
    · exact ⟨⟨(((f : OneCell).1, (f : OneCell).2, 1) : HighCell), rfl, rfl⟩,
        ⟨(((f : OneCell).1, (f : OneCell).2, 1) : HighCell), rfl, rfl⟩⟩
    · have e : twoObjComp 1 (twoObjId 1 (twoObjSrc 1 f)) f = f := by
        change (((f : HighCell).1, (f : HighCell).2.1, 1 * (f : HighCell).2.2) : HighCell) = f
        rw [one_mul]
        exact rfl
      exact ⟨⟨_, rfl, e⟩, ⟨f, rfl, e.symm⟩⟩
    · exact ⟨⟨f, rfl, rfl⟩, ⟨f, rfl, rfl⟩⟩
  comp_id l f := by
    rcases l with _ | _ | l
    · exact ⟨⟨(((f : OneCell).1, (f : OneCell).2, 1) : HighCell), rfl, rfl⟩,
        ⟨(((f : OneCell).1, (f : OneCell).2, 1) : HighCell), rfl, rfl⟩⟩
    · have e : twoObjComp 1 f (twoObjId 1 (twoObjTgt 1 f)) = f := by
        change (((f : HighCell).1, (f : HighCell).2.1, (f : HighCell).2.2 * 1) : HighCell) = f
        rw [mul_one]
        exact rfl
      exact ⟨⟨_, rfl, e⟩, ⟨f, rfl, e.symm⟩⟩
    · exact ⟨⟨f, rfl, rfl⟩, ⟨f, rfl, rfl⟩⟩
  assoc l f g k hfg hgk := by
    rcases l with _ | _ | l
    · exact ⟨⟨(((f : OneCell).1, (k : OneCell).2, 1) : HighCell), rfl, rfl⟩,
        ⟨(((f : OneCell).1, (k : OneCell).2, 1) : HighCell), rfl, rfl⟩⟩
    · have e : twoObjComp 1 (twoObjComp 1 f g) k = twoObjComp 1 f (twoObjComp 1 g k) := by
        change (((f : HighCell).1, (f : HighCell).2.1,
            ((f : HighCell).2.2 * (g : HighCell).2.2) * (k : HighCell).2.2) : HighCell) =
          ((f : HighCell).1, (f : HighCell).2.1,
            (f : HighCell).2.2 * ((g : HighCell).2.2 * (k : HighCell).2.2))
        rw [mul_assoc]
      exact ⟨⟨_, rfl, e⟩, ⟨_, rfl, e.symm⟩⟩
    · exact ⟨⟨f, rfl, rfl⟩, ⟨f, rfl, rfl⟩⟩

/-- The 0-cells of `infinityCategory_twoObj` are the two objects. -/
theorem card_cell_zero_twoObj : Nat.card (infinityCategory_twoObj.cell 0) = 2 := by
  change Nat.card TwoObj = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- A 2-cell of `infinityCategory_twoObj` that is not the identity 2-cell of its
source (the generator of `ℤ/2` on the identity 1-cell of `a`). -/
theorem exists_cell_two_ne_id :
    ∃ c : infinityCategory_twoObj.cell 2,
      c ≠ infinityCategory_twoObj.id 1 (infinityCategory_twoObj.src 1 c) :=
  ⟨((TwoObj.a, TwoObj.a, Multiplicative.ofAdd (1 : ZMod 2)) : HighCell), fun h =>
    absurd (congrArg (fun c : HighCell => Multiplicative.toAdd c.2.2) h) (by decide)⟩

end QT.Witnesses.CategoryTheory.Bicategory.StrictHigher
