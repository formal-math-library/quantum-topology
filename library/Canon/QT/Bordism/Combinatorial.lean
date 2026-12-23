import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Inv


namespace Bordism.Combinatorial

open Finset


structure Components (X : Type) where
  rel : X → X → Bool
  rel_refl : ∀ x, rel x x = true
  rel_symm : ∀ x y, rel x y = rel y x
  rel_trans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true
  genus : X → ℕ
  genus_congr : ∀ x y, rel x y = true → genus x = genus y

def shuffle {P Q R S : Type} : (P ⊕ Q) ⊕ (R ⊕ S) → (P ⊕ R) ⊕ (Q ⊕ S)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr a) => .inr (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr b) => .inr (.inr b)

def shuffleEquiv {P Q R S : Type} : (P ⊕ Q) ⊕ (R ⊕ S) ≃ (P ⊕ R) ⊕ (Q ⊕ S) where
  toFun := shuffle
  invFun := shuffle
  left_inv x := by rcases x with (x | x) | (x | x) <;> rfl
  right_inv x := by rcases x with (x | x) | (x | x) <;> rfl

namespace Components

variable {X Y Z X' Y' : Type}


theorem ext' {s t : Components X} (h₁ : s.rel = t.rel) (h₂ : s.genus = t.genus) : s = t := by
  cases s; cases t; cases h₁; cases h₂; rfl


instance [Fintype X] [DecidableEq X] : DecidableEq (Components X) := fun s t =>
  decidable_of_iff (s.rel = t.rel ∧ s.genus = t.genus)
    ⟨fun h => ext' h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩


private theorem rel_symm' (s : Components X) {x y : X} (h : s.rel x y = true) :
    s.rel y x = true := by
  rw [s.rel_symm]; exact h

private theorem rel_congr_left (s : Components X) {x y : X} (h : s.rel x y = true) (z : X) :
    s.rel x z = s.rel y z := by
  cases hx : s.rel x z <;> cases hy : s.rel y z
  · rfl
  · exact absurd (s.rel_trans x y z h hy) (by simp only [hx, Bool.false_eq_true,
      not_false_eq_true])
  · exact absurd (s.rel_trans y x z (s.rel_symm' h) hx) (by simp only [hy, Bool.false_eq_true,
      not_false_eq_true])
  · rfl

private theorem rel_trans_triple (s : Components X) (x y z : X) :
    (s.rel x y = true → s.rel y z = true → s.rel x z = true) ∧
    (s.rel x y = true → s.rel x z = true → s.rel y z = true) ∧
    (s.rel x z = true → s.rel y z = true → s.rel x y = true) :=
  ⟨s.rel_trans x y z, fun h₁ h₂ => s.rel_trans y x z (s.rel_symm' h₁) h₂,
    fun h₁ h₂ => s.rel_trans x z y h₁ (s.rel_symm' h₂)⟩


def toSetoid (s : Components X) : Setoid X where
  r x y := s.rel x y = true
  iseqv := ⟨s.rel_refl, fun h => s.rel_symm' h, fun h₁ h₂ => s.rel_trans _ _ _ h₁ h₂⟩

def mergeGenus (s : Components X) (a b : X) : ℕ :=
  if s.rel a b = true then s.genus a + 1 else s.genus a + s.genus b

def glueRel (s : Components X) (a b x y : X) : Bool :=
  s.rel x y || ((s.rel x a && s.rel b y) || (s.rel x b && s.rel a y))

def glueGenus (s : Components X) (a b x : X) : ℕ :=
  if (s.rel x a || s.rel x b) = true then s.mergeGenus a b else s.genus x


private theorem glueRel_symm (s : Components X) (a b x y : X) :
    s.glueRel a b x y = s.glueRel a b y x := by
  unfold glueRel
  rw [s.rel_symm x y, s.rel_symm x a, s.rel_symm b y, s.rel_symm x b, s.rel_symm a y]
  cases s.rel y x <;> cases s.rel a x <;> cases s.rel y b <;> cases s.rel b x <;>
    cases s.rel y a <;> rfl

private theorem glueRel_trans (s : Components X) (a b x y z : X) (h₁ : s.glueRel a b x y = true)
    (h₂ : s.glueRel a b y z = true) : s.glueRel a b x z = true := by
  unfold glueRel at *
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h₁ h₂ ⊢
  have T := s.rel_trans
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂,
      h₂'⟩ | ⟨h₂, h₂'⟩
  · exact Or.inl (T _ _ _ h₁ h₂)
  · exact Or.inr (Or.inl ⟨T _ _ _ h₁ h₂, h₂'⟩)
  · exact Or.inr (Or.inr ⟨T _ _ _ h₁ h₂, h₂'⟩)
  · exact Or.inr (Or.inl ⟨h₁, T _ _ _ h₁' h₂⟩)
  · exact Or.inr (Or.inl ⟨h₁, h₂'⟩)
  · exact Or.inl (T _ _ _ h₁ h₂')
  · exact Or.inr (Or.inr ⟨h₁, T _ _ _ h₁' h₂⟩)
  · exact Or.inl (T _ _ _ h₁ h₂')
  · exact Or.inr (Or.inr ⟨h₁, h₂'⟩)

private theorem glueGenus_congr (s : Components X) (a b x y : X) (h : s.glueRel a b x y = true) :
    s.glueGenus a b x = s.glueGenus a b y := by
  unfold glueRel at h
  unfold glueGenus
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [s.rel_congr_left h a, s.rel_congr_left h b]
    split_ifs
    · rfl
    · exact s.genus_congr x y h
  · have hx : (s.rel x a || s.rel x b) = true := by simp only [h₁, Bool.true_or]
    have hy : (s.rel y a || s.rel y b) = true := by simp only [s.rel_symm' h₂, Bool.or_true]
    rw [if_pos hx, if_pos hy]
  · have hx : (s.rel x a || s.rel x b) = true := by simp only [h₁, Bool.or_true]
    have hy : (s.rel y a || s.rel y b) = true := by simp only [s.rel_symm' h₂, Bool.true_or]
    rw [if_pos hx, if_pos hy]


def glue (s : Components X) (a b : X) : Components X where
  rel := s.glueRel a b
  rel_refl x := by simp only [glueRel, s.rel_refl, Bool.true_or]
  rel_symm := s.glueRel_symm a b
  rel_trans := s.glueRel_trans a b
  genus := s.glueGenus a b
  genus_congr := s.glueGenus_congr a b


@[simp] theorem glue_rel (s : Components X) (a b x y : X) :
    (s.glue a b).rel x y = (s.rel x y || ((s.rel x a && s.rel b y) || (s.rel x b && s.rel a y))) :=
  rfl

@[simp] theorem glue_genus (s : Components X) (a b x : X) :
    (s.glue a b).genus x =
      if (s.rel x a || s.rel x b) = true then s.mergeGenus a b else s.genus x :=
  rfl





private theorem rel_glue_of_rel (s : Components X) (a b : X) {x y : X} (h : s.rel x y = true) :
    (s.glue a b).rel x y = true := by simp only [glue_rel, h, Bool.true_or]

private theorem glue_toSetoid (s : Components X) (a b : X) :
    (s.glue a b).toSetoid = s.toSetoid ⊔ Relation.EqvGen.setoid (fun x y => x = a ∧ y = b) := by
  apply le_antisymm
  · intro x y h
    change s.glueRel a b x y = true at h
    have hs : s.toSetoid ≤ s.toSetoid ⊔ Relation.EqvGen.setoid (fun x y => x = a ∧ y = b) :=
      le_sup_left
    have hp : Relation.EqvGen.setoid (fun x y => x = a ∧ y = b) ≤
        s.toSetoid ⊔ Relation.EqvGen.setoid (fun x y => x = a ∧ y = b) := le_sup_right
    have hab : (s.toSetoid ⊔ Relation.EqvGen.setoid (fun x y => x = a ∧ y = b)) a b :=
      hp (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
    unfold glueRel at h
    simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hs h
    · exact Setoid.trans' _ (Setoid.trans' _ (hs h₁) hab) (hs h₂)
    · exact Setoid.trans' _ (Setoid.trans' _ (hs h₁) (Setoid.symm' _ hab)) (hs h₂)
  · apply sup_le
    · intro x y h
      change s.glueRel a b x y = true
      change s.rel x y = true at h
      simp only [glueRel, h, Bool.true_or]
    · apply Setoid.eqvGen_le
      rintro x y ⟨rfl, rfl⟩
      change s.glueRel x y x y = true
      simp only [glueRel, s.rel_refl, Bool.and_self, Bool.true_or, Bool.or_true]

private theorem glue_swap (s : Components X) (a b : X) : s.glue a b = s.glue b a := by
  apply ext'
  · funext x y
    change s.glueRel a b x y = s.glueRel b a x y
    unfold glueRel
    cases s.rel x y <;> cases s.rel x a <;> cases s.rel b y <;> cases s.rel x b <;>
      cases s.rel a y <;> rfl
  · funext x
    change s.glueGenus a b x = s.glueGenus b a x
    unfold glueGenus mergeGenus
    rw [Bool.or_comm (s.rel x a), s.rel_symm b a]
    by_cases hab : s.rel a b = true
    · simp only [Bool.or_eq_true, hab, ↓reduceIte, s.genus_congr a b hab]
    · simp only [Bool.or_eq_true, hab, Bool.false_eq_true, ↓reduceIte, Nat.add_comm]

private theorem glue_glue_genus_self (s : Components X) (a b c d : X) :
    ((s.glue a b).glue c d).genus a = ((s.glue c d).glue a b).genus a := by
  obtain ⟨t1, t2, t3⟩ := s.rel_trans_triple a b c
  obtain ⟨t4, t5, t6⟩ := s.rel_trans_triple a b d
  obtain ⟨t7, t8, t9⟩ := s.rel_trans_triple a c d
  obtain ⟨t10, t11, t12⟩ := s.rel_trans_triple b c d
  have g1 := s.genus_congr a b
  have g2 := s.genus_congr a c
  have g3 := s.genus_congr a d
  have g4 := s.genus_congr b c
  have g5 := s.genus_congr b d
  have g6 := s.genus_congr c d
  simp only [glue_genus, glue_rel, mergeGenus, s.rel_refl, s.rel_symm c a,
    s.rel_symm d a, s.rel_symm c b, s.rel_symm d b]
  cases hab : s.rel a b <;> cases hac : s.rel a c <;> cases had : s.rel a d <;>
    cases hbc : s.rel b c <;> cases hbd : s.rel b d <;> cases hcd : s.rel c d <;>
    simp_all only [Bool.false_eq_true, imp_self, implies_true, IsEmpty.forall_iff, Bool.and_false,
        Bool.and_self, Bool.or_self, ↓reduceIte, Bool.or_false, forall_const, Bool.or_true,
        Bool.and_true, Nat.add_right_cancel_iff] <;> omega

private theorem glue_glue_genus (s : Components X) (a b c d x : X) :
    ((s.glue a b).glue c d).genus x = ((s.glue c d).glue a b).genus x := by
  have L : ∀ {y}, s.rel x y = true → ((s.glue a b).glue c d).rel x y = true :=
    fun h => rel_glue_of_rel _ _ _ (rel_glue_of_rel _ _ _ h)
  have R : ∀ {y}, s.rel x y = true → ((s.glue c d).glue a b).rel x y = true :=
    fun h => rel_glue_of_rel _ _ _ (rel_glue_of_rel _ _ _ h)
  by_cases hxa : s.rel x a = true
  · rw [((s.glue a b).glue c d).genus_congr x a (L hxa),
      ((s.glue c d).glue a b).genus_congr x a (R hxa)]
    exact glue_glue_genus_self s a b c d
  by_cases hxb : s.rel x b = true
  · rw [((s.glue a b).glue c d).genus_congr x b (L hxb),
      ((s.glue c d).glue a b).genus_congr x b (R hxb), glue_swap s a b,
      glue_swap (s.glue c d) a b]
    exact glue_glue_genus_self s b a c d
  by_cases hxc : s.rel x c = true
  · rw [((s.glue a b).glue c d).genus_congr x c (L hxc),
      ((s.glue c d).glue a b).genus_congr x c (R hxc)]
    exact (glue_glue_genus_self s c d a b).symm
  by_cases hxd : s.rel x d = true
  · rw [((s.glue a b).glue c d).genus_congr x d (L hxd),
      ((s.glue c d).glue a b).genus_congr x d (R hxd), glue_swap s c d,
      glue_swap (s.glue a b) c d]
    exact (glue_glue_genus_self s d c a b).symm
  simp only [Bool.not_eq_true] at hxa hxb hxc hxd
  simp only [glue_genus, glue_rel, hxc, hxa, Bool.false_and, hxb, Bool.or_self, hxd,
      Bool.false_eq_true, ↓reduceIte]

private theorem glue_comm (s : Components X) (a b c d : X) :
    (s.glue a b).glue c d = (s.glue c d).glue a b := by
  apply ext'
  · have h : ((s.glue a b).glue c d).toSetoid = ((s.glue c d).glue a b).toSetoid := by
      simp only [glue_toSetoid]
      try exact sup_right_comm _ _ _
    have h' := Setoid.eq_iff_rel_eq.1 h
    funext x y
    exact Bool.eq_iff_iff.2 (Iff.of_eq (congrFun (congrFun h' x) y))
  · funext x
    exact glue_glue_genus s a b c d x


def glueStep (p : X × X) (s : Components X) : Components X := s.glue p.1 p.2

instance : LeftCommutative (glueStep (X := X)) :=
  ⟨fun p q s => glue_comm s q.1 q.2 p.1 p.2⟩

def glueAll (s : Components X) (P : Multiset (X × X)) : Components X :=
  P.foldr glueStep s


private theorem glueAll_zero (s : Components X) : s.glueAll 0 = s := Multiset.foldr_zero _ _

private theorem glueAll_cons (s : Components X) (p : X × X) (P : Multiset (X × X)) :
    s.glueAll (p ::ₘ P) = (s.glueAll P).glue p.1 p.2 := Multiset.foldr_cons _ _ _ _

private theorem glueAll_add (s : Components X) (P Q : Multiset (X × X)) :
    s.glueAll (P + Q) = (s.glueAll Q).glueAll P := Multiset.foldr_add _ _ _ _


def comap (s : Components Y) (j : X → Y) : Components X where
  rel x x' := s.rel (j x) (j x')
  rel_refl x := s.rel_refl (j x)
  rel_symm x x' := s.rel_symm (j x) (j x')
  rel_trans x y z := s.rel_trans (j x) (j y) (j z)
  genus x := s.genus (j x)
  genus_congr x y := s.genus_congr (j x) (j y)

def ker [DecidableEq Y] (ι : X → Y) : Components X where
  rel x x' := ι x == ι x'
  rel_refl x := by simp only [BEq.rfl]
  rel_symm x x' := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  rel_trans x y z h₁ h₂ := by
    simp only [beq_iff_eq] at h₁ h₂ ⊢
    exact h₁.trans h₂
  genus _ := 0
  genus_congr _ _ _ := rfl

def sumRel (r : X → X → Bool) (r' : Y → Y → Bool) : X ⊕ Y → X ⊕ Y → Bool
  | .inl x, .inl x' => r x x'
  | .inr y, .inr y' => r' y y'
  | .inl _, .inr _ => false
  | .inr _, .inl _ => false

def sum (s : Components X) (t : Components Y) : Components (X ⊕ Y) where
  rel := sumRel s.rel t.rel
  rel_refl x := by cases x <;> simp only [sumRel, rel_refl]
  rel_symm x y := by
    cases x <;> cases y <;> first | rfl | exact s.rel_symm _ _ | exact t.rel_symm _ _
  rel_trans x y z h₁ h₂ := by
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp only [sumRel, Bool.false_eq_true] at h₁ h₂ ⊢ <;>
      first | exact s.rel_trans _ _ _ h₁ h₂ | exact t.rel_trans _ _ _ h₁ h₂
  genus := Sum.elim s.genus t.genus
  genus_congr x y h := by
    rcases x with x | x <;> rcases y with y | y <;> simp only [sumRel, Bool.false_eq_true] at h <;>
      first | exact s.genus_congr _ _ h | exact t.genus_congr _ _ h


@[simp] theorem comap_rel (s : Components Y) (j : X → Y) (x x' : X) :
    (s.comap j).rel x x' = s.rel (j x) (j x') := rfl

@[simp] theorem comap_genus (s : Components Y) (j : X → Y) (x : X) :
    (s.comap j).genus x = s.genus (j x) := rfl

@[simp] theorem ker_rel [DecidableEq Y] (ι : X → Y) (x x' : X) :
    (ker ι).rel x x' = (ι x == ι x') := rfl

@[simp] theorem ker_genus [DecidableEq Y] (ι : X → Y) (x : X) : (ker ι).genus x = 0 := rfl

@[simp] theorem sum_rel_inl_inl (s : Components X) (t : Components Y) (x x' : X) :
    (s.sum t).rel (.inl x) (.inl x') = s.rel x x' := rfl

@[simp] theorem sum_rel_inr_inr (s : Components X) (t : Components Y) (y y' : Y) :
    (s.sum t).rel (.inr y) (.inr y') = t.rel y y' := rfl

@[simp] theorem sum_rel_inl_inr (s : Components X) (t : Components Y) (x : X) (y : Y) :
    (s.sum t).rel (.inl x) (.inr y) = false := rfl

@[simp] theorem sum_rel_inr_inl (s : Components X) (t : Components Y) (y : Y) (x : X) :
    (s.sum t).rel (.inr y) (.inl x) = false := rfl

@[simp] theorem sum_genus_inl (s : Components X) (t : Components Y) (x : X) :
    (s.sum t).genus (.inl x) = s.genus x := rfl

@[simp] theorem sum_genus_inr (s : Components X) (t : Components Y) (y : Y) :
    (s.sum t).genus (.inr y) = t.genus y := rfl





private theorem comap_comap (s : Components Z) (j : Y → Z) (k : X → Y) :
    (s.comap j).comap k = s.comap (j ∘ k) := rfl

private theorem glue_comap (s : Components Y) (j : X → Y) (a b : X) :
    (s.comap j).glue a b = (s.glue (j a) (j b)).comap j := rfl

private theorem glueAll_comap (s : Components Y) (j : X → Y) (P : Multiset (X × X)) :
    (s.comap j).glueAll P = (s.glueAll (P.map (Prod.map j j))).comap j := by
  induction P using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, glueAll_zero, glueAll_zero]
  | cons p P ih =>
    rw [glueAll_cons, ih, Multiset.map_cons, glueAll_cons, glue_comap]
    rfl

private theorem glue_sum_inl (s : Components X) (t : Components Y) (a b : X) :
    (s.sum t).glue (.inl a) (.inl b) = (s.glue a b).sum t := by
  apply ext'
  · funext x y
    rcases x with x | x <;> rcases y with y | y <;> simp only [glue_rel, sum_rel_inl_inl,
        sum_rel_inl_inr, Bool.and_false, Bool.or_self, sum_rel_inr_inl, Bool.false_and,
        sum_rel_inr_inr, Bool.and_self, Bool.or_false]
  · funext x
    rcases x with x | x <;> rfl

private theorem glue_sum_inr (s : Components X) (t : Components Y) (a b : Y) :
    (s.sum t).glue (.inr a) (.inr b) = s.sum (t.glue a b) := by
  apply ext'
  · funext x y
    rcases x with x | x <;> rcases y with y | y <;> simp only [glue_rel, sum_rel_inl_inl,
        sum_rel_inl_inr, sum_rel_inr_inl, Bool.and_self, Bool.or_self, Bool.or_false,
        sum_rel_inr_inr, Bool.false_and, Bool.and_false]
  · funext x
    rcases x with x | x <;> rfl

private theorem glueAll_sum_inl (s : Components X) (t : Components Y) (P : Multiset (X × X)) :
    (s.sum t).glueAll (P.map (Prod.map Sum.inl Sum.inl)) = (s.glueAll P).sum t := by
  induction P using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, glueAll_zero, glueAll_zero]
  | cons p P ih =>
    rw [Multiset.map_cons, glueAll_cons, ih, glueAll_cons]
    exact glue_sum_inl _ _ _ _

private theorem glueAll_sum_inr (s : Components X) (t : Components Y) (P : Multiset (Y × Y)) :
    (s.sum t).glueAll (P.map (Prod.map Sum.inr Sum.inr)) = s.sum (t.glueAll P) := by
  induction P using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, glueAll_zero, glueAll_zero]
  | cons p P ih =>
    rw [Multiset.map_cons, glueAll_cons, ih, glueAll_cons]
    exact glue_sum_inr _ _ _ _

private theorem comap_sum (s : Components X) (t : Components Y) (j : X' → X) (k : Y' → Y) :
    (s.comap j).sum (t.comap k) = (s.sum t).comap (Sum.map j k) := by
  apply ext'
  · funext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
  · funext x; rcases x with x | x <;> rfl

private theorem sum_assoc' (s : Components X) (t : Components Y) (u : Components Z) :
    s.sum (t.sum u) = ((s.sum t).sum u).comap (Equiv.sumAssoc X Y Z).symm := by
  apply ext'
  · funext x y; rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
  · funext x; rcases x with x | x | x <;> rfl

private theorem sum_comap_inl (s : Components X) (t : Components Y) :
    (s.sum t).comap Sum.inl = s := rfl

private theorem sum_comap_inr (s : Components X) (t : Components Y) :
    (s.sum t).comap Sum.inr = t := rfl

private theorem glue_cyl [DecidableEq X] (t : Components X) (p p' q : X)
    (hcls : ∀ z, t.rel p z = true ↔ z = p ∨ z = p') (hg : t.genus p = 0)
    (hq : t.rel p q = false) :
    t.glue p q = t.comap (fun z => if z = p ∨ z = p' then q else z) := by
  have hp : ∀ z, t.rel z p = true ↔ z = p ∨ z = p' := fun z => by
    rw [t.rel_symm]; exact hcls z
  have hzq : ∀ z, (z = p ∨ z = p') → t.rel z q = false := fun z hz => by
    rw [t.rel_congr_left ((hp z).2 hz)]; exact hq
  apply ext'
  · funext x y
    simp only [glue_rel, comap_rel]
    by_cases hx : x = p ∨ x = p' <;> by_cases hy : y = p ∨ y = p'
    · have hxy : t.rel x y = true := t.rel_trans x p y ((hp x).2 hx) ((hcls y).2 hy)
      simp only [hxy, Bool.true_or, hx, ↓reduceIte, hy, t.rel_refl]
    · have h1 : t.rel x y = false := Bool.eq_false_iff.2 fun h =>
        hy ((hcls y).1 (t.rel_trans p x y ((hcls x).2 hx) h))
      have h2 : t.rel x p = true := (hp x).2 hx
      have h3 : t.rel x q = false := hzq x hx
      simp only [h1, h2, Bool.true_and, h3, Bool.false_and, Bool.or_false, Bool.false_or, hx,
          ↓reduceIte, hy]
    · have h1 : t.rel x y = false := Bool.eq_false_iff.2 fun h =>
        hx ((hp x).1 (t.rel_trans x y p h ((hp y).2 hy)))
      have h2 : t.rel x p = false := Bool.eq_false_iff.2 fun h => hx ((hp x).1 h)
      have h3 : t.rel p y = true := (hcls y).2 hy
      simp only [h1, h2, Bool.false_and, h3, Bool.and_true, Bool.false_or, hx, ↓reduceIte, hy]
    · have h2 : t.rel x p = false := Bool.eq_false_iff.2 fun h => hx ((hp x).1 h)
      have h3 : t.rel p y = false := Bool.eq_false_iff.2 fun h => hy ((hcls y).1 h)
      simp only [h2, Bool.false_and, h3, Bool.and_false, Bool.or_self, Bool.or_false, hx,
          ↓reduceIte, hy]
  · funext x
    simp only [glue_genus, comap_genus, mergeGenus, hq]
    by_cases hx : x = p ∨ x = p'
    · have h2 : t.rel x p = true := (hp x).2 hx
      simp only [h2, Bool.true_or, ↓reduceIte, Bool.false_eq_true, hg, zero_add, hx]
    · have h2 : t.rel x p = false := Bool.eq_false_iff.2 fun h => hx ((hp x).1 h)
      by_cases h3 : t.rel x q = true
      · simp only [h2, h3, Bool.or_true, ↓reduceIte, Bool.false_eq_true, hg, zero_add, hx,
          t.genus_congr x q h3]
      · simp only [h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hx]

private theorem sum_sum_sum {W W' : Type} (s : Components X) (s' : Components X') (t : Components W)
    (t' : Components W') :
    (s.sum s').sum (t.sum t') = ((s.sum t).sum (s'.sum t')).comap shuffle := by
  apply ext'
  · funext x y; rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> rfl
  · funext x; rcases x with (x | x) | (x | x) <;> rfl


def full (g : ℕ) : Components X where
  rel _ _ := true
  rel_refl _ := rfl
  rel_symm _ _ := rfl
  rel_trans _ _ _ _ _ := rfl
  genus _ := g
  genus_congr _ _ _ := rfl

section Closed

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def cls (s : Components X) (x : X) : Finset X := univ.filter fun y => s.rel x y = true

def Avoids (s : Components X) (O : X → Bool) (x : X) : Prop :=
  ∀ y, s.rel x y = true → O y = false

instance (s : Components X) (O : X → Bool) : DecidablePred (s.Avoids O) :=
  fun x => inferInstanceAs (Decidable (∀ y, s.rel x y = true → O y = false))

def closedOf (s : Components X) (O : X → Bool) : Multiset ℕ :=
  ∑ K ∈ (univ.filter (s.Avoids O)).image s.cls, {K.sup s.genus}


omit [DecidableEq X] in
private theorem mem_cls (s : Components X) {x y : X} : y ∈ s.cls x ↔ s.rel x y = true := by
  simp only [cls, mem_filter, mem_univ, true_and]

omit [DecidableEq X] in
private theorem cls_eq_of_rel (s : Components X) {x y : X} (h : s.rel x y = true) :
    s.cls x = s.cls y := by
  ext z; simp only [mem_cls, s.rel_congr_left h]

omit [DecidableEq X] in
private theorem sup_cls (s : Components X) (x : X) : (s.cls x).sup s.genus = s.genus x := by
  apply le_antisymm
  · exact Finset.sup_le fun y hy => le_of_eq (s.genus_congr x y ((s.mem_cls).1 hy)).symm
  · exact Finset.le_sup ((s.mem_cls).2 (s.rel_refl x))

private theorem closedOf_congr (s t : Components X) (O O' : X → Bool)
    (hA : ∀ x, t.Avoids O' x ↔ s.Avoids O x)
    (hr : ∀ x, s.Avoids O x → ∀ y, t.rel x y = s.rel x y)
    (hg : ∀ x, s.Avoids O x → t.genus x = s.genus x) : t.closedOf O' = s.closedOf O := by
  unfold closedOf
  have hF : univ.filter (t.Avoids O') = univ.filter (s.Avoids O) :=
    Finset.filter_congr (fun x _ => hA x)
  have hC : ∀ x ∈ univ.filter (s.Avoids O), t.cls x = s.cls x := by
    intro x hx; ext y; simp only [mem_cls, hr x (Finset.mem_filter.1 hx).2 y]
  rw [hF, Finset.image_congr (fun x hx => hC x hx)]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hK
  rw [← hC x hx, t.sup_cls, hC x hx, s.sup_cls, hg x (Finset.mem_filter.1 hx).2]

private theorem closedOf_glue (s : Components X) (O : X → Bool) {a b : X} (ha : O a = true)
    (hb : O b = true) : (s.glue a b).closedOf O = s.closedOf O := by
  have key : ∀ x, s.Avoids O x → s.rel x a = false ∧ s.rel x b = false := fun x hx =>
    ⟨Bool.eq_false_iff.2 fun h => by simp only [hx a h, Bool.false_eq_true] at ha,
      Bool.eq_false_iff.2 fun h => by simp only [hx b h, Bool.false_eq_true] at hb⟩
  apply closedOf_congr
  · intro x
    constructor
    · intro h y hy; exact h y (rel_glue_of_rel s a b hy)
    · intro h y hy
      obtain ⟨h1, h2⟩ := key x h
      simp only [glue_rel, h1, h2, Bool.false_and, Bool.or_false] at hy
      exact h y hy
  · intro x hx y
    obtain ⟨h1, h2⟩ := key x hx
    simp only [glue_rel, h1, Bool.false_and, h2, Bool.or_self, Bool.or_false]
  · intro x hx
    obtain ⟨h1, h2⟩ := key x hx
    simp only [glue_genus, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem closedOf_glueAll (s : Components X) (O : X → Bool) (P : Multiset (X × X))
    (hP : ∀ p ∈ P, O p.1 = true ∧ O p.2 = true) :
        (s.glueAll P).closedOf O = s.closedOf O := by
  induction P using Multiset.induction_on with
  | empty => rw [glueAll_zero]
  | cons p P ih =>
    rw [glueAll_cons, closedOf_glue _ _ (hP p (by simp only [Multiset.mem_cons,
        true_or])).1 (hP p (by simp only [Multiset.mem_cons, true_or])).2,
      ih (fun q hq => hP q (Multiset.mem_cons_of_mem hq))]

private theorem closedOf_eq_zero (s : Components X) (O : X → Bool)
    (h : ∀ x, ∃ y, s.rel x y = true ∧ O y = true) : s.closedOf O = 0 := by
  unfold closedOf
  have : univ.filter (s.Avoids O) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨y, hy, hO⟩ := h x
    simp only [hx y hy, Bool.false_eq_true] at hO
  rw [this, Finset.image_empty, Finset.sum_empty]

private theorem closedOf_split (s : Components X) (j : Y → X) (R : X → Bool)
    (hR : ∀ x, R x = true ↔ ∃ y, j y = x) (O : X → Bool)
    (hO : ∀ x z, R x = true → s.rel x z = true → O z = true → R z = true) :
    s.closedOf O = s.closedOf (fun x => O x || R x) + (s.comap j).closedOf (O ∘ j) := by
  set O₂ : X → Bool := fun x => O x || R x with hO₂
  have sub : ∀ x, s.Avoids O₂ x → s.Avoids O x := fun x h y hy => by
    have := h y hy
    simp only [O₂, Bool.or_eq_false_iff] at this
    exact this.1
  have meet : ∀ x, s.Avoids O x → ¬ s.Avoids O₂ x → ∃ y, s.rel x (j y) = true := by
    intro x h h'
    simp only [Avoids, not_forall] at h'
    obtain ⟨z, hz, hz'⟩ := h'
    have hOz : O z = false := h z hz
    have hRz : R z = true := by simpa only [O₂, hOz, Bool.false_or, Bool.not_eq_false] using hz'
    obtain ⟨y, rfl⟩ := (hR z).1 hRz
    exact ⟨y, hz⟩
  have f1 : ∀ x y, s.rel x (j y) = true →
      (univ.filter fun y' => j y' ∈ s.cls x) = (s.comap j).cls y := by
    intro x y hxy
    ext y'
    simp only [mem_cls, s.rel_congr_left hxy, mem_filter, mem_univ, true_and, comap_rel]
  have f2 : ∀ y, (univ.filter fun x => ∃ y' ∈ (s.comap j).cls y, s.rel (j y') x = true) =
      s.cls (j y) := by
    intro y
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, comap_rel]
    constructor
    · rintro ⟨y', h1, h2⟩; exact s.rel_trans _ _ _ h1 h2
    · intro h; exact ⟨y, s.rel_refl _, h⟩
  have avoidY : ∀ y, (s.comap j).Avoids (O ∘ j) y → s.Avoids O (j y) := by
    intro y hy z hz
    cases hOz : O z
    · rfl
    · obtain ⟨y', rfl⟩ := (hR z).1 (hO (j y) z ((hR _).2 ⟨y, rfl⟩) hz hOz)
      have := hy y' hz
      simp only [Function.comp_apply, hOz, Bool.true_eq_false] at this
  let F₁ := univ.filter (s.Avoids O₂)
  let F₂ := (univ.filter (s.Avoids O)).filter (fun x => ¬ s.Avoids O₂ x)
  have hF : univ.filter (s.Avoids O) = F₁ ∪ F₂ := by
    ext x
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases h' : s.Avoids O₂ x
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | ⟨h, _⟩)
      · exact sub x h
      · exact h
  unfold closedOf
  rw [hF, Finset.image_union, Finset.sum_union]
  · congr 1
    apply Finset.sum_nbij' (fun K => univ.filter fun y => j y ∈ K)
      (fun L => univ.filter fun x => ∃ y ∈ L, s.rel (j y) x = true)
    · intro K hK
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hK
      simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨y, hy⟩ := meet x hx.1 hx.2
      rw [f1 x y hy]
      refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro y' hy'
      exact hx.1 (j y') (s.rel_trans _ _ _ hy hy')
    · intro L hL
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hL
      rw [f2 y]
      refine Finset.mem_image.2 ⟨j y, ?_, rfl⟩
      simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨avoidY y (Finset.mem_filter.1 hy).2, fun h => ?_⟩
      have := h (j y) (s.rel_refl _)
      simp only [(hR _).2 ⟨y, rfl⟩, Bool.or_true, Bool.true_eq_false, O₂] at this
    · intro K hK
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hK
      simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨y, hy⟩ := meet x hx.1 hx.2
      rw [f1 x y hy, f2 y]
      exact (s.cls_eq_of_rel hy).symm
    · intro L hL
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hL
      rw [f2 y]
      exact f1 (j y) y (s.rel_refl _)
    · intro K hK
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hK
      simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨y, hy⟩ := meet x hx.1 hx.2
      rw [f1 x y hy, s.sup_cls, (s.comap j).sup_cls, comap_genus, s.genus_congr _ _ hy]
  · rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hK₁
    obtain ⟨x₂, hx₂, hx⟩ := Finset.mem_image.1 hK₂
    simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h12 : s.rel x₁ x₂ = true := by
      have : x₂ ∈ s.cls x₂ := (s.mem_cls).2 (s.rel_refl _)
      rw [hx] at this
      exact (s.mem_cls).1 this
    exact hx₂.2 (fun y hy => hx₁ y (s.rel_trans _ _ _ h12 hy))

private theorem closedOf_comap_equiv (s : Components X) (e : Y ≃ X) (O : X → Bool) :
    (s.comap e).closedOf (O ∘ e) = s.closedOf O := by
  rw [s.closedOf_split e (fun _ => true) (fun x => ⟨fun _ => ⟨e.symm x,
      by simp only [Equiv.apply_symm_apply]⟩, fun _ => rfl⟩) O
    (fun _ _ _ _ _ => rfl), closedOf_eq_zero s _ (fun x => ⟨x, s.rel_refl x,
        by simp only [Bool.or_true]⟩), zero_add]

private theorem closedOf_sum (s : Components X) (t : Components Y) (O : X → Bool)
    (O' : Y → Bool) :
    (s.sum t).closedOf (Sum.elim O O') = s.closedOf O + t.closedOf O' := by
  rw [(s.sum t).closedOf_split Sum.inl (fun x => x.isLeft)
      (by intro x; cases x <;> simp only [Sum.isLeft_inl, Sum.inl.injEq, exists_eq, Sum.isLeft_inr,
          Bool.false_eq_true, reduceCtorEq, exists_false])
      (Sum.elim O O') (by rintro (x | x) (z | z) hx hz _ <;> simp_all only [Sum.isLeft_inl,
          sum_rel_inl_inl, Sum.elim_inl, sum_rel_inl_inr, Bool.false_eq_true, Sum.isLeft_inr]),
    (s.sum t).closedOf_split Sum.inr (fun x => x.isRight)
        (by intro x; cases x <;> simp only [Sum.isRight_inl, Bool.false_eq_true, reduceCtorEq,
            exists_false, Sum.isRight_inr, Sum.inr.injEq, exists_eq])
      (fun x => Sum.elim O O' x || x.isLeft)
          (by rintro (x | x) (z | z) hx hz _ <;> simp_all only [Sum.isRight_inl, Bool.false_eq_true,
              Sum.isRight_inr, sum_rel_inr_inl, sum_rel_inr_inr, Sum.elim_inr, Sum.isLeft_inr,
              Bool.or_false]),
    closedOf_eq_zero _ _ (fun x => ⟨x, (s.sum t).rel_refl x,
        by cases x <;> simp only [Sum.elim_inl, Sum.isLeft_inl, Bool.or_true, Sum.isRight_inl,
            Bool.or_false, Sum.elim_inr, Sum.isLeft_inr, Sum.isRight_inr]⟩), zero_add,
    sum_comap_inl, sum_comap_inr, add_comm]
  have h : (fun x => Sum.elim O O' x || x.isLeft) ∘ Sum.inr = O' := by
    funext y; simp only [Function.comp_apply, Sum.elim_inr, Sum.isLeft_inr, Bool.or_false]
  rw [h]
  rfl


end Closed

end Components

structure NormalForm (A B : Type) where
  part : Components (A ⊕ B)
  closed : Multiset ℕ

namespace NormalForm

open Components

variable {A B C D A' B' C' : Type}


theorem ext' {f g : NormalForm A B} (h₁ : f.part = g.part) (h₂ : f.closed = g.closed) :
    f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl


instance [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] : DecidableEq (NormalForm A B) :=
  fun f g => decidable_of_iff (f.part = g.part ∧ f.closed = g.closed)
    ⟨fun h => ext' h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

def outer : A ⊕ C → (A ⊕ B) ⊕ (B ⊕ C) :=
  Sum.elim (fun a => .inl (.inl a)) (fun c => .inr (.inr c))

def isOuter : (A ⊕ B) ⊕ (B ⊕ C) → Bool
  | .inl (.inl _) => true
  | .inl (.inr _) => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

def midPairs (A B C : Type) [Fintype B] :
    Multiset (((A ⊕ B) ⊕ (B ⊕ C)) × ((A ⊕ B) ⊕ (B ⊕ C))) :=
  (univ : Finset B).val.map fun b => (.inl (.inr b), .inr (.inl b))

def glued [Fintype B] (f : NormalForm A B) (g : NormalForm B C) :
    Components ((A ⊕ B) ⊕ (B ⊕ C)) :=
  (f.part.sum g.part).glueAll (midPairs A B C)

def comp [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (f : NormalForm A B) (g : NormalForm B C) : NormalForm A C where
  part := (glued f g).comap outer
  closed := f.closed + g.closed + (glued f g).closedOf isOuter

def ofEquiv [DecidableEq A] (e : A ≃ B) : NormalForm A B := ⟨ker (Sum.elim id e.symm), 0⟩

def tensor (f : NormalForm A B) (g : NormalForm A' B') : NormalForm (A ⊕ A') (B ⊕ B') :=
  ⟨(f.part.sum g.part).comap shuffle, f.closed + g.closed⟩

def map (e₁ : A ≃ A') (e₂ : B ≃ B') (f : NormalForm A B) : NormalForm A' B' :=
  ⟨f.part.comap (Sum.map e₁.symm e₂.symm), f.closed⟩


private theorem range_iff {X Y : Type} (j : Y → X) (k : X → Option Y) (h₁ : ∀ y,
    k (j y) = some y)
    (h₂ : ∀ x y, k x = some y → j y = x) (x : X) :
        (k x).isSome = true ↔ ∃ y, j y = x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact ⟨y, h₂ x y hy⟩
  · rintro ⟨y, rfl⟩
    simp only [h₁, Option.isSome_some]


def pairsB (A B C D : Type) [Fintype B] :
    Multiset ((((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D)) ×
      (((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D))) :=
  (midPairs A B C).map (Prod.map Sum.inl Sum.inl)

def pairsC (A B C D : Type) [Fintype C] :
    Multiset ((((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D)) ×
      (((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D))) :=
  (univ : Finset C).val.map fun c => (.inl (.inr (.inr c)), .inr (.inl c))

def assocL : (A ⊕ C) ⊕ (C ⊕ D) → ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) := Sum.map outer id

def assocR : (A ⊕ B) ⊕ (B ⊕ D) → ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) :=
  (Equiv.sumAssoc _ _ _).symm ∘ Sum.map id outer

def assocLInv : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) → Option ((A ⊕ C) ⊕ (C ⊕ D))
  | .inl (.inl (.inl a)) => some (.inl (.inl a))
  | .inl (.inl (.inr _)) => none
  | .inl (.inr (.inl _)) => none
  | .inl (.inr (.inr c)) => some (.inl (.inr c))
  | .inr z => some (.inr z)

def assocRInv : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) → Option ((A ⊕ B) ⊕ (B ⊕ D))
  | .inl (.inl z) => some (.inl z)
  | .inl (.inr (.inl b)) => some (.inr (.inl b))
  | .inl (.inr (.inr _)) => none
  | .inr (.inl _) => none
  | .inr (.inr d) => some (.inr (.inr d))

def isOuter3 : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) → Bool
  | .inl (.inl (.inl _)) => true
  | .inl (.inl (.inr _)) => false
  | .inl (.inr (.inl _)) => false
  | .inl (.inr (.inr _)) => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true


private theorem sum_glued_right [Fintype C] (f : NormalForm A B) (g : NormalForm B C)
    (h : NormalForm C D) :
    f.part.sum (glued g h) =
      (((f.part.sum g.part).sum h.part).glueAll (pairsC A B C D)).comap
        (Equiv.sumAssoc _ _ _).symm := by
  unfold glued
  rw [← glueAll_sum_inr, sum_assoc', glueAll_comap]
  congr 2
  simp only [midPairs, pairsC, Multiset.map_map]
  rfl

private theorem glued_comp_left [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (f : NormalForm A B)
    (g : NormalForm B C) (h : NormalForm C D) :
    glued (comp f g) h =
      (((f.part.sum g.part).sum h.part).glueAll (pairsB A B C D + pairsC A B C D)).comap
        assocL := by
  show (((glued f g).comap outer).sum h.part).glueAll (midPairs A C D) = _
  rw [show ((glued f g).comap outer).sum h.part = ((glued f g).sum h.part).comap (Sum.map outer id)
    from comap_sum _ _ _ _, glueAll_comap]
  have hP : (midPairs A C D).map (Prod.map (Sum.map (outer (B := B)) id) (Sum.map outer id)) =
      pairsC A B C D := by
    simp only [midPairs, pairsC, Multiset.map_map]; rfl
  rw [hP]
  unfold glued
  rw [← glueAll_sum_inl, ← glueAll_add, add_comm]
  rfl

private theorem glued_comp_right [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] (f : NormalForm A B)
    (g : NormalForm B C) (h : NormalForm C D) :
    glued f (comp g h) =
      (((f.part.sum g.part).sum h.part).glueAll (pairsB A B C D + pairsC A B C D)).comap
        assocR := by
  show (f.part.sum ((glued g h).comap outer)).glueAll (midPairs A B D) = _
  rw [show f.part.sum ((glued g h).comap outer) = (f.part.sum (glued g h)).comap (Sum.map id outer)
    from comap_sum _ _ _ _, sum_glued_right, comap_comap, glueAll_comap]
  have hP : (midPairs A B D).map (Prod.map (((Equiv.sumAssoc _ _ _).symm ∘ Sum.map id
      (outer (B := C)))) (((Equiv.sumAssoc _ _ _).symm ∘ Sum.map id outer))) =
      pairsB A B C D := by
    simp only [midPairs, pairsB, Multiset.map_map]; rfl
  rw [hP, ← glueAll_add]
  rfl


section Relabel


private theorem map_refl (f : NormalForm A B) : map (Equiv.refl A) (Equiv.refl B) f = f := by
  refine ext' ?_ rfl
  apply Components.ext'
  · funext x y; rcases x with a | b <;> rcases y with a' | b' <;> rfl
  · funext x; rcases x with a | b <;> rfl

private theorem map_map {A₂ B₂ : Type} (e₁ : A ≃ A') (e₂ : B ≃ B') (e₁' : A' ≃ A₂)
    (e₂' : B' ≃ B₂)
    (f : NormalForm A B) : map e₁' e₂' (map e₁ e₂ f) = map (e₁.trans e₁')
        (e₂.trans e₂') f := by
  refine ext' ?_ rfl
  apply Components.ext'
  · funext x y; rcases x with a | b <;> rcases y with a' | b' <;> rfl
  · funext x; rcases x with a | b <;> rfl

private theorem map_ofEquiv [DecidableEq A] [DecidableEq A'] (e₁ : A ≃ A') (e₂ : B ≃ B')
    (e : A ≃ B) :
    map e₁ e₂ (ofEquiv e) = ofEquiv (e₁.symm.trans (e.trans e₂)) := by
  refine ext' ?_ rfl
  apply Components.ext'
  · funext x y
    apply Bool.eq_iff_iff.2
    rcases x with a | b <;> rcases y with a' | b' <;>
      simp only [map, ofEquiv, comap_rel, Sum.map_inl, ker_rel, Sum.elim_inl, id_eq, beq_iff_eq,
          EmbeddingLike.apply_eq_iff_eq, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans,
          Sum.map_inr, Sum.elim_inr, ← Equiv.eq_symm_apply, Function.comp_apply]
  · rfl

private theorem tensor_ofEquiv [DecidableEq A] [DecidableEq A'] (e : A ≃ B) (e' : A' ≃ B') :
    tensor (ofEquiv e) (ofEquiv e') = ofEquiv (Equiv.sumCongr e e') := by
  refine ext' ?_ (by simp only [tensor, ofEquiv, Multiset.add_zero, Equiv.sumCongr_symm])
  apply Components.ext'
  · funext x y
    apply Bool.eq_iff_iff.2
    rcases x with (a | a) | (b | b) <;> rcases y with (c | c) | (d | d) <;>
      simp only [tensor, ofEquiv, Multiset.add_zero, comap_rel, shuffle, sum_rel_inl_inl, ker_rel,
          Sum.elim_inl, id_eq, beq_iff_eq, Equiv.sumCongr_symm, Sum.inl.injEq, sum_rel_inl_inr,
          Bool.false_eq_true, reduceCtorEq, Sum.elim_inr, Equiv.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, sum_rel_inr_inl, sum_rel_inr_inr, Sum.inr.injEq,
          EmbeddingLike.apply_eq_iff_eq]
  · funext x; rcases x with (a | a) | (b | b) <;> rfl

private theorem tensor_assoc {A₂ B₂ : Type} (f : NormalForm A B) (g : NormalForm A' B')
    (h : NormalForm A₂ B₂) :
    tensor (tensor f g) h =
      map (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (tensor f (tensor g h)) := by
  refine ext' ?_ (add_assoc _ _ _)
  apply Components.ext'
  · funext x y
    rcases x with ((a | a) | a) | ((b | b) | b) <;>
      rcases y with ((c | c) | c) | ((d | d) | d) <;> rfl
  · funext x; rcases x with ((a | a) | a) | ((b | b) | b) <;> rfl

private theorem tensor_comm (f : NormalForm A B) (g : NormalForm A' B') :
    tensor g f = map (Equiv.sumComm _ _) (Equiv.sumComm _ _) (tensor f g) := by
  refine ext' ?_ (add_comm _ _)
  apply Components.ext'
  · funext x y; rcases x with (a | a) | (b | b) <;> rcases y with (c | c) | (d | d) <;> rfl
  · funext x; rcases x with (a | a) | (b | b) <;> rfl

private theorem tensor_ofEquiv_empty {E F : Type} [IsEmpty E] [IsEmpty F] [DecidableEq E]
    (e : E ≃ F)
    (f : NormalForm A B) :
    tensor f (ofEquiv e) = map (Equiv.sumEmpty A E).symm (Equiv.sumEmpty B F).symm f := by
  refine ext' ?_ (by simp only [tensor, ofEquiv, Multiset.add_zero, map, Equiv.symm_symm])
  apply Components.ext'
  · funext x y
    rcases x with (a | x) | (b | x) <;> try exact isEmptyElim x
    all_goals rcases y with (c | y) | (d | y) <;> first | exact isEmptyElim y | rfl
  · funext x; rcases x with (a | x) | (b | x) <;> first | exact isEmptyElim x | rfl

private theorem ofEquiv_empty_tensor {E F : Type} [IsEmpty E] [IsEmpty F] [DecidableEq E]
    (e : E ≃ F)
    (f : NormalForm A B) :
    tensor (ofEquiv e) f = map (Equiv.emptySum E A).symm (Equiv.emptySum F B).symm f := by
  refine ext' ?_ (by simp only [tensor, ofEquiv, Multiset.zero_add, map, Equiv.symm_symm])
  apply Components.ext'
  · funext x y
    rcases x with (x | a) | (x | b) <;> try exact isEmptyElim x
    all_goals rcases y with (y | c) | (y | d) <;> first | exact isEmptyElim y | rfl
  · funext x; rcases x with (x | a) | (x | b) <;> first | exact isEmptyElim x | rfl


end Relabel

section Laws

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D]


private theorem closed_left (f : NormalForm A B) (g : NormalForm B C) (h : NormalForm C D) :
    (glued f g).closedOf isOuter + (glued (comp f g) h).closedOf isOuter =
      (((f.part.sum g.part).sum h.part).glueAll (pairsB A B C D + pairsC A B C D)).closedOf
        isOuter3 := by
  have hj := range_iff (assocL (A := A) (B := B) (C := C) (D := D)) assocLInv
    (by rintro ((a | c) | (c | d)) <;> rfl)
    (by rintro ((((a | b) | (b | c))) | (c | d)) y hy <;> cases hy <;> rfl)
  rw [Components.closedOf_split _ assocL _ hj isOuter3
    (by rintro x ((((a | b) | (b | c))) | (c | d)) _ _ hz <;> first | rfl | cases hz),
    ← glued_comp_left]
  have e1 : (isOuter3 : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) → Bool) ∘ assocL =
      (isOuter : (A ⊕ C) ⊕ (C ⊕ D) → Bool) := by
    funext x; rcases x with (a | c) | (c | d) <;> rfl
  rw [e1]
  congr 1
  rw [add_comm (pairsB A B C D), glueAll_add, closedOf_glueAll _ _ _ (by
    intro p hp
    simp only [pairsC, Multiset.mem_map] at hp
    obtain ⟨c, _, rfl⟩ := hp
    exact ⟨rfl, rfl⟩)]
  unfold pairsB
  rw [glueAll_sum_inl]
  have e2 :
      (fun x : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) => isOuter3 x || (assocLInv x).isSome) =
      Sum.elim (isOuter : (A ⊕ B) ⊕ (B ⊕ C) → Bool) (fun _ => true) := by
    funext x; rcases x with (((a | b) | (b | c))) | (c | d) <;> rfl
  rw [e2, closedOf_sum, closedOf_eq_zero h.part (fun _ => true) (fun x => ⟨x, h.part.rel_refl x,
      rfl⟩),
    add_zero]
  rfl

private theorem closed_right (f : NormalForm A B) (g : NormalForm B C) (h : NormalForm C D) :
    (glued g h).closedOf isOuter + (glued f (comp g h)).closedOf isOuter =
      (((f.part.sum g.part).sum h.part).glueAll (pairsB A B C D + pairsC A B C D)).closedOf
        isOuter3 := by
  have hj := range_iff (assocR (A := A) (B := B) (C := C) (D := D)) assocRInv
    (by rintro ((a | b) | (b | d)) <;> rfl)
    (by rintro ((((a | b) | (b | c))) | (c | d)) y hy <;> cases hy <;> rfl)
  rw [Components.closedOf_split _ assocR _ hj isOuter3
    (by rintro x ((((a | b) | (b | c))) | (c | d)) _ _ hz <;> first | rfl | cases hz),
    ← glued_comp_right]
  have e1 : (isOuter3 : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) → Bool) ∘ assocR =
      (isOuter : (A ⊕ B) ⊕ (B ⊕ D) → Bool) := by
    funext x; rcases x with (a | b) | (b | d) <;> rfl
  rw [e1]
  congr 1
  rw [glueAll_add, closedOf_glueAll _ _ _ (by
    intro p hp
    simp only [pairsB, midPairs, Multiset.map_map, Multiset.mem_map] at hp
    obtain ⟨b, _, rfl⟩ := hp
    exact ⟨rfl, rfl⟩)]
  have e3 := closedOf_comap_equiv (((f.part.sum g.part).sum h.part).glueAll (pairsC A B C D))
    (Equiv.sumAssoc _ _ _).symm
    (fun x : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) => isOuter3 x || (assocRInv x).isSome)
  rw [← e3, ← sum_glued_right]
  have e2 :
      (fun x : ((A ⊕ B) ⊕ (B ⊕ C)) ⊕ (C ⊕ D) => isOuter3 x || (assocRInv x).isSome) ∘
      (Equiv.sumAssoc _ _ _).symm =
      Sum.elim (fun _ => true) (isOuter : (B ⊕ C) ⊕ (C ⊕ D) → Bool) := by
    funext x; rcases x with (a | b) | (((b | c)) | (c | d)) <;> rfl
  rw [e2, closedOf_sum, closedOf_eq_zero f.part (fun _ => true)
    (fun x => ⟨x, f.part.rel_refl x, rfl⟩), zero_add]

private theorem comp_assoc (f : NormalForm A B) (g : NormalForm B C) (h : NormalForm C D) :
    comp (comp f g) h = comp f (comp g h) := by
  apply ext'
  · show (glued (comp f g) h).comap outer = (glued f (comp g h)).comap outer
    rw [glued_comp_left, glued_comp_right, comap_comap, comap_comap]
    congr 1
    funext x; rcases x with a | d <;> rfl
  · show f.closed + g.closed + (glued f g).closedOf isOuter + h.closed +
        (glued (comp f g) h).closedOf isOuter =
      f.closed + (g.closed + h.closed + (glued g h).closedOf isOuter) +
        (glued f (comp g h)).closedOf isOuter
    have key : ∀ a b c x y u v : Multiset ℕ, x + y = u + v →
        a + b + x + c + y = a + (b + c + u) + v := by
      intro a b c x y u v hxy
      calc a + b + x + c + y = a + b + c + (x + y) := by abel
        _ = a + b + c + (u + v) := by rw [hxy]
        _ = a + (b + c + u) + v := by abel
    exact key _ _ _ _ _ _ _ ((closed_left f g h).trans (closed_right f g h).symm)


def cylL (e : A ≃ B) (S : Finset B) : (A ⊕ B) ⊕ (B ⊕ C) → (A ⊕ B) ⊕ (B ⊕ C)
  | .inl (.inl a) => if e a ∈ S then .inr (.inl (e a)) else .inl (.inl a)
  | .inl (.inr b) => if b ∈ S then .inr (.inl b) else .inl (.inr b)
  | .inr z => .inr z

def cylR (e : B ≃ C) (S : Finset B) : (A ⊕ B) ⊕ (B ⊕ C) → (A ⊕ B) ⊕ (B ⊕ C)
  | .inl z => .inl z
  | .inr (.inl b) => if b ∈ S then .inl (.inr b) else .inr (.inl b)
  | .inr (.inr c) => if e.symm c ∈ S then .inl (.inr (e.symm c)) else .inr (.inr c)


omit [Fintype A] [Fintype B] [Fintype C] in
private theorem glueAll_cylL (e : A ≃ B) (f : NormalForm B C) (S : Finset B) :
    ((ofEquiv e).part.sum f.part).glueAll
        (S.val.map fun b => ((.inl (.inr b) : (A ⊕ B) ⊕ (B ⊕ C)), .inr (.inl b))) =
      ((ofEquiv e).part.sum f.part).comap (cylL e S) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : cylL (C := C) e (∅ : Finset B) = id := by
      funext x; rcases x with (a | b) | z <;> simp only [cylL, notMem_empty, ↓reduceIte, id_eq]
    rw [Finset.empty_val, Multiset.map_zero, glueAll_zero, h]
    rfl
  | insert b S hb ih =>
    rw [Finset.insert_val_of_notMem hb, Multiset.map_cons, glueAll_cons, ih]
    have hcls : ∀ z, (((ofEquiv e).part.sum f.part).comap (cylL e S)).rel (.inl (.inr b)) z = true
        ↔ z = .inl (.inr b) ∨ z = .inl (.inl (e.symm b)) := by
      intro z
      rcases z with (a | b') | z
      · by_cases ha : e a ∈ S
        · have hab : a ≠ e.symm b := by
            rintro rfl; simp only [Equiv.apply_symm_apply] at ha; exact hb ha
          simp only [ofEquiv, comap_rel, cylL, hb, ↓reduceIte, ha, sum_rel_inl_inr,
              Bool.false_eq_true, Sum.inl.injEq, reduceCtorEq, hab, or_self]
        · simp only [cylL, ha, hb, ofEquiv, if_false, comap_rel, sum_rel_inl_inl, ker_rel,
            Sum.elim_inr, Sum.elim_inl, id, beq_iff_eq, Sum.inl.injEq, reduceCtorEq, false_or]
          exact eq_comm
      · by_cases hb' : b' ∈ S
        · have : b' ≠ b := by rintro rfl; exact hb hb'
          simp only [ofEquiv, comap_rel, cylL, hb, ↓reduceIte, hb', sum_rel_inl_inr,
              Bool.false_eq_true, Sum.inl.injEq, Sum.inr.injEq, this, reduceCtorEq, or_self]
        · simp only [ofEquiv, comap_rel, cylL, hb, ↓reduceIte, hb', sum_rel_inl_inl, ker_rel,
            Sum.elim_inr, beq_iff_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq,
            @eq_comm _ b', reduceCtorEq, or_false]
      · simp only [comap_rel, cylL, hb, ↓reduceIte, sum_rel_inl_inr, Bool.false_eq_true,
          reduceCtorEq, or_self]
    have hg : (((ofEquiv e).part.sum f.part).comap (cylL e S)).genus (.inl (.inr b)) = 0 := by
      simp only [ofEquiv, comap_genus, cylL, hb, ↓reduceIte, sum_genus_inl, ker_genus]
    have hq : (((ofEquiv e).part.sum f.part).comap (cylL e S)).rel (.inl (.inr b))
        (.inr (.inl b)) = false := by simp only [comap_rel, cylL, hb, ↓reduceIte, sum_rel_inl_inr]
    rw [glue_cyl _ _ _ _ hcls hg hq, comap_comap]
    congr 1
    funext x
    rcases x with (a | b') | z
    · by_cases h : e a = b
      · subst h; simp only [Equiv.symm_apply_apply, Function.comp_apply, cylL, Sum.inl.injEq,
          reduceCtorEq, or_true, ↓reduceIte, mem_insert, true_or]
      · have h' : a ≠ e.symm b := by rintro rfl; simp only [Equiv.apply_symm_apply,
          not_true_eq_false] at h
        simp only [Function.comp_apply, cylL, Sum.inl.injEq, reduceCtorEq, h', or_self,
            ↓reduceIte, mem_insert, h, false_or]
    · by_cases h : b' = b
      · subst h; simp only [Function.comp_apply, cylL, Sum.inl.injEq, reduceCtorEq, or_false,
          ↓reduceIte, mem_insert, true_or]
      · simp only [Function.comp_apply, cylL, Sum.inl.injEq, Sum.inr.injEq, h, reduceCtorEq,
          or_self, ↓reduceIte, mem_insert, false_or]
    · simp only [Function.comp_apply, cylL, reduceCtorEq, or_self, ↓reduceIte]

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem glueAll_cylR (f : NormalForm A B) (e : B ≃ C) (S : Finset B) :
    (f.part.sum (ofEquiv e).part).glueAll
        (S.val.map fun b => ((.inl (.inr b) : (A ⊕ B) ⊕ (B ⊕ C)), .inr (.inl b))) =
      (f.part.sum (ofEquiv e).part).comap (cylR e S) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : cylR (A := A) e (∅ : Finset B) = id := by
      funext x; rcases x with z | (b | c) <;> simp only [cylR, id_eq, notMem_empty, ↓reduceIte]
    rw [Finset.empty_val, Multiset.map_zero, glueAll_zero, h]
    rfl
  | insert b S hb ih =>
    rw [Finset.insert_val_of_notMem hb, Multiset.map_cons, glueAll_cons, ih, glue_swap]
    have hcls : ∀ z, ((f.part.sum (ofEquiv e).part).comap (cylR e S)).rel (.inr (.inl b)) z = true
        ↔ z = .inr (.inl b) ∨ z = .inr (.inr (e b)) := by
      intro z
      rcases z with z | (b' | c)
      · simp only [comap_rel, cylR, hb, ↓reduceIte, sum_rel_inr_inl, Bool.false_eq_true,
          reduceCtorEq, or_self]
      · by_cases hb' : b' ∈ S
        · have : b' ≠ b := by rintro rfl; exact hb hb'
          simp only [ofEquiv, comap_rel, cylR, hb, ↓reduceIte, hb', sum_rel_inr_inl,
              Bool.false_eq_true, Sum.inr.injEq, Sum.inl.injEq, this, reduceCtorEq, or_self]
        · simp only [ofEquiv, comap_rel, cylR, hb, ↓reduceIte, hb', sum_rel_inr_inr, ker_rel,
            Sum.elim_inl, id_eq, beq_iff_eq, Sum.inr.injEq, Sum.inl.injEq, @eq_comm _ b',
            reduceCtorEq, or_false]
      · by_cases hc : e.symm c ∈ S
        · have hcb : c ≠ e b := by
            rintro rfl; simp only [Equiv.symm_apply_apply] at hc; exact hb hc
          simp only [ofEquiv, comap_rel, cylR, hb, ↓reduceIte, hc, sum_rel_inr_inl,
              Bool.false_eq_true, Sum.inr.injEq, reduceCtorEq, hcb, or_self]
        · simp only [ofEquiv, comap_rel, cylR, hb, ↓reduceIte, hc, sum_rel_inr_inr, ker_rel,
            Sum.elim_inl, id_eq, Sum.elim_inr, beq_iff_eq, Equiv.eq_symm_apply, Sum.inr.injEq,
            reduceCtorEq, @eq_comm _ c, false_or]
    have hg : ((f.part.sum (ofEquiv e).part).comap (cylR e S)).genus (.inr (.inl b)) = 0 := by
      simp only [ofEquiv, comap_genus, cylR, hb, ↓reduceIte, sum_genus_inr, ker_genus]
    have hq : ((f.part.sum (ofEquiv e).part).comap (cylR e S)).rel (.inr (.inl b))
        (.inl (.inr b)) = false := by simp only [comap_rel, cylR, hb, ↓reduceIte, sum_rel_inr_inl]
    rw [glue_cyl _ _ _ _ hcls hg hq, comap_comap]
    congr 1
    funext x
    rcases x with z | (b' | c)
    · simp only [Function.comp_apply, cylR, reduceCtorEq, or_self, ↓reduceIte]
    · by_cases h : b' = b
      · subst h; simp only [Function.comp_apply, cylR, Sum.inr.injEq, reduceCtorEq, or_false,
          ↓reduceIte, mem_insert, true_or]
      · simp only [Function.comp_apply, cylR, Sum.inr.injEq, Sum.inl.injEq, h, reduceCtorEq,
          or_self, ↓reduceIte, mem_insert, false_or]
    · by_cases h : c = e b
      · subst h; simp only [Function.comp_apply, cylR, Sum.inr.injEq, reduceCtorEq, or_true,
          ↓reduceIte, Equiv.symm_apply_apply, mem_insert, true_or]
      · have h' : e.symm c ≠ b := by rintro rfl; simp only [Equiv.apply_symm_apply,
          not_true_eq_false] at h
        simp only [Function.comp_apply, cylR, Sum.inr.injEq, reduceCtorEq, h, or_self, ↓reduceIte,
            mem_insert, h', false_or]

private theorem ofEquiv_comp (e : A ≃ B) (f : NormalForm B C) :
    comp (ofEquiv e) f = map e.symm (Equiv.refl C) f := by
  have hg : glued (ofEquiv e) f = ((ofEquiv e).part.sum f.part).comap (cylL e univ) :=
    glueAll_cylL e f univ
  apply ext'
  · show (glued (ofEquiv e) f).comap outer = f.part.comap (Sum.map e.symm.symm (Equiv.refl C).symm)
    rw [hg, comap_comap]
    apply Components.ext'
    · funext x y; rcases x with a | c <;> rcases y with a' | c' <;> simp only [outer, comap_rel,
        Function.comp_apply, cylL, Sum.elim_inl, mem_univ, ↓reduceIte, sum_rel_inr_inr,
        Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, Sum.map_inl, Sum.elim_inr, Sum.map_inr,
        id_eq]
    · funext x; rcases x with a | c <;> simp only [outer, comap_genus, Function.comp_apply, cylL,
        Sum.elim_inl, mem_univ, ↓reduceIte, sum_genus_inr, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.coe_refl, Sum.map_inl, Sum.elim_inr, Sum.map_inr, id_eq]
  · show (ofEquiv e).closed + f.closed + (glued (ofEquiv e) f).closedOf isOuter = f.closed
    rw [hg, closedOf_eq_zero]
    · simp only [ofEquiv, Multiset.zero_add, Multiset.add_zero]
    · intro x
      rcases x with (a | b) | (b | c)
      · exact ⟨.inl (.inl a), Components.rel_refl _ _, rfl⟩
      · exact ⟨.inl (.inl (e.symm b)), by simp only [comap_rel, cylL, mem_univ, ↓reduceIte,
          Equiv.apply_symm_apply, rel_refl], rfl⟩
      · exact ⟨.inl (.inl (e.symm b)), by simp only [comap_rel, cylL, Equiv.apply_symm_apply,
          mem_univ, ↓reduceIte, rel_refl], rfl⟩
      · exact ⟨.inr (.inr c), Components.rel_refl _ _, rfl⟩

private theorem comp_ofEquiv (f : NormalForm A B) (e : B ≃ C) :
    comp f (ofEquiv e) = map (Equiv.refl A) e f := by
  have hg : glued f (ofEquiv e) = (f.part.sum (ofEquiv e).part).comap (cylR e univ) :=
    glueAll_cylR f e univ
  apply ext'
  · show (glued f (ofEquiv e)).comap outer = f.part.comap (Sum.map (Equiv.refl A).symm e.symm)
    rw [hg, comap_comap]
    apply Components.ext'
    · funext x y; rcases x with a | c <;> rcases y with a' | c' <;> simp only [outer, comap_rel,
        Function.comp_apply, cylR, Sum.elim_inl, sum_rel_inl_inl, Equiv.refl_symm, Equiv.coe_refl,
        Sum.map_inl, id_eq, Sum.elim_inr, mem_univ, ↓reduceIte, Sum.map_inr]
    · funext x; rcases x with a | c <;> simp only [outer, comap_genus, Function.comp_apply, cylR,
        Sum.elim_inl, sum_genus_inl, Equiv.refl_symm, Equiv.coe_refl, Sum.map_inl, id_eq,
        Sum.elim_inr, mem_univ, ↓reduceIte, Sum.map_inr]
  · show f.closed + (ofEquiv e).closed + (glued f (ofEquiv e)).closedOf isOuter = f.closed
    rw [hg, closedOf_eq_zero]
    · simp only [ofEquiv, Multiset.add_zero]
    · intro x
      rcases x with (a | b) | (b | c)
      · exact ⟨.inl (.inl a), Components.rel_refl _ _, rfl⟩
      · exact ⟨.inr (.inr (e b)), by simp only [comap_rel, cylR, Equiv.symm_apply_apply,
          mem_univ, ↓reduceIte, rel_refl], rfl⟩
      · exact ⟨.inr (.inr (e b)), by simp only [comap_rel, cylR, mem_univ, ↓reduceIte,
          Equiv.symm_apply_apply, rel_refl], rfl⟩
      · exact ⟨.inr (.inr c), Components.rel_refl _ _, rfl⟩

private theorem id_comp' (f : NormalForm A B) : comp (ofEquiv (Equiv.refl A)) f = f := by
  rw [ofEquiv_comp]; exact map_refl f

private theorem comp_id' (f : NormalForm A B) : comp f (ofEquiv (Equiv.refl B)) = f := by
  rw [comp_ofEquiv]; exact map_refl f

private theorem ofEquiv_comp_ofEquiv (e : A ≃ B) (e' : B ≃ C) :
    comp (ofEquiv e) (ofEquiv e') = ofEquiv (e.trans e') := by
  rw [ofEquiv_comp, map_ofEquiv]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

private theorem map_eq_comp [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (e₁ : A ≃ A')
    (e₂ : B ≃ B') (f : NormalForm A B) :
    map e₁ e₂ f = comp (ofEquiv e₁.symm) (comp f (ofEquiv e₂)) := by
  rw [comp_ofEquiv, ofEquiv_comp, map_map]
  congr 1

private theorem tensor_comp_tensor [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype C'] [DecidableEq C'] (f : NormalForm A B) (f' : NormalForm A' B')
    (g : NormalForm B C) (g' : NormalForm B' C') :
    comp (tensor f f') (tensor g g') = tensor (comp f g) (comp f' g') := by
  have key : glued (tensor f f') (tensor g g') = ((glued f g).sum (glued f' g')).comap
      ((Equiv.sumCongr shuffleEquiv shuffleEquiv).trans shuffleEquiv) := by
    show (((f.part.sum f'.part).comap shuffle).sum ((g.part.sum g'.part).comap shuffle)).glueAll
      (midPairs (A ⊕ A') (B ⊕ B') (C ⊕ C')) = _
    rw [comap_sum, sum_sum_sum, comap_comap, glueAll_comap]
    have hP : (midPairs (A ⊕ A') (B ⊕ B') (C ⊕ C')).map (Prod.map
        (shuffle ∘ Sum.map shuffle shuffle) (shuffle ∘ Sum.map shuffle shuffle)) =
        (midPairs A B C).map (Prod.map Sum.inl Sum.inl) +
          (midPairs A' B' C').map (Prod.map Sum.inr Sum.inr) := by
      rw [show midPairs (A ⊕ A') (B ⊕ B') (C ⊕ C') =
        ((univ : Finset B).val.map Sum.inl + (univ : Finset B').val.map Sum.inr).map
          (fun b => (.inl (.inr b), .inr (.inl b))) from rfl]
      simp only [midPairs, Multiset.map_add, Multiset.map_map]
      rfl
    rw [hP, glueAll_add, glueAll_sum_inr, glueAll_sum_inl]
    rfl
  apply ext'
  · show (glued (tensor f f') (tensor g g')).comap outer =
      (((glued f g).comap outer).sum ((glued f' g').comap outer)).comap shuffle
    rw [key, comap_sum, comap_comap, comap_comap]
    congr 1
    funext x; rcases x with (a | a) | (c | c) <;> rfl
  · show f.closed + f'.closed + (g.closed + g'.closed) +
        (glued (tensor f f') (tensor g g')).closedOf isOuter =
      (f.closed + g.closed + (glued f g).closedOf isOuter) +
        (f'.closed + g'.closed + (glued f' g').closedOf isOuter)
    have hO : (isOuter : ((A ⊕ A') ⊕ (B ⊕ B')) ⊕ ((B ⊕ B') ⊕ (C ⊕ C')) → Bool) =
        Sum.elim isOuter isOuter ∘ ((Equiv.sumCongr shuffleEquiv shuffleEquiv).trans
          shuffleEquiv) := by
      funext x; rcases x with ((a | a) | (b | b)) | ((b | b) | (c | c)) <;> rfl
    rw [key, hO, closedOf_comap_equiv, closedOf_sum]
    abel


end Laws

end NormalForm

def NormalForm.connected {A B : Type} (g : ℕ) : NormalForm A B := ⟨Components.full g, 0⟩

structure CircleSet where
  carrier : Type
  [fintype : Fintype carrier]
  [decEq : DecidableEq carrier]

attribute [instance] CircleSet.fintype CircleSet.decEq

namespace CircleSet

open CategoryTheory MonoidalCategory NormalForm

instance : Category CircleSet where
  Hom X Y := NormalForm X.carrier Y.carrier
  id X := ofEquiv (Equiv.refl X.carrier)
  comp f g := NormalForm.comp f g
  id_comp f := id_comp' f
  comp_id f := comp_id' f
  assoc f g h := comp_assoc f g h

def isoOfEquiv {X Y : CircleSet} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ofEquiv e
  inv := ofEquiv e.symm
  hom_inv_id := by
    show NormalForm.comp (ofEquiv e) (ofEquiv e.symm) = ofEquiv (Equiv.refl _)
    rw [ofEquiv_comp_ofEquiv, Equiv.self_trans_symm]
  inv_hom_id := by
    show NormalForm.comp (ofEquiv e.symm) (ofEquiv e) = ofEquiv (Equiv.refl _)
    rw [ofEquiv_comp_ofEquiv, Equiv.symm_trans_self]

instance : MonoidalCategoryStruct CircleSet where
  tensorObj X Y := ⟨X.carrier ⊕ Y.carrier⟩
  whiskerLeft X _ _ f := NormalForm.tensor (ofEquiv (Equiv.refl X.carrier)) f
  whiskerRight f Y := NormalForm.tensor f (ofEquiv (Equiv.refl Y.carrier))
  tensorHom f g := NormalForm.tensor f g
  tensorUnit := ⟨Empty⟩
  associator X Y Z := isoOfEquiv (Equiv.sumAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := isoOfEquiv (Equiv.emptySum Empty X.carrier)
  rightUnitor X := isoOfEquiv (Equiv.sumEmpty X.carrier Empty)


@[simp] theorem comp_eq {X Y Z : CircleSet} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = NormalForm.comp f g := rfl

@[simp] theorem id_eq' (X : CircleSet) : 𝟙 X = ofEquiv (Equiv.refl X.carrier) := rfl

@[simp] theorem isoOfEquiv_hom {X Y : CircleSet} (e : X.carrier ≃ Y.carrier) :
    (isoOfEquiv e).hom = ofEquiv e := rfl

@[simp] theorem isoOfEquiv_inv {X Y : CircleSet} (e : X.carrier ≃ Y.carrier) :
    (isoOfEquiv e).inv = ofEquiv e.symm := rfl

@[simp] theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : CircleSet} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) = NormalForm.tensor f g := rfl

@[simp] theorem whiskerLeft_eq (X : CircleSet) {Y₁ Y₂ : CircleSet} (f : Y₁ ⟶ Y₂) :
    (X ◁ f) = NormalForm.tensor (ofEquiv (Equiv.refl X.carrier)) f := rfl

@[simp] theorem whiskerRight_eq {X₁ X₂ : CircleSet} (f : X₁ ⟶ X₂) (Y : CircleSet) :
    (f ▷ Y) = NormalForm.tensor f (ofEquiv (Equiv.refl Y.carrier)) := rfl

@[simp] theorem associator_hom (X Y Z : CircleSet) :
    (α_ X Y Z).hom = ofEquiv (Equiv.sumAssoc X.carrier Y.carrier Z.carrier) := rfl

@[simp] theorem associator_inv (X Y Z : CircleSet) :
    (α_ X Y Z).inv = ofEquiv (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).symm := rfl

@[simp] theorem leftUnitor_hom (X : CircleSet) :
    (λ_ X).hom = ofEquiv (Equiv.emptySum Empty X.carrier) := rfl

@[simp] theorem leftUnitor_inv (X : CircleSet) :
    (λ_ X).inv = ofEquiv (Equiv.emptySum Empty X.carrier).symm := rfl

@[simp] theorem rightUnitor_hom (X : CircleSet) :
    (ρ_ X).hom = ofEquiv (Equiv.sumEmpty X.carrier Empty) := rfl

@[simp] theorem rightUnitor_inv (X : CircleSet) :
    (ρ_ X).inv = ofEquiv (Equiv.sumEmpty X.carrier Empty).symm := rfl



instance : MonoidalCategory CircleSet where
  tensorHom_def f g := by
    simp only [tensorHom_eq, whiskerLeft_eq, whiskerRight_eq, comp_eq]
    rw [tensor_comp_tensor, comp_id', id_comp']
  id_tensorHom_id X Y := by
    simp only [tensorHom_eq, id_eq']
    exact (tensor_ofEquiv _ _).trans (congrArg ofEquiv Equiv.sumCongr_refl)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_eq, comp_eq]
    exact tensor_comp_tensor _ _ _ _
  whiskerLeft_id X Y := by
    simp only [whiskerLeft_eq, id_eq']
    exact (tensor_ofEquiv _ _).trans (congrArg ofEquiv Equiv.sumCongr_refl)
  id_whiskerRight X Y := by
    simp only [whiskerRight_eq, id_eq']
    exact (tensor_ofEquiv _ _).trans (congrArg ofEquiv Equiv.sumCongr_refl)
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_eq, associator_hom, comp_eq]
    rw [comp_ofEquiv, ofEquiv_comp, tensor_assoc, NormalForm.map_map, Equiv.trans_refl,
      Equiv.symm_trans_self]
    rfl
  leftUnitor_naturality {X Y} f := by
    show NormalForm.comp (NormalForm.tensor (ofEquiv (Equiv.refl Empty)) f)
      (ofEquiv (Equiv.emptySum Empty Y.carrier)) =
      NormalForm.comp (ofEquiv (Equiv.emptySum Empty X.carrier)) f
    rw [ofEquiv_empty_tensor, comp_ofEquiv, ofEquiv_comp, NormalForm.map_map, Equiv.trans_refl,
      Equiv.symm_trans_self]
  rightUnitor_naturality {X Y} f := by
    show NormalForm.comp (NormalForm.tensor f (ofEquiv (Equiv.refl Empty)))
      (ofEquiv (Equiv.sumEmpty Y.carrier Empty)) =
      NormalForm.comp (ofEquiv (Equiv.sumEmpty X.carrier Empty)) f
    rw [tensor_ofEquiv_empty, comp_ofEquiv, ofEquiv_comp, NormalForm.map_map, Equiv.trans_refl,
      Equiv.symm_trans_self]
  pentagon W X Y Z := by
    simp only [whiskerRight_eq, whiskerLeft_eq, associator_hom, comp_eq, tensor_ofEquiv,
      ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with ((w | x) | y) | z <;> rfl
  triangle X Y := by
    simp only [whiskerRight_eq, whiskerLeft_eq, associator_hom, leftUnitor_hom,
      rightUnitor_hom, comp_eq, tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with (x | e) | y
    · rfl
    · exact e.elim
    · rfl

instance : BraidedCategory CircleSet where
  braiding X Y := isoOfEquiv (Equiv.sumComm X.carrier Y.carrier)
  braiding_naturality_right X {Y Z} f := by
    show NormalForm.comp (NormalForm.tensor (ofEquiv (Equiv.refl X.carrier)) f)
      (ofEquiv (Equiv.sumComm X.carrier Z.carrier)) =
      NormalForm.comp (ofEquiv (Equiv.sumComm X.carrier Y.carrier))
        (NormalForm.tensor f (ofEquiv (Equiv.refl X.carrier)))
    rw [comp_ofEquiv, ofEquiv_comp, tensor_comm (ofEquiv (Equiv.refl X.carrier)) f,
        NormalForm.map_map,
      Equiv.self_trans_symm, Equiv.trans_refl]
  braiding_naturality_left {X Y} f Z := by
    show NormalForm.comp (NormalForm.tensor f (ofEquiv (Equiv.refl Z.carrier)))
      (ofEquiv (Equiv.sumComm Y.carrier Z.carrier)) =
      NormalForm.comp (ofEquiv (Equiv.sumComm X.carrier Z.carrier))
        (NormalForm.tensor (ofEquiv (Equiv.refl Z.carrier)) f)
    rw [comp_ofEquiv, ofEquiv_comp, tensor_comm f (ofEquiv (Equiv.refl Z.carrier)),
        NormalForm.map_map,
      Equiv.self_trans_symm, Equiv.trans_refl]
  hexagon_forward X Y Z := by
    simp only [whiskerRight_eq, whiskerLeft_eq, associator_hom, isoOfEquiv_hom, comp_eq,
      tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with (x | y) | z <;> rfl
  hexagon_reverse X Y Z := by
    simp only [whiskerRight_eq, whiskerLeft_eq, associator_inv, isoOfEquiv_hom, comp_eq,
      tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with x | y | z <;> rfl

instance : SymmetricCategory CircleSet where
  symmetry X Y := by
    show NormalForm.comp (ofEquiv (Equiv.sumComm X.carrier Y.carrier))
      (ofEquiv (Equiv.sumComm Y.carrier X.carrier)) = ofEquiv (Equiv.refl _)
    rw [ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with x | y <;> rfl

end CircleSet

structure TwoCobSkel where
  circles : ℕ

namespace TwoCobSkel

open CategoryTheory MonoidalCategory NormalForm

abbrev Hom (m n : TwoCobSkel) : Type := NormalForm (Fin m.circles) (Fin n.circles)

instance : Category TwoCobSkel where
  Hom := Hom
  id _ := ofEquiv (Equiv.refl _)
  comp f g := NormalForm.comp f g
  id_comp f := id_comp' f
  comp_id f := comp_id' f
  assoc f g h := comp_assoc f g h

instance (m n : TwoCobSkel) : DecidableEq (m ⟶ n) := inferInstanceAs (DecidableEq (Hom m n))

def toCircleSet : TwoCobSkel ⥤ CircleSet where
  obj m := ⟨Fin m.circles⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : toCircleSet.Faithful := ⟨fun h => h⟩

def isoOfEquiv {m n : TwoCobSkel} (e : Fin m.circles ≃ Fin n.circles) : m ≅ n where
  hom := ofEquiv e
  inv := ofEquiv e.symm
  hom_inv_id := by
    show NormalForm.comp (ofEquiv e) (ofEquiv e.symm) = ofEquiv (Equiv.refl _)
    rw [ofEquiv_comp_ofEquiv, Equiv.self_trans_symm]
  inv_hom_id := by
    show NormalForm.comp (ofEquiv e.symm) (ofEquiv e) = ofEquiv (Equiv.refl _)
    rw [ofEquiv_comp_ofEquiv, Equiv.symm_trans_self]

instance : MonoidalCategoryStruct TwoCobSkel where
  tensorObj m n := ⟨m.circles + n.circles⟩
  whiskerLeft m _ _ f :=
    NormalForm.map finSumFinEquiv finSumFinEquiv (tensor (ofEquiv (Equiv.refl (Fin m.circles))) f)
  whiskerRight f n :=
    NormalForm.map finSumFinEquiv finSumFinEquiv (tensor f (ofEquiv (Equiv.refl (Fin n.circles))))
  tensorHom f g := NormalForm.map finSumFinEquiv finSumFinEquiv (tensor f g)
  tensorUnit := ⟨0⟩
  associator m n p := isoOfEquiv (finCongr (Nat.add_assoc m.circles n.circles p.circles))
  leftUnitor m := isoOfEquiv (finCongr (Nat.zero_add m.circles))
  rightUnitor m := isoOfEquiv (finCongr (Nat.add_zero m.circles))

def inducingData : Monoidal.InducingFunctorData toCircleSet where
  μIso m n := CircleSet.isoOfEquiv finSumFinEquiv
  whiskerLeft_eq m _ _ f := map_eq_comp _ _ _
  whiskerRight_eq f n := map_eq_comp _ _ _
  tensorHom_eq f g := map_eq_comp _ _ _
  εIso := CircleSet.isoOfEquiv (Equiv.equivOfIsEmpty Empty (Fin 0))
  associator_eq m n p := by
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
    show ofEquiv (finCongr (Nat.add_assoc m.circles n.circles p.circles)) =
      NormalForm.comp (NormalForm.comp (ofEquiv finSumFinEquiv.symm)
        (NormalForm.tensor (ofEquiv finSumFinEquiv.symm) (ofEquiv (Equiv.refl _))))
        (NormalForm.comp (ofEquiv (Equiv.sumAssoc _ _ _))
          (NormalForm.comp (NormalForm.tensor (ofEquiv (Equiv.refl _)) (ofEquiv finSumFinEquiv))
            (ofEquiv finSumFinEquiv)))
    simp only [tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;>
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Equiv.trans_apply,
            finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl,
            Equiv.sumAssoc_apply_inl_inl, id_eq, finSumFinEquiv_apply_left, Fin.val_natAdd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumAssoc_apply_inl_inr, Sum.map_inr,
            finSumFinEquiv_apply_right]
    · simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr, id_eq,
        Equiv.sumAssoc_apply_inr, finSumFinEquiv_apply_right]; omega
  leftUnitor_eq m := by
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
    show ofEquiv (finCongr (Nat.zero_add m.circles)) =
      NormalForm.comp (NormalForm.comp (ofEquiv finSumFinEquiv.symm)
        (NormalForm.tensor (ofEquiv (Equiv.equivOfIsEmpty Empty (Fin 0)).symm)
          (ofEquiv (Equiv.refl _)))) (ofEquiv (Equiv.emptySum Empty _))
    simp only [tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · exact j.elim0
    · simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.emptySum_apply_inr, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      simp only [zero_add, Equiv.refl_apply]
  rightUnitor_eq m := by
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
    show ofEquiv (finCongr (Nat.add_zero m.circles)) =
      NormalForm.comp (NormalForm.comp (ofEquiv finSumFinEquiv.symm)
        (NormalForm.tensor (ofEquiv (Equiv.refl _))
          (ofEquiv (Equiv.equivOfIsEmpty Empty (Fin 0)).symm))) (ofEquiv (Equiv.sumEmpty _ Empty))
    simp only [tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumEmpty_apply_inl, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rfl
    · exact k.elim0

instance : MonoidalCategory TwoCobSkel := Monoidal.induced toCircleSet inducingData

instance : toCircleSet.Monoidal := Monoidal.fromInducedMonoidal toCircleSet inducingData

def braidIso (m n : TwoCobSkel) : m ⊗ n ≅ n ⊗ m :=
  isoOfEquiv (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))


private theorem braidIso_compat (m n : TwoCobSkel) :
    Functor.LaxMonoidal.μ toCircleSet m n ≫ toCircleSet.map (braidIso m n).hom =
      (β_ (toCircleSet.obj m) (toCircleSet.obj n)).hom ≫
        Functor.LaxMonoidal.μ toCircleSet n m := by
  show NormalForm.comp (ofEquiv finSumFinEquiv)
      (ofEquiv (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))) =
    NormalForm.comp (ofEquiv (Equiv.sumComm _ _)) (ofEquiv finSumFinEquiv)
  rw [ofEquiv_comp_ofEquiv, ofEquiv_comp_ofEquiv]
  congr 1
  ext x
  rcases x with i | j <;> simp only [Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
      finSumFinEquiv_apply_right, Fin.val_natAdd, finSumFinEquiv_symm_apply_natAdd, Sum.swap_inr,
      Fin.val_castAdd]


instance : BraidedCategory TwoCobSkel :=
  BraidedCategory.ofFaithful toCircleSet braidIso braidIso_compat

instance : toCircleSet.Braided where
  braided m n := braidIso_compat m n

instance : SymmetricCategory TwoCobSkel := SymmetricCategory.ofFaithful toCircleSet

def birth : (⟨0⟩ : TwoCobSkel) ⟶ ⟨1⟩ := NormalForm.connected 0

def death : (⟨1⟩ : TwoCobSkel) ⟶ ⟨0⟩ := NormalForm.connected 0

def mul : (⟨2⟩ : TwoCobSkel) ⟶ ⟨1⟩ := NormalForm.connected 0

def comul : (⟨1⟩ : TwoCobSkel) ⟶ ⟨2⟩ := NormalForm.connected 0

def cyl : (⟨1⟩ : TwoCobSkel) ⟶ ⟨1⟩ := 𝟙 _

def twist : (⟨2⟩ : TwoCobSkel) ⟶ ⟨2⟩ := (β_ (⟨1⟩ : TwoCobSkel) ⟨1⟩).hom

def handle : (⟨1⟩ : TwoCobSkel) ⟶ ⟨1⟩ := comul ≫ mul

instance : MonObj (⟨1⟩ : TwoCobSkel) where
  one := birth
  mul := TwoCobSkel.mul
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide

instance : IsCommMonObj (⟨1⟩ : TwoCobSkel) where
  mul_comm := by decide

instance : ComonObj (⟨1⟩ : TwoCobSkel) where
  counit := death
  comul := TwoCobSkel.comul
  counit_comul := by decide
  comul_counit := by decide
  comul_assoc := by decide

end TwoCobSkel


structure OrientedPoints where
  Pt : Type
  [fintype : Fintype Pt]
  [decEq : DecidableEq Pt]
  sign : Pt → Bool

attribute [instance] OrientedPoints.fintype OrientedPoints.decEq

namespace OrientedPoints

variable (M N : OrientedPoints)

def Tail : Type := {x : M.Pt // M.sign x = true} ⊕ {y : N.Pt // N.sign y = false}

def Head : Type := {x : M.Pt // M.sign x = false} ⊕ {y : N.Pt // N.sign y = true}

instance : Fintype (M.Tail N) :=
  inferInstanceAs (Fintype ({x : M.Pt // M.sign x = true} ⊕ {y : N.Pt // N.sign y = false}))

instance : DecidableEq (M.Tail N) :=
  inferInstanceAs (DecidableEq ({x : M.Pt // M.sign x = true} ⊕ {y : N.Pt // N.sign y = false}))

instance : Fintype (M.Head N) :=
  inferInstanceAs (Fintype ({x : M.Pt // M.sign x = false} ⊕ {y : N.Pt // N.sign y = true}))

instance : DecidableEq (M.Head N) :=
  inferInstanceAs (DecidableEq ({x : M.Pt // M.sign x = false} ⊕ {y : N.Pt // N.sign y = true}))

def role : M.Pt ⊕ N.Pt → Bool := Sum.elim M.sign (fun y => !N.sign y)

abbrev disjUnion : OrientedPoints := ⟨M.Pt ⊕ N.Pt, Sum.elim M.sign N.sign⟩

abbrev unitPts : OrientedPoints := ⟨Empty, fun e => e.elim⟩

def dual : OrientedPoints := ⟨M.Pt, fun x => !M.sign x⟩

variable {M N}

def tailPt : M.Tail N → M.Pt ⊕ N.Pt := Sum.map Subtype.val Subtype.val

def headPt : M.Head N → M.Pt ⊕ N.Pt := Sum.map Subtype.val Subtype.val

def toTail : (p : M.Pt ⊕ N.Pt) → M.role N p = true → M.Tail N
  | .inl x, h => .inl ⟨x, h⟩
  | .inr y, h => .inr ⟨y, by simpa only [role, Sum.elim_inr, Bool.not_eq_eq_eq_not,
      Bool.not_true] using h⟩

def toHead : (p : M.Pt ⊕ N.Pt) → M.role N p = false → M.Head N
  | .inl x, h => .inl ⟨x, h⟩
  | .inr y, h => .inr ⟨y, by simpa only [role, Sum.elim_inr, Bool.not_eq_eq_eq_not,
      Bool.not_false] using h⟩


private theorem role_tailPt (t : M.Tail N) : M.role N (tailPt t) = true := by
  rcases t with ⟨x, hx⟩ | ⟨y, hy⟩
  · simp only [role, tailPt, Sum.map_inl, Sum.elim_inl, hx]
  · simp only [role, tailPt, Sum.map_inr, Sum.elim_inr, hy, Bool.not_false]

private theorem role_headPt (k : M.Head N) : M.role N (headPt k) = false := by
  rcases k with ⟨x, hx⟩ | ⟨y, hy⟩
  · simp only [role, headPt, Sum.map_inl, Sum.elim_inl, hx]
  · simp only [role, headPt, Sum.map_inr, Sum.elim_inr, hy, Bool.not_true]

private theorem tailPt_toTail (p : M.Pt ⊕ N.Pt) (h : M.role N p = true) : tailPt
    (toTail p h) = p := by
  rcases p with x | y <;> rfl

private theorem headPt_toHead (p : M.Pt ⊕ N.Pt) (h : M.role N p = false) : headPt
    (toHead p h) = p := by
  rcases p with x | y <;> rfl

private theorem toTail_tailPt (t : M.Tail N) (h : M.role N (tailPt t) = true) : toTail
    (tailPt t) h = t := by
  rcases t with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl

private theorem toHead_headPt (k : M.Head N) (h : M.role N (headPt k) = false) :
    toHead (headPt k) h = k := by
  rcases k with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl

private theorem tailPt_injective : Function.Injective (tailPt (M := M) (N := N)) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩

private theorem headPt_injective : Function.Injective (headPt (M := M) (N := N)) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩


end OrientedPoints

namespace Components

variable {X Y : Type}

def pairing [DecidableEq X] (μ : X → X) (hμ : ∀ x, μ (μ x) = x) : Components X where
  rel x y := (y == x) || (y == μ x)
  rel_refl x := by simp only [BEq.rfl, Bool.true_or]
  rel_symm x y := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true_iff, beq_iff_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, hμ])
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, hμ])
  rel_trans x y z h₁ h₂ := by
    simp only [Bool.or_eq_true_iff, beq_iff_eq] at h₁ h₂ ⊢
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inr (h₂.trans (congrArg μ h₁))
    · exact Or.inr (h₂.trans h₁)
    · exact Or.inl (h₂.trans ((congrArg μ h₁).trans (hμ x)))
  genus _ := 0
  genus_congr _ _ _ := rfl

def IsPairing (s : Components X) (ρ : X → Bool) : Prop :=
  ∀ p, ∃ q, q ≠ p ∧ ρ q = !ρ p ∧ ∀ z, s.rel p z = true ↔ (z = p ∨ z = q)


private theorem pairing_isPairing [DecidableEq X] (μ : X → X) (hμ : ∀ x, μ (μ x) = x)
    (ρ : X → Bool)
    (hne : ∀ x, μ x ≠ x) (hρ : ∀ x, ρ (μ x) = !ρ x) : IsPairing
        (pairing μ hμ) ρ := fun p =>
  ⟨μ p, hne p, hρ p, fun z => by simp only [pairing, Bool.or_eq_true, beq_iff_eq]⟩

private theorem IsPairing.comap_equiv {s : Components Y} {ρ : Y → Bool} (hs : IsPairing s ρ)
    (e : X ≃ Y)
    (ρ' : X → Bool) (hρ : ∀ x, ρ' x = ρ (e x)) : IsPairing (s.comap e) ρ' := by
  intro p
  obtain ⟨q, hqp, hρq, hq⟩ := hs (e p)
  refine ⟨e.symm q, fun h => hqp (by rw [← h]; simp only [Equiv.apply_symm_apply]),
    by rw [hρ, hρ]; simpa only [Equiv.apply_symm_apply] using hρq,
    fun z => ?_⟩
  rw [comap_rel, hq]
  constructor
  · rintro (h | h)
    · exact Or.inl (e.injective h)
    · exact Or.inr (by rw [← h]; simp only [Equiv.symm_apply_apply])
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by simp only [Equiv.apply_symm_apply])

private theorem IsPairing.sum {s : Components X} {t : Components Y} {ρ : X → Bool}
    {ρ' : Y → Bool}
    (hs : IsPairing s ρ) (ht : IsPairing t ρ') : IsPairing (s.sum t) (Sum.elim ρ ρ') := by
  rintro (p | p)
  · obtain ⟨q, hqp, hρq, hq⟩ := hs p
    refine ⟨.inl q, fun h => hqp (Sum.inl_injective h), hρq, ?_⟩
    rintro (z | z)
    · simp only [sum_rel_inl_inl, hq, Sum.inl.injEq]
    · simp only [sum_rel_inl_inr, Bool.false_eq_true, reduceCtorEq, or_self]
  · obtain ⟨q, hqp, hρq, hq⟩ := ht p
    refine ⟨.inr q, fun h => hqp (Sum.inr_injective h), hρq, ?_⟩
    rintro (z | z)
    · simp only [sum_rel_inr_inl, Bool.false_eq_true, reduceCtorEq, or_self]
    · simp only [sum_rel_inr_inr, hq, Sum.inr.injEq]


def OneInv (s : Components X) (ρ : X → Bool) (L : X → Prop) : Prop :=
  (∀ p, L p → ∃ q, L q ∧ q ≠ p ∧ ρ q = !ρ p ∧ ∀ z,
      L z → (s.rel p z = true ↔ (z = p ∨ z = q))) ∧
  (∀ p, (∃ z, L z ∧ s.rel p z = true) → s.genus p = 0) ∧
  (∀ p, (∀ z, L z → s.rel p z = false) → s.genus p = 1)


private theorem OneInv.glue {s : Components X} {ρ : X → Bool} {L : X → Prop}
    (hs : OneInv s ρ L)
    {a b : X} (ha : L a) (hb : L b) (hab : a ≠ b) (hρ : ρ a ≠ ρ b) :
    OneInv (s.glue a b) ρ (fun z => L z ∧ z ≠ a ∧ z ≠ b) := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨a', ha', ha'a, hρa, ca⟩ := h1 a ha
  obtain ⟨b', hb', hb'b, hρb, cb⟩ := h1 b hb
  have gA : s.genus a = 0 := h2 a ⟨a, ha, s.rel_refl a⟩
  have gB : s.genus b = 0 := h2 b ⟨b, hb, s.rel_refl b⟩
  by_cases hsame : s.rel a b = true
  · have hba : b = a' := ((ca b hb).1 hsame).resolve_left (Ne.symm hab)
    subst hba
    have key : ∀ p z, L z → z ≠ a → z ≠ b → (s.rel p a = true ∨ s.rel p b = true) →
        s.rel p z = false ∧ s.rel a z = false ∧ s.rel b z = false := by
      intro p z hz hza hzb hp
      have haz : s.rel a z = false := Bool.eq_false_iff.2 fun h =>
        ((ca z hz).1 h).elim hza hzb
      have hbz : s.rel b z = false := by rw [← s.rel_congr_left hsame]; exact haz
      refine ⟨?_, haz, hbz⟩
      rcases hp with hp | hp
      · rw [s.rel_congr_left hp]; exact haz
      · rw [s.rel_congr_left hp]; exact hbz
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨hp, hpa, hpb⟩
      have hpa' : s.rel p a = false := Bool.eq_false_iff.2 fun h =>
        ((ca p hp).1 (s.rel_symm' h)).elim hpa hpb
      have hpb' : s.rel p b = false := Bool.eq_false_iff.2 fun h => by
        rw [s.rel_trans p b a h (s.rel_symm' hsame)] at hpa'; exact Bool.false_ne_true hpa'.symm
      obtain ⟨q, hq, hqp, hρq, cq⟩ := h1 p hp
      have hpq := (cq q hq).2 (Or.inr rfl)
      refine ⟨q, ⟨hq, fun h => ?_, fun h => ?_⟩, hqp, hρq, fun z hz => ?_⟩
      · rw [h] at hpq; rw [hpq] at hpa'; exact Bool.false_ne_true hpa'.symm
      · rw [h] at hpq; rw [hpq] at hpb'; exact Bool.false_ne_true hpb'.symm
      · simp only [glue_rel, hpa', hpb', Bool.false_and, Bool.or_false]
        exact cq z hz.1
    · rintro p ⟨z, ⟨hz, hza, hzb⟩, hpz⟩
      have hpab : s.rel p a = false ∧ s.rel p b = false := by
        by_contra hcon
        rw [not_and_or, Bool.not_eq_false, Bool.not_eq_false] at hcon
        obtain ⟨k1, k2, k3⟩ := key p z hz hza hzb hcon
        simp only [glue_rel, k1, k3, Bool.and_false, k2, Bool.or_self, Bool.false_eq_true] at hpz
      simp only [glue_rel, hpab.1, hpab.2, Bool.false_and, Bool.or_false] at hpz
      simp only [glue_genus, hpab.1, hpab.2, Bool.or_false, Bool.false_eq_true, if_false]
      exact h2 p ⟨z, hz, hpz⟩
    · intro p hp
      by_cases hpab : s.rel p a = true ∨ s.rel p b = true
      · have : (s.rel p a || s.rel p b) = true := by simpa only [Bool.or_eq_true] using hpab
        simp only [glue_genus, this, if_true, mergeGenus, hsame, gA]
      · rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hpab
        simp only [glue_genus, hpab.1, hpab.2, Bool.or_false, Bool.false_eq_true, if_false]
        apply h3
        intro z hz
        by_cases hza : z = a
        · rw [hza]; exact hpab.1
        by_cases hzb : z = b
        · rw [hzb]; exact hpab.2
        have := hp z ⟨hz, hza, hzb⟩
        simp only [glue_rel, Bool.or_eq_false_iff] at this
        exact this.1
  · have hab' : s.rel a b = false := by simpa only [Bool.not_eq_true] using hsame
    have ha'b : a' ≠ b := fun h => hsame ((ca b hb).2 (Or.inr h.symm))
    have hb'a : b' ≠ a := fun h => hsame (s.rel_symm' ((cb a ha).2 (Or.inr h.symm)))
    have raa' : s.rel a a' = true := (ca a' ha').2 (Or.inr rfl)
    have rbb' : s.rel b b' = true := (cb b' hb').2 (Or.inr rfl)
    have hab'' : a' ≠ b' := fun h => by
      rw [h] at raa'
      rw [s.rel_trans a b' b raa' (s.rel_symm' rbb')] at hab'
      exact Bool.false_ne_true hab'.symm
    have hρ' : ρ b' = !ρ a' := by
      rw [hρa, hρb]
      cases h1 : ρ a <;> cases h2 : ρ b <;> simp_all only [ne_eq, not_true_eq_false,
          Bool.false_eq_true, not_false_eq_true, forall_exists_index, and_imp, Bool.not_false,
          Bool.not_true, or_true, Bool.true_eq_false]
    have ra'a : s.rel a' a = true := s.rel_symm' raa'
    have rb'b : s.rel b' b = true := s.rel_symm' rbb'
    have ra'b : s.rel a' b = false := by rw [s.rel_congr_left ra'a]; exact hab'
    have rb'a : s.rel b' a = false := by
      rw [s.rel_congr_left rb'b, s.rel_symm]; exact hab'
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨hp, hpa, hpb⟩
      by_cases hpa' : s.rel p a = true
      · have hp' : p = a' := ((ca p hp).1 (s.rel_symm' hpa')).resolve_left hpa
        subst hp'
        refine ⟨b', ⟨hb', hb'a, hb'b⟩, Ne.symm hab'', hρ', fun z hz => ?_⟩
        simp only [glue_rel, ra'a, ra'b, Bool.true_and, Bool.false_and, Bool.or_false]
        rw [s.rel_congr_left ra'a]
        constructor
        · intro h
          simp only [Bool.or_eq_true_iff] at h
          rcases h with h | h
          · exact Or.inl (((ca z hz.1).1 h).resolve_left hz.2.1)
          · exact Or.inr (((cb z hz.1).1 h).resolve_left hz.2.2)
        · rintro (rfl | rfl)
          · simp only [raa', Bool.true_or]
          · simp only [rbb', Bool.or_true]
      by_cases hpb' : s.rel p b = true
      · have hp' : p = b' := ((cb p hp).1 (s.rel_symm' hpb')).resolve_left hpb
        subst hp'
        refine ⟨a', ⟨ha', ha'a, ha'b⟩, hab'', by rw [hρ', Bool.not_not], fun z hz => ?_⟩
        simp only [glue_rel, rb'a, rb'b, Bool.true_and, Bool.false_and, Bool.false_or]
        rw [s.rel_congr_left rb'b]
        constructor
        · intro h
          simp only [Bool.or_eq_true_iff] at h
          rcases h with h | h
          · exact Or.inl (((cb z hz.1).1 h).resolve_left hz.2.2)
          · exact Or.inr (((ca z hz.1).1 h).resolve_left hz.2.1)
        · rintro (rfl | rfl)
          · simp only [rbb', Bool.true_or]
          · simp only [raa', Bool.or_true]
      rw [Bool.not_eq_true] at hpa' hpb'
      obtain ⟨q, hq, hqp, hρq, cq⟩ := h1 p hp
      have hpq := (cq q hq).2 (Or.inr rfl)
      refine ⟨q, ⟨hq, fun h => ?_, fun h => ?_⟩, hqp, hρq, fun z hz => ?_⟩
      · rw [h] at hpq; rw [hpq] at hpa'; exact Bool.false_ne_true hpa'.symm
      · rw [h] at hpq; rw [hpq] at hpb'; exact Bool.false_ne_true hpb'.symm
      · simp only [glue_rel, hpa', hpb', Bool.false_and, Bool.or_false]
        exact cq z hz.1
    · rintro p ⟨z, ⟨hz, hza, hzb⟩, hpz⟩
      by_cases hpab : s.rel p a = true ∨ s.rel p b = true
      · have : (s.rel p a || s.rel p b) = true := by simpa only [Bool.or_eq_true] using hpab
        simp only [glue_genus, this, if_true, mergeGenus, hab', gA, gB, Bool.false_eq_true,
          if_false]
      · rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hpab
        simp only [glue_rel, hpab.1, hpab.2, Bool.false_and, Bool.or_false] at hpz
        simp only [glue_genus, hpab.1, hpab.2, Bool.or_false, Bool.false_eq_true, if_false]
        exact h2 p ⟨z, hz, hpz⟩
    · intro p hp
      by_cases hpa : s.rel p a = true
      · have := hp a' ⟨ha', ha'a, ha'b⟩
        simp only [glue_rel, s.rel_trans p a a' hpa raa', hpa, Bool.true_and, Bool.true_or,
            Bool.true_eq_false] at this
      by_cases hpb : s.rel p b = true
      · have := hp b' ⟨hb', hb'a, hb'b⟩
        simp only [glue_rel, s.rel_trans p b b' hpb rbb', hpb, Bool.true_and, Bool.true_or,
            Bool.true_eq_false] at this
      rw [Bool.not_eq_true] at hpa hpb
      simp only [glue_genus, hpa, hpb, Bool.or_false, Bool.false_eq_true, if_false]
      apply h3
      intro z hz
      by_cases hza : z = a
      · rw [hza]; exact hpa
      by_cases hzb : z = b
      · rw [hzb]; exact hpb
      have := hp z ⟨hz, hza, hzb⟩
      simp only [glue_rel, Bool.or_eq_false_iff] at this
      exact this.1

private theorem OneInv.congr {s : Components X} {ρ : X → Bool} {L L' : X → Prop}
    (hs : OneInv s ρ L)
    (h : ∀ z, L z ↔ L' z) : OneInv s ρ L' := by
  have : L = L' := funext fun z => propext (h z)
  exact this ▸ hs

private theorem rel_glueAll_of_rel (s : Components X) (P : Multiset (X × X)) {x y : X}
    (h : s.rel x y = true) : (s.glueAll P).rel x y = true := by
  induction P using Multiset.induction_on with
  | empty => rw [glueAll_zero]; exact h
  | cons p P ih => rw [glueAll_cons]; exact rel_glue_of_rel _ _ _ ih

private theorem rel_glueAll_of_mem (s : Components X) (P : Multiset (X × X)) {p : X × X}
    (hp : p ∈ P) :
    (s.glueAll P).rel p.1 p.2 = true := by
  induction P using Multiset.induction_on with
  | empty => simp only [Multiset.notMem_zero] at hp
  | cons q P ih =>
    rw [glueAll_cons]
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · simp only [glue_rel, rel_refl, Bool.and_self, Bool.true_or, Bool.or_true]
    · exact rel_glue_of_rel _ _ _ (ih hp)


end Components

namespace OneCob

open OrientedPoints NormalForm Components CategoryTheory MonoidalCategory

structure Hom (M N : OrientedPoints) where
  arc : M.Tail N ≃ M.Head N
  circles : ℕ

variable {M N P : OrientedPoints}


theorem Hom.ext' {f g : Hom M N} (h₁ : f.arc = g.arc) (h₂ : f.circles = g.circles) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl


instance : DecidableEq (Hom M N) := fun f g =>
  decidable_of_iff (f.arc = g.arc ∧ f.circles = g.circles)
    ⟨fun h => Hom.ext' h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

def mate (f : Hom M N) (p : M.Pt ⊕ N.Pt) : M.Pt ⊕ N.Pt :=
  if h : M.role N p = true then headPt (f.arc (toTail p h))
  else tailPt (f.arc.symm (toHead p (by simpa only [Bool.not_eq_true] using h)))


private theorem mate_tailPt (f : Hom M N) (t : M.Tail N) : mate f (tailPt t) = headPt
    (f.arc t) := by
  unfold mate; rw [dif_pos (role_tailPt t), toTail_tailPt]

private theorem mate_headPt (f : Hom M N) (k : M.Head N) : mate f (headPt k) = tailPt
    (f.arc.symm k) := by
  unfold mate; rw [dif_neg (by simp only [role_headPt k, Bool.false_eq_true, not_false_eq_true]),
      toHead_headPt]

private theorem mate_mate (f : Hom M N) (p : M.Pt ⊕ N.Pt) : mate f (mate f p) = p := by
  by_cases h : M.role N p = true
  · rw [← tailPt_toTail p h, mate_tailPt, mate_headPt, Equiv.symm_apply_apply]
  · have h' : M.role N p = false := by simpa only [Bool.not_eq_true] using h
    rw [← headPt_toHead p h', mate_headPt, mate_tailPt, Equiv.apply_symm_apply]

private theorem role_mate (f : Hom M N) (p : M.Pt ⊕ N.Pt) : M.role N
    (mate f p) = !M.role N p := by
  by_cases h : M.role N p = true
  · rw [← tailPt_toTail p h, mate_tailPt]; simp only [role_headPt, role_tailPt, Bool.not_true]
  · have h' : M.role N p = false := by simpa only [Bool.not_eq_true] using h
    rw [← headPt_toHead p h', mate_headPt]; simp only [role_tailPt, role_headPt, Bool.not_false]

private theorem mate_ne (f : Hom M N) (p : M.Pt ⊕ N.Pt) : mate f p ≠ p := fun h => by
  have := role_mate f p
  rw [h] at this
  cases hr : M.role N p <;> simp only [hr, Bool.not_false, Bool.false_eq_true, Bool.not_true,
      Bool.true_eq_false] at this


def IsOneManifold (M N : OrientedPoints) (F : NormalForm M.Pt N.Pt) : Prop :=
  IsPairing F.part (M.role N) ∧ (∀ p, F.part.genus p = 0) ∧ (∀ k ∈ F.closed, k = 1)

def toNF (f : Hom M N) : NormalForm M.Pt N.Pt :=
  NormalForm.mk (Components.pairing (mate f) (mate_mate f)) (Multiset.replicate f.circles 1)


private theorem isOneManifold_toNF (f : Hom M N) : IsOneManifold M N (toNF f) :=
  ⟨pairing_isPairing (mate f) (mate_mate f) (M.role N) (mate_ne f) (role_mate f), fun _ => rfl,
    fun _ hk => Multiset.eq_of_mem_replicate hk⟩

private theorem partner_exists (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (p : M.Pt ⊕ N.Pt) : ∃! q, q ≠ p ∧ F.part.rel p q = true := by
  obtain ⟨q, hqp, -, hq⟩ := hF.1 p
  exact ⟨q, ⟨hqp, (hq q).2 (Or.inr rfl)⟩, fun q' h => ((hq q').1 h.2).resolve_left h.1⟩

private theorem toNF_rel (f : Hom M N) (x y : M.Pt ⊕ N.Pt) :
    (toNF f).part.rel x y = true ↔ (y = x ∨ y = mate f x) := by
  simp only [toNF, pairing, Bool.or_eq_true, beq_iff_eq]


def partner (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F) (p : M.Pt ⊕ N.Pt) :
    M.Pt ⊕ N.Pt :=
  Fintype.choose (fun q => q ≠ p ∧ F.part.rel p q = true) (partner_exists F hF p)


private theorem partner_spec (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (p : M.Pt ⊕ N.Pt) :
    partner F hF p ≠ p ∧ F.part.rel p (partner F hF p) = true :=
  Fintype.choose_spec (fun q => q ≠ p ∧ F.part.rel p q = true) (partner_exists F hF p)

private theorem partner_eq (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    {p q : M.Pt ⊕ N.Pt}
    (hqp : q ≠ p) (hr : F.part.rel p q = true) : partner F hF p = q := by
  obtain ⟨q₀, -, -, hq₀⟩ := hF.1 p
  have h1 := ((hq₀ _).1 (partner_spec F hF p).2).resolve_left (partner_spec F hF p).1
  have h2 := ((hq₀ q).1 hr).resolve_left hqp
  rw [h1, h2]

private theorem role_partner (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (p : M.Pt ⊕ N.Pt) :
    M.role N (partner F hF p) = !M.role N p := by
  obtain ⟨q, hqp, hρ, hq⟩ := hF.1 p
  rw [partner_eq F hF hqp ((hq q).2 (Or.inr rfl)), hρ]

private theorem partner_partner (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (p : M.Pt ⊕ N.Pt) :
    partner F hF (partner F hF p) = p :=
  partner_eq F hF (partner_spec F hF p).1.symm (F.part.rel_symm' (partner_spec F hF p).2)


def ofNF (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F) : Hom M N where
  arc :=
    { toFun := fun t => toHead (partner F hF (tailPt t))
        (by rw [role_partner, role_tailPt]; rfl)
      invFun := fun k => toTail (partner F hF (headPt k))
        (by rw [role_partner, role_headPt]; rfl)
      left_inv := fun t => by
        apply tailPt_injective
        rw [tailPt_toTail, headPt_toHead, partner_partner]
      right_inv := fun k => by
        apply headPt_injective
        rw [headPt_toHead, tailPt_toTail, partner_partner] }
  circles := Multiset.card F.closed


private theorem headPt_ofNF_arc (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (t : M.Tail N) :
    headPt ((ofNF F hF).arc t) = partner F hF (tailPt t) := headPt_toHead _ _

private theorem tailPt_ofNF_arc_symm (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (k : M.Head N) : tailPt ((ofNF F hF).arc.symm k) = partner F hF (headPt k) :=
  tailPt_toTail _ _

private theorem mate_ofNF (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F)
    (p : M.Pt ⊕ N.Pt) :
    mate (ofNF F hF) p = partner F hF p := by
  by_cases h : M.role N p = true
  · rw [← tailPt_toTail p h, mate_tailPt, headPt_ofNF_arc]
  · have h' : M.role N p = false := by simpa only [Bool.not_eq_true] using h
    rw [← headPt_toHead p h', mate_headPt, tailPt_ofNF_arc_symm]

private theorem toNF_ofNF (F : NormalForm M.Pt N.Pt) (hF : IsOneManifold M N F) :
    toNF (ofNF F hF) = F := by
  apply NormalForm.ext'
  · apply Components.ext'
    · funext x y
      obtain ⟨q, hqp, -, hq⟩ := hF.1 x
      have hpq : partner F hF x = q := partner_eq F hF hqp ((hq q).2 (Or.inr rfl))
      apply Bool.eq_iff_iff.2
      rw [toNF_rel, mate_ofNF, hpq, hq y]
    · funext x; exact (hF.2.1 x).symm
  · exact (Multiset.eq_replicate.2 ⟨rfl, hF.2.2⟩).symm

private theorem ofNF_toNF (f : Hom M N) : ofNF (toNF f) (isOneManifold_toNF f) = f := by
  apply Hom.ext'
  · ext t
    apply headPt_injective
    rw [headPt_ofNF_arc, ← mate_tailPt]
    exact partner_eq _ _ (mate_ne f _) ((toNF_rel f _ _).2 (Or.inr rfl))
  · simp only [ofNF, toNF, Multiset.card_replicate]

private theorem ofNF_congr {F G : NormalForm M.Pt N.Pt} (h : F = G) (hF : IsOneManifold M N F)
    (hG : IsOneManifold M N G) : ofNF F hF = ofNF G hG := by
  subst h; rfl

private theorem toNF_injective : Function.Injective (toNF (M := M) (N := N)) := fun f g h => by
  rw [← ofNF_toNF f, ← ofNF_toNF g]
  exact ofNF_congr h _ _

private theorem isOneManifold_ofEquiv (e : M.Pt ≃ N.Pt) (he : ∀ x, N.sign (e x) = M.sign x) :
    IsOneManifold M N (ofEquiv e) := by
  refine ⟨?_, fun _ => rfl, fun _ h => by simp only [ofEquiv, Multiset.notMem_zero] at h⟩
  rintro (x | y)
  · refine ⟨.inr (e x), Sum.inr_ne_inl, by simp only [role, Sum.elim_inr, he, Sum.elim_inl],
      ?_⟩
    rintro (z | z)
    · simp only [ofEquiv, ker_rel, Sum.elim_inl, id, beq_iff_eq, Sum.inl.injEq, reduceCtorEq,
        or_false]
      exact eq_comm
    · simp only [ofEquiv, ker_rel, Sum.elim_inl, Sum.elim_inr, id, beq_iff_eq, Sum.inr.injEq,
        reduceCtorEq, false_or]
      rw [Equiv.eq_symm_apply]
      exact eq_comm
  · refine ⟨.inl (e.symm y), Sum.inl_ne_inr, by simp only [role, Sum.elim_inl, ← he (e.symm y),
      Equiv.apply_symm_apply, Sum.elim_inr, Bool.not_not], ?_⟩
    rintro (z | z)
    · simp only [ofEquiv, ker_rel, Sum.elim_inl, Sum.elim_inr, id, beq_iff_eq, Sum.inl.injEq,
        reduceCtorEq, false_or]
      exact eq_comm
    · simp only [ofEquiv, ker_rel, Sum.elim_inr, beq_iff_eq, Sum.inr.injEq, reduceCtorEq,
        or_false, EmbeddingLike.apply_eq_iff_eq]
      exact eq_comm

private theorem isOneManifold_tensor {M' N' : OrientedPoints} {F : NormalForm M.Pt N.Pt}
    {G : NormalForm M'.Pt N'.Pt} (hF : IsOneManifold M N F) (hG : IsOneManifold M' N' G) :
    IsOneManifold (M.disjUnion M') (N.disjUnion N') (NormalForm.tensor F G) := by
  refine ⟨(hF.1.sum hG.1).comap_equiv shuffleEquiv _ ?_, ?_, ?_⟩
  · rintro ((x | x) | (y | y)) <;> rfl
  · rintro ((x | x) | (y | y))
    · exact hF.2.1 _
    · exact hG.2.1 _
    · exact hF.2.1 _
    · exact hG.2.1 _
  · intro k hk
    rcases Multiset.mem_add.1 hk with hk | hk
    · exact hF.2.2 k hk
    · exact hG.2.2 k hk


def Live (S : Finset N.Pt) (z : (M.Pt ⊕ N.Pt) ⊕ (N.Pt ⊕ P.Pt)) : Prop :=
  ∀ y ∈ S, z ≠ .inl (.inr y) ∧ z ≠ .inr (.inl y)


private theorem isOneManifold_comp {F : NormalForm M.Pt N.Pt} {G : NormalForm N.Pt P.Pt}
    (hF : IsOneManifold M N F) (hG : IsOneManifold N P G) :
    IsOneManifold M P (NormalForm.comp F G) := by
  set ρ : (M.Pt ⊕ N.Pt) ⊕ (N.Pt ⊕ P.Pt) → Bool := Sum.elim (M.role N)
      (N.role P) with hρdef
  have inv : ∀ S : Finset N.Pt, OneInv ((F.part.sum G.part).glueAll
      (S.val.map fun y => (.inl (.inr y), .inr (.inl y)))) ρ (Live S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.empty_val, Multiset.map_zero, glueAll_zero]
      have hp := hF.1.sum hG.1
      refine ⟨fun p _ => ?_, fun p _ => ?_, fun p hp' => ?_⟩
      · obtain ⟨q, hqp, hρq, hq⟩ := hp p
        exact ⟨q, fun y hy => by simp only [notMem_empty] at hy, hqp, hρq, fun z _ => hq z⟩
      · rcases p with p | p
        · exact hF.2.1 p
        · exact hG.2.1 p
      · have := hp' p (fun y hy => by simp only [notMem_empty] at hy)
        rw [Components.rel_refl] at this
        exact (Bool.false_ne_true this.symm).elim
    | insert y S hy ih =>
      rw [Finset.insert_val_of_notMem hy, Multiset.map_cons, glueAll_cons]
      refine (ih.glue (a := .inl (.inr y)) (b := .inr (.inl y)) ?_ ?_ ?_ ?_).congr ?_
      · intro y' hy'
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [Sum.inl.injEq, Sum.inr.injEq] at h; exact hy (h ▸ hy')
        · cases h
      · intro y' hy'
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h
        · simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact hy (h ▸ hy')
      · exact Sum.inl_ne_inr
      · simp only [hρdef, role, Sum.elim_inl, Sum.elim_inr, ne_eq, Bool.not_eq_eq_eq_not,
          Bool.eq_not_self, not_false_eq_true]
      · intro z
        simp only [Live, Finset.mem_insert, forall_eq_or_imp]
        tauto
  have hfin := inv Finset.univ
  have hlive : ∀ z, Live (M := M) (P := P)
      (Finset.univ : Finset N.Pt) z ↔ isOuter z = true := by
    rintro ((x | y) | (y | x)) <;> simp only [Live, mem_univ, ne_eq, Sum.inl.injEq, reduceCtorEq,
        not_false_eq_true, and_self, imp_self, implies_true, isOuter, Sum.inr.injEq, and_true,
        forall_const, forall_eq', Bool.false_eq_true, true_and]
  replace hfin := hfin.congr hlive
  obtain ⟨h1, h2, h3⟩ := hfin
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hpo : isOuter (outer (B := N.Pt) p) = true := by rcases p with p | p <;> rfl
    obtain ⟨q, hq, hqp, hρq, cq⟩ := h1 (outer p) hpo
    have hq' : ∃ q', outer q' = q := by
      rcases q with ((x | y) | (y | x))
      · exact ⟨.inl x, rfl⟩
      · cases hq
      · cases hq
      · exact ⟨.inr x, rfl⟩
    obtain ⟨q', rfl⟩ := hq'
    have hρo : ∀ r, ρ (outer (B := N.Pt) r) = M.role P r := by rintro (r | r) <;> rfl
    refine ⟨q', fun h => hqp (h ▸ rfl), by rw [← hρo, ← hρo, hρq], fun z => ?_⟩
    have hz : isOuter (outer (B := N.Pt) z) = true := by rcases z with z | z <;> rfl
    have houter : Function.Injective (outer (A := M.Pt) (B := N.Pt) (C := P.Pt)) := by
      rintro (a | a) (b | b) h <;> simp only [outer, Sum.elim_inl, Sum.inl.injEq, Sum.elim_inr,
          reduceCtorEq, Sum.inr.injEq] at h <;> simp only [h]
    exact (cq _ hz).trans (by rw [houter.eq_iff, houter.eq_iff])
  · intro p
    exact h2 _ ⟨outer p, by rcases p with p | p <;> rfl, Components.rel_refl _ _⟩
  · intro k hk
    rcases Multiset.mem_add.1 hk with hk | hk
    · rcases Multiset.mem_add.1 hk with hk | hk
      · exact hF.2.2 k hk
      · exact hG.2.2 k hk
    · obtain ⟨K, hK, hkK⟩ := Multiset.mem_sum.1 hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hK
      rw [Multiset.mem_singleton] at hkK
      rw [hkK, Components.sup_cls]
      apply h3
      intro z hz
      cases hxz : (glued F G).rel x z
      · exact hxz
      · have := (Finset.mem_filter.1 hx).2 z hxz
        rw [hz] at this
        exact (Bool.false_ne_true this.symm).elim


end OneCob

namespace OrientedPoints

open OneCob NormalForm CategoryTheory MonoidalCategory

instance : Category OrientedPoints where
  Hom := OneCob.Hom
  id M := ofNF (ofEquiv (Equiv.refl M.Pt)) (isOneManifold_ofEquiv (Equiv.refl _) (fun _ => rfl))
  comp f g := ofNF (NormalForm.comp (toNF f) (toNF g))
    (isOneManifold_comp (isOneManifold_toNF f) (isOneManifold_toNF g))
  id_comp f := toNF_injective (by simp only [toNF_ofNF, id_comp'])
  comp_id f := toNF_injective (by simp only [toNF_ofNF, comp_id'])
  assoc f g h := toNF_injective (by simp only [toNF_ofNF, comp_assoc])

instance (M N : OrientedPoints) : DecidableEq (M ⟶ N) := inferInstanceAs (DecidableEq (Hom M N))


@[simp] theorem toNF_comp {M N P : OrientedPoints} (f : M ⟶ N) (g : N ⟶ P) :
    toNF (f ≫ g) = NormalForm.comp (toNF f) (toNF g) := toNF_ofNF _ _

@[simp] theorem toNF_id (M : OrientedPoints) : toNF (𝟙 M) = ofEquiv (Equiv.refl M.Pt) :=
  toNF_ofNF _ _


def toCircleSet : OrientedPoints ⥤ CircleSet where
  obj M := ⟨M.Pt⟩
  map f := toNF f
  map_id M := toNF_id M
  map_comp f g := toNF_comp f g

instance : toCircleSet.Faithful := ⟨fun h => toNF_injective h⟩

def isoOfEquiv {M N : OrientedPoints} (e : M.Pt ≃ N.Pt) (he : ∀ x, N.sign (e x) = M.sign x) :
    M ≅ N where
  hom := ofNF (ofEquiv e) (isOneManifold_ofEquiv e he)
  inv := ofNF (ofEquiv e.symm) (isOneManifold_ofEquiv e.symm (fun y => by
    rw [← he (e.symm y), Equiv.apply_symm_apply]))
  hom_inv_id := toNF_injective (by
    rw [toNF_comp, toNF_ofNF, toNF_ofNF, toNF_id, ofEquiv_comp_ofEquiv, Equiv.self_trans_symm])
  inv_hom_id := toNF_injective (by
    rw [toNF_comp, toNF_ofNF, toNF_ofNF, toNF_id, ofEquiv_comp_ofEquiv, Equiv.symm_trans_self])

instance : MonoidalCategoryStruct OrientedPoints where
  tensorObj M N := M.disjUnion N
  whiskerLeft M _ _ f := ofNF (NormalForm.tensor (ofEquiv (Equiv.refl M.Pt)) (toNF f))
    (isOneManifold_tensor (isOneManifold_ofEquiv _ (fun _ => rfl)) (isOneManifold_toNF f))
  whiskerRight f N := ofNF (NormalForm.tensor (toNF f) (ofEquiv (Equiv.refl N.Pt)))
    (isOneManifold_tensor (isOneManifold_toNF f) (isOneManifold_ofEquiv _ (fun _ => rfl)))
  tensorHom f g := ofNF (NormalForm.tensor (toNF f) (toNF g))
    (isOneManifold_tensor (isOneManifold_toNF f) (isOneManifold_toNF g))
  tensorUnit := unitPts
  associator M N P := isoOfEquiv (Equiv.sumAssoc M.Pt N.Pt P.Pt) (by rintro ((x | y) | z) <;> rfl)
  leftUnitor M := isoOfEquiv (Equiv.emptySum Empty M.Pt) (by rintro (e | x); exact e.elim; rfl)
  rightUnitor M := isoOfEquiv (Equiv.sumEmpty M.Pt Empty) (by rintro (x | e); rfl; exact e.elim)

def inducingData : Monoidal.InducingFunctorData toCircleSet where
  μIso M N := Iso.refl _
  whiskerLeft_eq M {Y₁ Y₂} f := by
    show toCircleSet.map (M ◁ f) = NormalForm.comp (ofEquiv (Equiv.refl (M.Pt ⊕ Y₁.Pt)))
      (NormalForm.comp (NormalForm.tensor (ofEquiv (Equiv.refl M.Pt)) (toNF f))
        (ofEquiv (Equiv.refl (M.Pt ⊕ Y₂.Pt))))
    rw [comp_id', id_comp']
    exact toNF_ofNF _ _
  whiskerRight_eq {X₁ X₂} f N := by
    show toCircleSet.map (f ▷ N) = NormalForm.comp (ofEquiv (Equiv.refl (X₁.Pt ⊕ N.Pt)))
      (NormalForm.comp (NormalForm.tensor (toNF f) (ofEquiv (Equiv.refl N.Pt)))
        (ofEquiv (Equiv.refl (X₂.Pt ⊕ N.Pt))))
    rw [comp_id', id_comp']
    exact toNF_ofNF _ _
  tensorHom_eq {X₁ Y₁ X₂ Y₂} f g := by
    show toCircleSet.map (f ⊗ₘ g) = NormalForm.comp (ofEquiv (Equiv.refl (X₁.Pt ⊕ X₂.Pt)))
      (NormalForm.comp (NormalForm.tensor (toNF f) (toNF g))
        (ofEquiv (Equiv.refl (Y₁.Pt ⊕ Y₂.Pt))))
    rw [comp_id', id_comp']
    exact toNF_ofNF _ _
  εIso := Iso.refl _
  associator_eq M N P := by
    show toCircleSet.map (α_ M N P).hom =
      NormalForm.comp (NormalForm.comp (ofEquiv (Equiv.refl ((M.Pt ⊕ N.Pt) ⊕ P.Pt)))
        (NormalForm.tensor (ofEquiv (Equiv.refl (M.Pt ⊕ N.Pt))) (ofEquiv (Equiv.refl P.Pt))))
        (NormalForm.comp (ofEquiv (Equiv.sumAssoc M.Pt N.Pt P.Pt))
          (NormalForm.comp (NormalForm.tensor (ofEquiv (Equiv.refl M.Pt))
            (ofEquiv (Equiv.refl (N.Pt ⊕ P.Pt)))) (ofEquiv
                (Equiv.refl (M.Pt ⊕ (N.Pt ⊕ P.Pt))))))
    rw [show toCircleSet.map (α_ M N P).hom = ofEquiv (Equiv.sumAssoc M.Pt N.Pt P.Pt) from
      toNF_ofNF _ _]
    simp only [tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with (x | y) | z <;> rfl
  leftUnitor_eq M := by
    show toCircleSet.map (λ_ M).hom =
      NormalForm.comp (NormalForm.comp (ofEquiv (Equiv.refl (Empty ⊕ M.Pt)))
        (NormalForm.tensor (ofEquiv (Equiv.refl Empty)) (ofEquiv (Equiv.refl M.Pt))))
        (ofEquiv (Equiv.emptySum Empty M.Pt))
    rw [show toCircleSet.map (λ_ M).hom = ofEquiv (Equiv.emptySum Empty M.Pt) from
      toNF_ofNF _ _]
    simp only [tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with e | x
    · exact e.elim
    · rfl
  rightUnitor_eq M := by
    show toCircleSet.map (ρ_ M).hom =
      NormalForm.comp (NormalForm.comp (ofEquiv (Equiv.refl (M.Pt ⊕ Empty)))
        (NormalForm.tensor (ofEquiv (Equiv.refl M.Pt)) (ofEquiv (Equiv.refl Empty))))
        (ofEquiv (Equiv.sumEmpty M.Pt Empty))
    rw [show toCircleSet.map (ρ_ M).hom = ofEquiv (Equiv.sumEmpty M.Pt Empty) from
      toNF_ofNF _ _]
    simp only [tensor_ofEquiv, ofEquiv_comp_ofEquiv]
    congr 1
    ext x
    rcases x with x | e
    · rfl
    · exact e.elim

instance : MonoidalCategory OrientedPoints := Monoidal.induced toCircleSet inducingData

instance : toCircleSet.Monoidal := Monoidal.fromInducedMonoidal toCircleSet inducingData

def braidIso (M N : OrientedPoints) : M ⊗ N ≅ N ⊗ M :=
  isoOfEquiv (Equiv.sumComm M.Pt N.Pt) (by rintro (x | y) <;> rfl)


private theorem braidIso_compat (M N : OrientedPoints) :
    Functor.LaxMonoidal.μ toCircleSet M N ≫ toCircleSet.map (braidIso M N).hom =
      (β_ (toCircleSet.obj M) (toCircleSet.obj N)).hom ≫
        Functor.LaxMonoidal.μ toCircleSet N M := by
  show NormalForm.comp (ofEquiv (Equiv.refl (M.Pt ⊕ N.Pt))) (toCircleSet.map (braidIso M N).hom) =
    NormalForm.comp (ofEquiv (Equiv.sumComm M.Pt N.Pt)) (ofEquiv (Equiv.refl (N.Pt ⊕ M.Pt)))
  rw [show toCircleSet.map (braidIso M N).hom = ofEquiv (Equiv.sumComm M.Pt N.Pt) from
    toNF_ofNF _ _]
  exact (id_comp' _).trans (comp_id' _).symm


instance : BraidedCategory OrientedPoints :=
  BraidedCategory.ofFaithful toCircleSet braidIso braidIso_compat

instance : toCircleSet.Braided where
  braided M N := braidIso_compat M N

instance : SymmetricCategory OrientedPoints := SymmetricCategory.ofFaithful toCircleSet

end OrientedPoints

namespace NormalForm

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C]


omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem comp_part_rel [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C]
    (F : NormalForm A B) (G : NormalForm B C) (x y : A ⊕ C) :
    (comp F G).part.rel x y = (glued F G).rel (outer x) (outer y) := rfl





omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C] in
private theorem glued_rel_inl (F : NormalForm A B) (G : NormalForm B C) {u v : A ⊕ B}
    (h : F.part.rel u v = true) : (glued F G).rel (.inl u) (.inl v) = true :=
  Components.rel_glueAll_of_rel _ _ h

omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C] in
private theorem glued_rel_inr (F : NormalForm A B) (G : NormalForm B C) {u v : B ⊕ C}
    (h : G.part.rel u v = true) : (glued F G).rel (.inr u) (.inr v) = true :=
  Components.rel_glueAll_of_rel _ _ h

omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C] in
private theorem glued_rel_mid (F : NormalForm A B) (G : NormalForm B C) (b : B) :
    (glued F G).rel (.inl (.inr b)) (.inr (.inl b)) = true :=
  Components.rel_glueAll_of_mem _ _
    (p := ((Sum.inl (Sum.inr b) : (A ⊕ B) ⊕ (B ⊕ C)),
        (Sum.inr (Sum.inl b) : (A ⊕ B) ⊕ (B ⊕ C))))
    (Multiset.mem_map.2 ⟨b, Finset.mem_univ _, rfl⟩)


end NormalForm

namespace OrientedPoints

open OneCob NormalForm Components CategoryTheory MonoidalCategory

def coevNF {P Q : Type} [DecidableEq P] (e : P ≃ Q) : NormalForm Empty (P ⊕ Q) :=
  ⟨ker (Sum.elim (fun x => x.elim) (Sum.elim id e.symm)), 0⟩

def evNF {P Q : Type} [DecidableEq P] (e : P ≃ Q) : NormalForm (Q ⊕ P) Empty :=
  ⟨ker (Sum.elim (Sum.elim e.symm id) (fun x => x.elim)), 0⟩


private theorem isOneManifold_coev (M N : OrientedPoints) (e : M.Pt ≃ N.Pt)
    (he : ∀ x, N.sign (e x) = !M.sign x) :
    IsOneManifold unitPts (M.disjUnion N) (coevNF e) := by
  refine ⟨?_, fun _ => rfl, fun _ h => by simp only [coevNF, Multiset.notMem_zero] at h⟩
  rintro (x | (m | n))
  · exact x.elim
  · refine ⟨.inr (.inr (e m)), by simp only [ne_eq, Sum.inr.injEq, reduceCtorEq,
      not_false_eq_true], by simp only [role, disjUnion, Sum.elim_inr, he, Bool.not_not,
      Sum.elim_inl], ?_⟩
    rintro (x | (m' | n'))
    · exact x.elim
    · simp only [coevNF, ker_rel, Sum.elim_inr, Sum.elim_inl, id, beq_iff_eq, Sum.inr.injEq,
        Sum.inl.injEq, reduceCtorEq, or_false]
      exact eq_comm
    · simp only [coevNF, ker_rel, Sum.elim_inr, Sum.elim_inl, id, beq_iff_eq, Sum.inr.injEq,
        reduceCtorEq, false_or]
      rw [Equiv.eq_symm_apply]
      exact eq_comm
  · have hn : N.sign n = !M.sign (e.symm n) := by rw [← he, Equiv.apply_symm_apply]
    refine ⟨.inr (.inl (e.symm n)), by simp only [ne_eq, Sum.inr.injEq, reduceCtorEq,
        not_false_eq_true], by simp only [role, disjUnion, Sum.elim_inr, Sum.elim_inl, hn,
        Bool.not_not], ?_⟩
    rintro (x | (m' | n'))
    · exact x.elim
    · simp only [coevNF, ker_rel, Sum.elim_inr, Sum.elim_inl, id, beq_iff_eq, Sum.inr.injEq,
        Sum.inl.injEq, reduceCtorEq, false_or]
      exact eq_comm
    · simp only [coevNF, ker_rel, Sum.elim_inr, beq_iff_eq, Sum.inr.injEq, reduceCtorEq,
        or_false, EmbeddingLike.apply_eq_iff_eq]
      exact eq_comm

private theorem isOneManifold_ev (M N : OrientedPoints) (e : M.Pt ≃ N.Pt)
    (he : ∀ x, N.sign (e x) = !M.sign x) :
    IsOneManifold (N.disjUnion M) unitPts (evNF e) := by
  refine ⟨?_, fun _ => rfl, fun _ h => by simp only [evNF, Multiset.notMem_zero] at h⟩
  rintro ((n | m) | x)
  · have hn : N.sign n = !M.sign (e.symm n) := by rw [← he, Equiv.apply_symm_apply]
    refine ⟨.inl (.inr (e.symm n)), by simp only [ne_eq, Sum.inl.injEq, reduceCtorEq,
        not_false_eq_true], by simp only [role, disjUnion, Sum.elim_inl, Sum.elim_inr, hn,
        Bool.not_not], ?_⟩
    rintro ((n' | m') | x)
    · simp only [evNF, ker_rel, Sum.elim_inl, beq_iff_eq, Sum.inl.injEq, reduceCtorEq,
        or_false, EmbeddingLike.apply_eq_iff_eq]
      exact eq_comm
    · simp only [evNF, ker_rel, Sum.elim_inl, Sum.elim_inr, id, beq_iff_eq, Sum.inl.injEq,
        reduceCtorEq, false_or]
      exact ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩
    · exact x.elim
  · refine ⟨.inl (.inl (e m)), by simp only [ne_eq, Sum.inl.injEq, reduceCtorEq,
      not_false_eq_true], by simp only [role, disjUnion, Sum.elim_inl, he, Sum.elim_inr], ?_⟩
    rintro ((n' | m') | x)
    · simp only [evNF, ker_rel, Sum.elim_inl, Sum.elim_inr, id, beq_iff_eq, Sum.inl.injEq,
        reduceCtorEq, false_or]
      rw [Equiv.eq_symm_apply]
      exact eq_comm
    · simp only [evNF, ker_rel, Sum.elim_inl, Sum.elim_inr, id, beq_iff_eq, Sum.inl.injEq,
        reduceCtorEq, or_false]
      exact ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩
    · exact x.elim
  · exact x.elim



@[simp] theorem toNF_whiskerLeft (M : OrientedPoints) {N N' : OrientedPoints} (f : N ⟶ N') :
    toNF (M ◁ f) = NormalForm.tensor (ofEquiv (Equiv.refl M.Pt)) (toNF f) := toNF_ofNF _ _

@[simp] theorem toNF_whiskerRight {M M' : OrientedPoints} (f : M ⟶ M') (N : OrientedPoints) :
    toNF (f ▷ N) = NormalForm.tensor (toNF f) (ofEquiv (Equiv.refl N.Pt)) := toNF_ofNF _ _

@[simp] theorem toNF_associator_hom (M N P : OrientedPoints) :
    toNF (α_ M N P).hom = ofEquiv (Equiv.sumAssoc M.Pt N.Pt P.Pt) := toNF_ofNF _ _

@[simp] theorem toNF_associator_inv (M N P : OrientedPoints) :
    toNF (α_ M N P).inv = ofEquiv (Equiv.sumAssoc M.Pt N.Pt P.Pt).symm := toNF_ofNF _ _

@[simp] theorem toNF_leftUnitor_hom (M : OrientedPoints) :
    toNF (λ_ M).hom = ofEquiv (Equiv.emptySum Empty M.Pt) := toNF_ofNF _ _

@[simp] theorem toNF_leftUnitor_inv (M : OrientedPoints) :
    toNF (λ_ M).inv = ofEquiv (Equiv.emptySum Empty M.Pt).symm := toNF_ofNF _ _

@[simp] theorem toNF_rightUnitor_hom (M : OrientedPoints) :
    toNF (ρ_ M).hom = ofEquiv (Equiv.sumEmpty M.Pt Empty) := toNF_ofNF _ _

@[simp] theorem toNF_rightUnitor_inv (M : OrientedPoints) :
    toNF (ρ_ M).inv = ofEquiv (Equiv.sumEmpty M.Pt Empty).symm := toNF_ofNF _ _



private theorem hom_eq_of_rel {X Y : OrientedPoints} (f g : X ⟶ Y)
    (h : ∀ p, ∃ q, q ≠ p ∧ (toNF f).part.rel p q = true ∧ (toNF g).part.rel p q = true)
    (hc : Multiset.card (toNF f).closed = Multiset.card (toNF g).closed) : f = g := by
  apply Hom.ext'
  · ext t
    apply headPt_injective
    rw [← mate_tailPt, ← mate_tailPt]
    obtain ⟨q, hqp, hf, hg⟩ := h (tailPt t)
    rw [← ((toNF_rel f _ _).1 hf).resolve_left hqp, ← ((toNF_rel g _ _).1 hg).resolve_left hqp]
  · simpa only [toNF, Multiset.card_replicate] using hc

private theorem eq_of_toNF {X Y : OrientedPoints} (f g : X ⟶ Y) (F G : NormalForm X.Pt Y.Pt)
    (hf : toNF f = F) (hg : toNF g = G)
    (h : ∀ p, ∃ q, q ≠ p ∧ F.part.rel p q = true ∧ G.part.rel p q = true)
    (hc : Multiset.card F.closed = Multiset.card G.closed) : f = g := by
  subst hf hg
  exact hom_eq_of_rel f g h hc

private theorem zigzag_left (M N : OrientedPoints) (e : M.Pt ≃ N.Pt) (he : ∀ x,
    N.sign (e x) = !M.sign x) :
    ofNF (coevNF e) (isOneManifold_coev M N e he) ▷ M ≫ (α_ M N M).hom ≫
      M ◁ ofNF (evNF e) (isOneManifold_ev M N e he) = (λ_ M).hom ≫ (ρ_ M).inv := by
  set A := NormalForm.tensor (coevNF e) (ofEquiv (Equiv.refl M.Pt)) with hA
  set B := NormalForm.map (Equiv.sumAssoc M.Pt N.Pt M.Pt).symm (Equiv.refl (M.Pt ⊕ Empty))
    (NormalForm.tensor (ofEquiv (Equiv.refl M.Pt)) (evNF e)) with hB
  have a1 : ∀ m, A.part.rel (.inl (.inr m)) (.inr (.inr m)) = true := fun m => by
    simp only [hA, NormalForm.tensor, ofEquiv, Equiv.refl_symm, Equiv.coe_refl, Multiset.add_zero,
        comap_rel, shuffle, sum_rel_inr_inr, ker_rel, Sum.elim_inl, id_eq, Sum.elim_inr, BEq.rfl]
  have a2 : ∀ m, A.part.rel (.inr (.inl (.inr (e m))))
      (.inr (.inl (.inl m))) = true := fun m => by
    simp only [hA, NormalForm.tensor, coevNF, Multiset.zero_add, comap_rel, shuffle,
        sum_rel_inl_inl, ker_rel, Sum.elim_inr, Equiv.symm_apply_apply, Sum.elim_inl, id_eq,
        BEq.rfl]
  have b1 : ∀ m, B.part.rel (.inl (.inr m)) (.inl (.inl (.inr (e m)))) = true := fun m => by
    simp only [hB, NormalForm.map, NormalForm.tensor, evNF, Multiset.add_zero, Equiv.symm_symm,
        Equiv.refl_symm, Equiv.coe_refl, comap_rel, Sum.map_inl, Equiv.sumAssoc_apply_inr,
        Equiv.sumAssoc_apply_inl_inr, shuffle, sum_rel_inr_inr, ker_rel, Sum.elim_inl, Sum.elim_inr,
        id_eq, Equiv.symm_apply_apply, BEq.rfl]
  have b2 : ∀ m, B.part.rel (.inl (.inl (.inl m))) (.inr (.inl m)) = true := fun m => by
    simp only [hB, NormalForm.map, NormalForm.tensor, ofEquiv, Equiv.refl_symm, Equiv.coe_refl,
        Multiset.zero_add, Equiv.symm_symm, comap_rel, Sum.map_inl, Equiv.sumAssoc_apply_inl_inl,
        Sum.map_inr, id_eq, shuffle, sum_rel_inl_inl, ker_rel, Sum.elim_inl, Sum.elim_inr, BEq.rfl]
  have chain : ∀ m, ∀ z ∈
      [(.inl (.inl (.inr m)) : ((Empty ⊕ M.Pt) ⊕ ((M.Pt ⊕ N.Pt) ⊕ M.Pt)) ⊕
      (((M.Pt ⊕ N.Pt) ⊕ M.Pt) ⊕ (M.Pt ⊕ Empty))), .inl (.inr (.inr m)), .inr (.inl
          (.inr m)),
      .inr (.inl (.inl (.inr (e m)))), .inl (.inr (.inl (.inr (e m)))), .inl (.inr (.inl (.inl m))),
      .inr (.inl (.inl (.inl m))), .inr (.inr (.inl m))],
      (glued A B).rel (.inl (.inl (.inr m))) z = true := by
    intro m
    have T := (glued A B).rel_trans
    have S := fun {x y} h => (glued A B).rel_symm' (x := x) (y := y) h
    have c1 := glued_rel_inl A B (a1 m)
    have c2 := T _ _ _ c1 (glued_rel_mid A B (.inr m))
    have c3 := T _ _ _ c2 (glued_rel_inr A B (b1 m))
    have c4 := T _ _ _ c3 (S (glued_rel_mid A B (.inl (.inr (e m)))))
    have c5 := T _ _ _ c4 (glued_rel_inl A B (a2 m))
    have c6 := T _ _ _ c5 (glued_rel_mid A B (.inl (.inl m)))
    have c7 := T _ _ _ c6 (glued_rel_inr A B (b2 m))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [(glued A B).rel_refl _, c1, c2, c3, c4, c5, c6, c7]
  refine eq_of_toNF _ _ (NormalForm.comp A B)
    (ofEquiv ((Equiv.emptySum Empty M.Pt).trans (Equiv.sumEmpty M.Pt Empty).symm)) ?_ ?_ ?_ ?_
  · simp only [toNF_comp, toNF_whiskerRight, toNF_whiskerLeft, toNF_associator_hom, toNF_ofNF]
    exact congrArg (NormalForm.comp _) (ofEquiv_comp _ _)
  · rw [toNF_comp, toNF_leftUnitor_hom, toNF_rightUnitor_inv, ofEquiv_comp_ofEquiv]
  · rintro ((x | m) | (m | x))
    · exact x.elim
    · refine ⟨.inr (.inl m), Sum.inr_ne_inl, ?_, by
        simp only [ofEquiv, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans, ker_rel,
            Sum.elim_inl, id_eq, Sum.elim_inr, Function.comp_apply, beq_iff_eq]; rfl⟩
      rw [comp_part_rel]
      exact chain m _ (by simp only [outer, Sum.elim_inr, List.mem_cons, reduceCtorEq,
          Sum.inr.injEq, List.not_mem_nil, or_false, or_true])
    · refine ⟨.inl (.inr m), Sum.inl_ne_inr, ?_, by
        simp only [ofEquiv, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans, ker_rel,
            Sum.elim_inr, Function.comp_apply, Sum.elim_inl, id_eq, beq_iff_eq]; rfl⟩
      rw [comp_part_rel]
      exact (glued A B).rel_symm' (chain m _ (by simp only [outer, Sum.elim_inr, List.mem_cons,
          reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_false, or_true]))
    · exact x.elim
  · show Multiset.card (A.closed + B.closed + (glued A B).closedOf isOuter) = Multiset.card 0
    rw [closedOf_eq_zero]
    · simp only [hA, NormalForm.tensor, coevNF, ofEquiv, Equiv.refl_symm, Equiv.coe_refl,
        Multiset.add_zero, hB, NormalForm.map, evNF, Equiv.symm_symm, Multiset.card_zero]
    · rintro (((x | m) | ((m | n) | m)) | (((m | n) | m) | (m | x)))
      · exact x.elim
      · exact ⟨_, (glued A B).rel_refl _, rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain m _ (by simp only [List.mem_cons, Sum.inl.injEq,
          reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · obtain ⟨m, rfl⟩ := e.surjective n
        exact ⟨_, (glued A B).rel_symm' (chain m _ (by simp only [List.mem_cons, Sum.inl.injEq,
            reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain m _ (by simp only [List.mem_cons, Sum.inl.injEq,
          reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain m _ (by simp only [List.mem_cons, reduceCtorEq,
          Sum.inr.injEq, Sum.inl.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · obtain ⟨m, rfl⟩ := e.surjective n
        exact ⟨_, (glued A B).rel_symm' (chain m _ (by simp only [List.mem_cons, reduceCtorEq,
            Sum.inr.injEq, Sum.inl.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain m _ (by simp only [List.mem_cons, reduceCtorEq,
          Sum.inr.injEq, Sum.inl.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_refl _, rfl⟩
      · exact x.elim

private theorem zigzag_right (M N : OrientedPoints) (e : M.Pt ≃ N.Pt) (he : ∀ x,
    N.sign (e x) = !M.sign x) :
    N ◁ ofNF (coevNF e) (isOneManifold_coev M N e he) ≫ (α_ N M N).inv ≫
      ofNF (evNF e) (isOneManifold_ev M N e he) ▷ N = (ρ_ N).hom ≫ (λ_ N).inv := by
  set A := NormalForm.tensor (ofEquiv (Equiv.refl N.Pt)) (coevNF e) with hA
  set B := NormalForm.map (Equiv.sumAssoc N.Pt M.Pt N.Pt).symm.symm (Equiv.refl (Empty ⊕ N.Pt))
    (NormalForm.tensor (evNF e) (ofEquiv (Equiv.refl N.Pt))) with hB
  have a1 : ∀ n, A.part.rel (.inl (.inl n)) (.inr (.inl n)) = true := fun n => by
    simp only [hA, NormalForm.tensor, ofEquiv, Equiv.refl_symm, Equiv.coe_refl, Multiset.zero_add,
        comap_rel, shuffle, sum_rel_inl_inl, ker_rel, Sum.elim_inl, id_eq, Sum.elim_inr, BEq.rfl]
  have a2 : ∀ n, A.part.rel (.inr (.inr (.inl (e.symm n)))) (.inr (.inr (.inr n))) = true :=
    fun n => by simp only [hA, NormalForm.tensor, coevNF, Multiset.add_zero, comap_rel, shuffle,
        sum_rel_inr_inr, ker_rel, Sum.elim_inr, Sum.elim_inl, id_eq, BEq.rfl]
  have b1 : ∀ n, B.part.rel (.inl (.inl n)) (.inl (.inr (.inl (e.symm n)))) = true := fun n => by
    simp only [hB, NormalForm.map, NormalForm.tensor, evNF, Multiset.zero_add, Equiv.symm_symm,
        Equiv.refl_symm, Equiv.coe_refl, comap_rel, Sum.map_inl, Equiv.sumAssoc_symm_apply_inl,
        Equiv.sumAssoc_symm_apply_inr_inl, shuffle, sum_rel_inl_inl, ker_rel, Sum.elim_inl,
        Sum.elim_inr, id_eq, BEq.rfl]
  have b2 : ∀ n, B.part.rel (.inl (.inr (.inr n))) (.inr (.inr n)) = true := fun n => by
    simp only [hB, NormalForm.map, NormalForm.tensor, ofEquiv, Equiv.refl_symm, Equiv.coe_refl,
        Multiset.add_zero, Equiv.symm_symm, comap_rel, Sum.map_inl,
        Equiv.sumAssoc_symm_apply_inr_inr, Sum.map_inr, id_eq, shuffle, sum_rel_inr_inr, ker_rel,
        Sum.elim_inl, Sum.elim_inr, BEq.rfl]
  have chain : ∀ n, ∀ z ∈
      [(.inl (.inl (.inl n)) : ((N.Pt ⊕ Empty) ⊕ (N.Pt ⊕ (M.Pt ⊕ N.Pt))) ⊕
      ((N.Pt ⊕ (M.Pt ⊕ N.Pt)) ⊕ (Empty ⊕ N.Pt))), .inl (.inr (.inl n)), .inr (.inl
          (.inl n)),
      .inr (.inl (.inr (.inl (e.symm n)))), .inl (.inr (.inr (.inl (e.symm n)))),
      .inl (.inr (.inr (.inr n))), .inr (.inl (.inr (.inr n))), .inr (.inr (.inr n))],
      (glued A B).rel (.inl (.inl (.inl n))) z = true := by
    intro n
    have T := (glued A B).rel_trans
    have S := fun {x y} h => (glued A B).rel_symm' (x := x) (y := y) h
    have c1 := glued_rel_inl A B (a1 n)
    have c2 := T _ _ _ c1 (glued_rel_mid A B (.inl n))
    have c3 := T _ _ _ c2 (glued_rel_inr A B (b1 n))
    have c4 := T _ _ _ c3 (S (glued_rel_mid A B (.inr (.inl (e.symm n)))))
    have c5 := T _ _ _ c4 (glued_rel_inl A B (a2 n))
    have c6 := T _ _ _ c5 (glued_rel_mid A B (.inr (.inr n)))
    have c7 := T _ _ _ c6 (glued_rel_inr A B (b2 n))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [(glued A B).rel_refl _, c1, c2, c3, c4, c5, c6, c7]
  refine eq_of_toNF _ _ (NormalForm.comp A B)
    (ofEquiv ((Equiv.sumEmpty N.Pt Empty).trans (Equiv.emptySum Empty N.Pt).symm)) ?_ ?_ ?_ ?_
  · simp only [toNF_comp, toNF_whiskerRight, toNF_whiskerLeft, toNF_associator_inv, toNF_ofNF]
    exact congrArg (NormalForm.comp _) (ofEquiv_comp _ _)
  · rw [toNF_comp, toNF_rightUnitor_hom, toNF_leftUnitor_inv, ofEquiv_comp_ofEquiv]
  · rintro ((n | x) | (x | n))
    · refine ⟨.inr (.inr n), Sum.inr_ne_inl, ?_, by
        simp only [ofEquiv, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans, ker_rel,
            Sum.elim_inl, id_eq, Sum.elim_inr, Function.comp_apply, beq_iff_eq]; rfl⟩
      rw [comp_part_rel]
      exact chain n _ (by simp only [outer, Sum.elim_inr, List.mem_cons, reduceCtorEq,
          Sum.inr.injEq, List.not_mem_nil, or_false, or_true])
    · exact x.elim
    · exact x.elim
    · refine ⟨.inl (.inl n), Sum.inl_ne_inr, ?_, by
        simp only [ofEquiv, Equiv.symm_trans, Equiv.symm_symm, Equiv.coe_trans, ker_rel,
            Sum.elim_inr, Function.comp_apply, Sum.elim_inl, id_eq, beq_iff_eq]; rfl⟩
      rw [comp_part_rel]
      exact (glued A B).rel_symm' (chain n _ (by simp only [outer, Sum.elim_inr, List.mem_cons,
          reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_false, or_true]))
  · show Multiset.card (A.closed + B.closed + (glued A B).closedOf isOuter) = Multiset.card 0
    rw [closedOf_eq_zero]
    · simp only [hA, NormalForm.tensor, ofEquiv, Equiv.refl_symm, Equiv.coe_refl, coevNF,
        Multiset.add_zero, hB, NormalForm.map, evNF, Equiv.symm_symm, Multiset.card_zero]
    · rintro (((n | x) | (n | (m | n))) | ((n | (m | n)) | (x | n)))
      · exact ⟨_, (glued A B).rel_refl _, rfl⟩
      · exact x.elim
      · exact ⟨_, (glued A B).rel_symm' (chain n _ (by simp only [List.mem_cons, Sum.inl.injEq,
          reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · obtain ⟨n, rfl⟩ := e.symm.surjective m
        exact ⟨_, (glued A B).rel_symm' (chain n _ (by simp only [List.mem_cons, Sum.inl.injEq,
            reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain n _ (by simp only [List.mem_cons, Sum.inl.injEq,
          reduceCtorEq, Sum.inr.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain n _ (by simp only [List.mem_cons, reduceCtorEq,
          Sum.inr.injEq, Sum.inl.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · obtain ⟨n, rfl⟩ := e.symm.surjective m
        exact ⟨_, (glued A B).rel_symm' (chain n _ (by simp only [List.mem_cons, reduceCtorEq,
            Sum.inr.injEq, Sum.inl.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact ⟨_, (glued A B).rel_symm' (chain n _ (by simp only [List.mem_cons, reduceCtorEq,
          Sum.inr.injEq, Sum.inl.injEq, List.not_mem_nil, or_self, or_false, or_true])), rfl⟩
      · exact x.elim
      · exact ⟨_, (glued A B).rel_refl _, rfl⟩


@[instance_reducible]
def exactPairingOfEquiv (M N : OrientedPoints) (e : M.Pt ≃ N.Pt)
    (he : ∀ x, N.sign (e x) = !M.sign x) : ExactPairing M N where
  coevaluation' := ofNF (coevNF e) (isOneManifold_coev M N e he)
  evaluation' := ofNF (evNF e) (isOneManifold_ev M N e he)
  coevaluation_evaluation' := zigzag_right M N e he
  evaluation_coevaluation' := zigzag_left M N e he

instance (M : OrientedPoints) : ExactPairing M M.dual :=
  exactPairingOfEquiv M M.dual (Equiv.refl _) (fun _ => rfl)

instance (M : OrientedPoints) : ExactPairing M.dual M :=
  exactPairingOfEquiv M.dual M (Equiv.refl _) (fun x => (Bool.not_not (M.sign x)).symm)

instance (M : OrientedPoints) : HasRightDual M := ⟨M.dual⟩

instance (M : OrientedPoints) : HasLeftDual M := ⟨M.dual⟩

instance : RigidCategory OrientedPoints where

def plusPt : OrientedPoints := ⟨Fin 1, fun _ => true⟩

def minusPt : OrientedPoints := ⟨Fin 1, fun _ => false⟩

def circle : 𝟙_ OrientedPoints ⟶ 𝟙_ OrientedPoints :=
  η_ plusPt plusPt.dual ≫ (β_ plusPt plusPt.dual).hom ≫ ε_ plusPt plusPt.dual

end OrientedPoints

end Bordism.Combinatorial
