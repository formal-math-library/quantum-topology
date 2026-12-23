import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdge

/-!
# The collage of a coded composite of presentable bimodule categories

A balanced functor between coded bimodule categories, cocontinuous in each variable and compatible
with the outer actions, is a collage on a triangle whose faces are the three edge collages.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

universe u

namespace Collage

section

variable {k : Type u} [Field k] {A B C M N R : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalCategory B.Obj] [MonoidalCategory C.Obj]
  [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [MonoidalLeftAction B.Obj N.Obj] [MonoidalRightAction C.Obj N.Obj]
  [BimoduleCategory k B.Obj C.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction C.Obj R.Obj]
  [BimoduleCategory k A.Obj C.Obj R.Obj]
  (F : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M.Obj N.Obj R.Obj)

theorem leftIso_inv_naturality_left {X X' : A.Obj} (f : X ⟶ X') (Y : M.Obj) (Z : N.Obj) :
    (F.toFunctor.map (f ⊵ₗ Y)).app Z ≫ (F.leftIso X' Y Z).inv =
      (F.leftIso X Y Z).inv ≫ f ⊵ₗ (F.toFunctor.obj Y).obj Z := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (F.leftIso_naturality_left f Y Z).symm

theorem leftIso_inv_naturality_middle (X : A.Obj) {Y Y' : M.Obj} (g : Y ⟶ Y') (Z : N.Obj) :
    (F.toFunctor.map (X ⊴ₗ g)).app Z ≫ (F.leftIso X Y' Z).inv =
      (F.leftIso X Y Z).inv ≫ X ⊴ₗ (F.toFunctor.map g).app Z := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (F.leftIso_naturality_middle X g Z).symm

theorem leftIso_inv_naturality_right (X : A.Obj) (Y : M.Obj) {Z Z' : N.Obj} (e : Z ⟶ Z') :
    (F.toFunctor.obj (X ⊙ₗ Y)).map e ≫ (F.leftIso X Y Z').inv =
      (F.leftIso X Y Z).inv ≫ X ⊴ₗ (F.toFunctor.obj Y).map e := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (F.leftIso_naturality_right X Y e).symm

theorem composite_assoc_leftIso (X : A.Obj) (Y : A.Obj) (Z : M.Obj) (W : N.Obj) :
    (F.toFunctor.map (αₗ X Y Z).hom).app W ≫ (F.leftIso X (Y ⊙ₗ Z) W).inv ≫
    X ⊴ₗ (F.leftIso Y Z W).inv =
    (F.leftIso (X ⊗ Y) Z W).inv ≫ (αₗ X Y ((F.toFunctor.obj Z).obj W)).hom := by
  rw [Iso.eq_inv_comp, reassoc_of% F.leftIso_assoc]
  simp

theorem composite_middle_leftIso_balance (X : A.Obj) (Y : M.Obj) (Z : B.Obj) (W : N.Obj) :
    (F.toFunctor.map (BimoduleCategory.middle k X Y Z).hom).app W ≫
    (F.leftIso X (Y ⊙ᵣ Z) W).inv ≫ X ⊴ₗ (F.balance Y Z W).hom =
    (F.balance (X ⊙ₗ Y) Z W).hom ≫ (F.leftIso X Y (Z ⊙ₗ W)).inv := by
  rw [← cancel_mono (F.leftIso X Y (Z ⊙ₗ W)).hom]
  simp [F.leftIso_balance, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

theorem composite_leftIso_middle_rightIso (X : A.Obj) (Y : M.Obj) (Z : N.Obj) (W : C.Obj) :
    (F.leftIso X Y Z).inv ⊵ᵣ W ≫
    (BimoduleCategory.middle k X ((F.toFunctor.obj Y).obj Z) W).hom ≫
    X ⊴ₗ (F.rightIso Y Z W).hom =
    (F.rightIso (X ⊙ₗ Y) Z W).hom ≫ (F.leftIso X Y (Z ⊙ᵣ W)).inv := by
  rw [← cancel_mono (F.leftIso X Y (Z ⊙ᵣ W)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.leftIso_rightIso]
  simp

theorem composite_assoc_balance (X : M.Obj) (Y : B.Obj) (Z : B.Obj) (W : N.Obj) :
    (F.toFunctor.map (αᵣ X Y Z).inv).app W ≫ (F.balance X (Y ⊗ Z) W).hom ≫
    (F.toFunctor.obj X).map (αₗ Y Z W).hom =
    (F.balance (X ⊙ᵣ Y) Z W).hom ≫ (F.balance X Y (Z ⊙ₗ W)).hom := by
  simp [F.pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

theorem composite_balance_rightIso_middle (X : M.Obj) (Y : B.Obj) (Z : N.Obj) (W : C.Obj) :
    (F.balance X Y Z).hom ⊵ᵣ W ≫ (F.rightIso X (Y ⊙ₗ Z) W).hom ≫
    (F.toFunctor.obj X).map (BimoduleCategory.middle k Y Z W).hom =
    (F.rightIso (X ⊙ᵣ Y) Z W).hom ≫ (F.balance X Y (Z ⊙ᵣ W)).hom := by
  rw [reassoc_of% F.rightIso_balance]
  simp [← Functor.map_comp]

theorem composite_rightIso_assoc_inv (X : M.Obj) (Y : N.Obj) (Z : C.Obj) (W : C.Obj) :
    (F.rightIso X Y Z).hom ⊵ᵣ W ≫ (F.rightIso X (Y ⊙ᵣ Z) W).hom ≫
    (F.toFunctor.obj X).map (αᵣ Y Z W).inv =
    (αᵣ ((F.toFunctor.obj X).obj Y) Z W).inv ≫ (F.rightIso X Y (Z ⊗ W)).hom := by
  rw [Iso.eq_inv_comp, ← reassoc_of% F.rightIso_assoc]
  simp [← Functor.map_comp]

end

variable {k : Type u} [Field k] (A B C : PrCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M N R : PrCode k) [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [MonoidalLeftAction B.Obj N.Obj] [MonoidalRightAction C.Obj N.Obj]
  [BimoduleCategory k B.Obj C.Obj N.Obj]
  [IsCocontinuousBimodule B.Obj C.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction C.Obj R.Obj]
  [BimoduleCategory k A.Obj C.Obj R.Obj]
  [IsCocontinuousBimodule A.Obj C.Obj R.Obj]

/-- A property of monotone triples of points of `[2]` holds if it holds at each of the ten
triples. -/
theorem forall_monotone_three
    {P : ∀ i j l : Fin ((SimplexCategory.mk 2).len + 1),
      i ≤ j → j ≤ l → Prop}
    (h000 : ∀ a b, P 0 0 0 a b) (h001 : ∀ a b, P 0 0 1 a b) (h002 : ∀ a b, P 0 0 2 a b)
    (h011 : ∀ a b, P 0 1 1 a b) (h012 : ∀ a b, P 0 1 2 a b) (h022 : ∀ a b, P 0 2 2 a b)
    (h111 : ∀ a b, P 1 1 1 a b) (h112 : ∀ a b, P 1 1 2 a b) (h122 : ∀ a b, P 1 2 2 a b)
    (h222 : ∀ a b, P 2 2 2 a b)
    (i j l : Fin ((SimplexCategory.mk 2).len + 1)) (h : i ≤ j) (h' : j ≤ l) :
    P i j l h h' := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
    fin_cases l <;> (try exact absurd h' (by decide))
  all_goals apply_assumption

/-- A property of monotone quadruples of points of `[2]` holds if it holds at each of the fifteen
quadruples. -/
theorem forall_monotone_four
    {P : ∀ i j l p : Fin ((SimplexCategory.mk 2).len + 1),
      i ≤ j → j ≤ l → l ≤ p → Prop}
    (h0000 : ∀ a b c, P 0 0 0 0 a b c) (h0001 : ∀ a b c, P 0 0 0 1 a b c)
    (h0002 : ∀ a b c, P 0 0 0 2 a b c) (h0011 : ∀ a b c, P 0 0 1 1 a b c)
    (h0012 : ∀ a b c, P 0 0 1 2 a b c) (h0022 : ∀ a b c, P 0 0 2 2 a b c)
    (h0111 : ∀ a b c, P 0 1 1 1 a b c) (h0112 : ∀ a b c, P 0 1 1 2 a b c)
    (h0122 : ∀ a b c, P 0 1 2 2 a b c) (h0222 : ∀ a b c, P 0 2 2 2 a b c)
    (h1111 : ∀ a b c, P 1 1 1 1 a b c) (h1112 : ∀ a b c, P 1 1 1 2 a b c)
    (h1122 : ∀ a b c, P 1 1 2 2 a b c) (h1222 : ∀ a b c, P 1 2 2 2 a b c)
    (h2222 : ∀ a b c, P 2 2 2 2 a b c)
    (i j l p : Fin ((SimplexCategory.mk 2).len + 1)) (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) :
    P i j l p h h' h'' := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
    fin_cases l <;> (try exact absurd h' (by decide)) <;>
    fin_cases p <;> (try exact absurd h'' (by decide))
  all_goals apply_assumption

/-- A property of monotone quintuples of points of `[2]` holds if it holds at each of the twenty-one
quintuples. -/
theorem forall_monotone_five
    {P : ∀ i j l p q : Fin ((SimplexCategory.mk 2).len + 1),
      i ≤ j → j ≤ l → l ≤ p → p ≤ q → Prop}
    (h00000 : ∀ a b c d, P 0 0 0 0 0 a b c d) (h00001 : ∀ a b c d, P 0 0 0 0 1 a b c d)
    (h00002 : ∀ a b c d, P 0 0 0 0 2 a b c d) (h00011 : ∀ a b c d, P 0 0 0 1 1 a b c d)
    (h00012 : ∀ a b c d, P 0 0 0 1 2 a b c d) (h00022 : ∀ a b c d, P 0 0 0 2 2 a b c d)
    (h00111 : ∀ a b c d, P 0 0 1 1 1 a b c d) (h00112 : ∀ a b c d, P 0 0 1 1 2 a b c d)
    (h00122 : ∀ a b c d, P 0 0 1 2 2 a b c d) (h00222 : ∀ a b c d, P 0 0 2 2 2 a b c d)
    (h01111 : ∀ a b c d, P 0 1 1 1 1 a b c d) (h01112 : ∀ a b c d, P 0 1 1 1 2 a b c d)
    (h01122 : ∀ a b c d, P 0 1 1 2 2 a b c d) (h01222 : ∀ a b c d, P 0 1 2 2 2 a b c d)
    (h02222 : ∀ a b c d, P 0 2 2 2 2 a b c d) (h11111 : ∀ a b c d, P 1 1 1 1 1 a b c d)
    (h11112 : ∀ a b c d, P 1 1 1 1 2 a b c d) (h11122 : ∀ a b c d, P 1 1 1 2 2 a b c d)
    (h11222 : ∀ a b c d, P 1 1 2 2 2 a b c d) (h12222 : ∀ a b c d, P 1 2 2 2 2 a b c d)
    (h22222 : ∀ a b c d, P 2 2 2 2 2 a b c d)
    (i j l p q : Fin ((SimplexCategory.mk 2).len + 1)) (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (e : p ≤ q) :
    P i j l p q h h' h'' e := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
    fin_cases l <;> (try exact absurd h' (by decide)) <;>
    fin_cases p <;> (try exact absurd h'' (by decide)) <;>
    fin_cases q <;> (try exact absurd e (by decide))
  all_goals apply_assumption

/-- The categories of the collage of a composite of bimodule categories. -/
@[reducible]
def compositeHom : ∀ i j : Fin 3, i ≤ j → PrCode k
  | 0, 0, _ => A
  | 0, 1, _ => M
  | 0, 2, _ => R
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => B
  | 1, 2, _ => N
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => C

variable (F : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M.Obj N.Obj R.Obj)

/-- Composition in the collage of a composite of bimodule categories. -/
def compositeComp : ∀ {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l),
    (compositeHom A B C M N R i j h).Obj ⥤
    (compositeHom A B C M N R j l h').Obj ⥤ (compositeHom A B C M N R i l (h.trans h')).Obj :=
  fun {i j l} h h' ↦ match i, j, h with
  | 0, 0, _ => match l, h' with
    | 0, _ => curriedTensor A.Obj
    | 1, _ => MonoidalLeftAction.curriedAction A.Obj M.Obj
    | 2, _ => MonoidalLeftAction.curriedAction A.Obj R.Obj
  | 0, 1, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, _ => (MonoidalRightAction.curriedAction B.Obj M.Obj).flip
    | 2, _ => F.toFunctor
  | 0, 2, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, h' => absurd h' (by decide)
    | 2, _ => (MonoidalRightAction.curriedAction C.Obj R.Obj).flip
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, _ => curriedTensor B.Obj
    | 2, _ => MonoidalLeftAction.curriedAction B.Obj N.Obj
  | 1, 2, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, h' => absurd h' (by decide)
    | 2, _ => (MonoidalRightAction.curriedAction C.Obj N.Obj).flip
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, h' => absurd h' (by decide)
    | 2, _ => curriedTensor C.Obj

/-- The associator of the collage of a composite of bimodule categories. -/
def compositeAssoc : ∀ {i j l p : Fin 3} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (compositeHom A B C M N R i j h).Obj) (Y : (compositeHom A B C M N R j l h').Obj)
    (Z : (compositeHom A B C M N R l p h'').Obj),
    ((compositeComp A B C M N R F (h.trans h') h'').obj
        (((compositeComp A B C M N R F h h').obj X).obj Y)).obj Z ≅
      ((compositeComp A B C M N R F h (h'.trans h'')).obj X).obj
        (((compositeComp A B C M N R F h' h'').obj Y).obj Z) :=
  fun {i j l p} h h' h'' ↦ match i, j, h with
  | 0, 0, _ => match l, p, h', h'' with
    | 0, 0, _, _ => fun (X : A.Obj) (Y : A.Obj) (Z : A.Obj) ↦
      let a := α_ X Y Z; a
    | 0, 1, _, _ => fun (X : A.Obj) (Y : A.Obj) (Z : M.Obj) ↦
      let a := αₗ X Y Z; a
    | 0, 2, _, _ => fun (X : A.Obj) (Y : A.Obj) (Z : R.Obj) ↦
      let a := αₗ X Y Z; a
    | 1, 0, _, h'' => absurd h'' (by decide)
    | 1, 1, _, _ => fun (X : A.Obj) (Y : M.Obj) (Z : B.Obj) ↦
      let a := BimoduleCategory.middle k X Y Z; a
    | 1, 2, _, _ => fun (X : A.Obj) (Y : M.Obj) (Z : N.Obj) ↦
      let a := (F.leftIso X Y Z).symm; a
    | 2, 0, _, h'' => absurd h'' (by decide)
    | 2, 1, _, h'' => absurd h'' (by decide)
    | 2, 2, _, _ => fun (X : A.Obj) (Y : R.Obj) (Z : C.Obj) ↦
      let a := BimoduleCategory.middle k X Y Z; a
  | 0, 1, _ => match l, p, h', h'' with
    | 0, 0, h', _ => absurd h' (by decide)
    | 0, 1, h', _ => absurd h' (by decide)
    | 0, 2, h', _ => absurd h' (by decide)
    | 1, 0, _, h'' => absurd h'' (by decide)
    | 1, 1, _, _ => fun (X : M.Obj) (Y : B.Obj) (Z : B.Obj) ↦
      let a := (αᵣ X Y Z).symm; a
    | 1, 2, _, _ => fun (X : M.Obj) (Y : B.Obj) (Z : N.Obj) ↦
      let a := F.balance X Y Z; a
    | 2, 0, _, h'' => absurd h'' (by decide)
    | 2, 1, _, h'' => absurd h'' (by decide)
    | 2, 2, _, _ => fun (X : M.Obj) (Y : N.Obj) (Z : C.Obj) ↦
      let a := F.rightIso X Y Z; a
  | 0, 2, _ => match l, p, h', h'' with
    | 0, 0, h', _ => absurd h' (by decide)
    | 0, 1, h', _ => absurd h' (by decide)
    | 0, 2, h', _ => absurd h' (by decide)
    | 1, 0, h', _ => absurd h' (by decide)
    | 1, 1, h', _ => absurd h' (by decide)
    | 1, 2, h', _ => absurd h' (by decide)
    | 2, 0, _, h'' => absurd h'' (by decide)
    | 2, 1, _, h'' => absurd h'' (by decide)
    | 2, 2, _, _ => fun (X : R.Obj) (Y : C.Obj) (Z : C.Obj) ↦
      let a := (αᵣ X Y Z).symm; a
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => match l, p, h', h'' with
    | 0, 0, h', _ => absurd h' (by decide)
    | 0, 1, h', _ => absurd h' (by decide)
    | 0, 2, h', _ => absurd h' (by decide)
    | 1, 0, _, h'' => absurd h'' (by decide)
    | 1, 1, _, _ => fun (X : B.Obj) (Y : B.Obj) (Z : B.Obj) ↦
      let a := α_ X Y Z; a
    | 1, 2, _, _ => fun (X : B.Obj) (Y : B.Obj) (Z : N.Obj) ↦
      let a := αₗ X Y Z; a
    | 2, 0, _, h'' => absurd h'' (by decide)
    | 2, 1, _, h'' => absurd h'' (by decide)
    | 2, 2, _, _ => fun (X : B.Obj) (Y : N.Obj) (Z : C.Obj) ↦
      let a := BimoduleCategory.middle k X Y Z; a
  | 1, 2, _ => match l, p, h', h'' with
    | 0, 0, h', _ => absurd h' (by decide)
    | 0, 1, h', _ => absurd h' (by decide)
    | 0, 2, h', _ => absurd h' (by decide)
    | 1, 0, h', _ => absurd h' (by decide)
    | 1, 1, h', _ => absurd h' (by decide)
    | 1, 2, h', _ => absurd h' (by decide)
    | 2, 0, _, h'' => absurd h'' (by decide)
    | 2, 1, _, h'' => absurd h'' (by decide)
    | 2, 2, _, _ => fun (X : N.Obj) (Y : C.Obj) (Z : C.Obj) ↦
      let a := (αᵣ X Y Z).symm; a
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => match l, p, h', h'' with
    | 0, 0, h', _ => absurd h' (by decide)
    | 0, 1, h', _ => absurd h' (by decide)
    | 0, 2, h', _ => absurd h' (by decide)
    | 1, 0, h', _ => absurd h' (by decide)
    | 1, 1, h', _ => absurd h' (by decide)
    | 1, 2, h', _ => absurd h' (by decide)
    | 2, 0, _, h'' => absurd h'' (by decide)
    | 2, 1, _, h'' => absurd h'' (by decide)
    | 2, 2, _, _ => fun (X : C.Obj) (Y : C.Obj) (Z : C.Obj) ↦
      let a := α_ X Y Z; a

variable (hF : IsCocontinuousBilinear k F.toFunctor)

set_option maxHeartbeats 800000 in
-- the laws are checked on each of the twenty-one monotone quintuples of points
/-- The collage on `[2]` of a coded composite of bimodule categories. -/
def composite : CollageData k (SimplexCategory.mk 2) where
  hom := compositeHom A B C M N R
  comp := compositeComp A B C M N R F
  cocontinuous_left {i j l} h h' := by
    induction i, j, l, h, h' using forall_monotone_three
    · exact (edge A B M).cocontinuous_left (i := 0) (j := 0) (l := 0)
        (by decide) (by decide)
    · exact (edge A B M).cocontinuous_left (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge A C R).cocontinuous_left (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge A B M).cocontinuous_left (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact fun X ↦ hF.cocontinuousLinear_left X
    · exact (edge A C R).cocontinuous_left (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge A B M).cocontinuous_left (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).cocontinuous_left (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).cocontinuous_left (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).cocontinuous_left (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
  cocontinuous_right {i j l} h h' := by
    induction i, j, l, h, h' using forall_monotone_three
    · exact (edge A B M).cocontinuous_right (i := 0) (j := 0) (l := 0)
        (by decide) (by decide)
    · exact (edge A B M).cocontinuous_right (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge A C R).cocontinuous_right (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge A B M).cocontinuous_right (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact fun Y ↦ hF.cocontinuousLinear_right Y
    · exact (edge A C R).cocontinuous_right (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge A B M).cocontinuous_right (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).cocontinuous_right (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).cocontinuous_right (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).cocontinuous_right (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
  unit i := match i with
    | 0 => 𝟙_ A.Obj
    | 1 => 𝟙_ B.Obj
    | 2 => 𝟙_ C.Obj
  assoc := compositeAssoc A B C M N R F
  assoc_naturality_left {i j l p} h h' h'' := by
    induction i, j, l, p, h, h', h'' using forall_monotone_four
    · exact (edge A B M).assoc_naturality_left (i := 0) (j := 0) (l := 0) (p := 0)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_left (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A C R).assoc_naturality_left (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_left (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact fun {_ _} f Y Z ↦ leftIso_inv_naturality_left F f Y Z
    · exact (edge A C R).assoc_naturality_left (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_left (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact fun {X X'} f Y Z ↦ F.balance_naturality_left f Y Z
    · exact fun {X X'} f Y Z ↦ F.rightIso_naturality_left f Y Z
    · exact (edge A C R).assoc_naturality_left (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_left (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_left (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_left (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_left (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_left (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
  assoc_naturality_middle {i j l p} h h' h'' := by
    induction i, j, l, p, h, h', h'' using forall_monotone_four
    · exact (edge A B M).assoc_naturality_middle (i := 0) (j := 0) (l := 0) (p := 0)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_middle (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A C R).assoc_naturality_middle (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_middle (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact fun X {_ _} g Z ↦ leftIso_inv_naturality_middle F X g Z
    · exact (edge A C R).assoc_naturality_middle (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_middle (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact fun X {Y Y'} g Z ↦ F.balance_naturality_middle X g Z
    · exact fun X {Y Y'} g Z ↦ F.rightIso_naturality_middle X g Z
    · exact (edge A C R).assoc_naturality_middle (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_middle (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_middle (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_middle (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_middle (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_middle (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
  assoc_naturality_right {i j l p} h h' h'' := by
    induction i, j, l, p, h, h', h'' using forall_monotone_four
    · exact (edge A B M).assoc_naturality_right (i := 0) (j := 0) (l := 0) (p := 0)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_right (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A C R).assoc_naturality_right (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_right (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact fun X Y {_ _} e ↦ leftIso_inv_naturality_right F X Y e
    · exact (edge A C R).assoc_naturality_right (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_right (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact fun X Y {Z Z'} e ↦ F.balance_naturality_right X Y e
    · exact fun X Y {Z Z'} e ↦ F.rightIso_naturality_right X Y e
    · exact (edge A C R).assoc_naturality_right (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge A B M).assoc_naturality_right (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_right (i := 0) (j := 0) (l := 0) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_right (i := 0) (j := 0) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_right (i := 0) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
    · exact (edge B C N).assoc_naturality_right (i := 1) (j := 1) (l := 1) (p := 1)
        (by decide) (by decide) (by decide)
  leftUnitor {i j} h := match i, j, h with
    | 0, 0, _ => leftUnitorNatIso A.Obj
    | 0, 1, _ => MonoidalLeftAction.actionUnitNatIso A.Obj M.Obj
    | 0, 2, _ => MonoidalLeftAction.actionUnitNatIso A.Obj R.Obj
    | 1, 0, h => absurd h (by decide)
    | 1, 1, _ => leftUnitorNatIso B.Obj
    | 1, 2, _ => MonoidalLeftAction.actionUnitNatIso B.Obj N.Obj
    | 2, 0, h => absurd h (by decide)
    | 2, 1, h => absurd h (by decide)
    | 2, 2, _ => leftUnitorNatIso C.Obj
  rightUnitor {i j} h := match i, j, h with
    | 0, 0, _ => rightUnitorNatIso A.Obj
    | 0, 1, _ => MonoidalRightAction.actionUnitNatIso B.Obj M.Obj
    | 0, 2, _ => MonoidalRightAction.actionUnitNatIso C.Obj R.Obj
    | 1, 0, h => absurd h (by decide)
    | 1, 1, _ => rightUnitorNatIso B.Obj
    | 1, 2, _ => MonoidalRightAction.actionUnitNatIso C.Obj N.Obj
    | 2, 0, h => absurd h (by decide)
    | 2, 1, h => absurd h (by decide)
    | 2, 2, _ => rightUnitorNatIso C.Obj
  pentagon {i j l p q} h h' h'' e := by
    induction i, j, l, p, q, h, h', h'', e using forall_monotone_five
    · exact (edge A B M).pentagon (i := 0) (j := 0) (l := 0) (p := 0) (q := 0)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge A B M).pentagon (i := 0) (j := 0) (l := 0) (p := 0) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge A C R).pentagon (i := 0) (j := 0) (l := 0) (p := 0) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge A B M).pentagon (i := 0) (j := 0) (l := 0) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact composite_assoc_leftIso F
    · exact (edge A C R).pentagon (i := 0) (j := 0) (l := 0) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge A B M).pentagon (i := 0) (j := 0) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact composite_middle_leftIso_balance F
    · exact composite_leftIso_middle_rightIso F
    · exact (edge A C R).pentagon (i := 0) (j := 0) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge A B M).pentagon (i := 0) (j := 1) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact composite_assoc_balance F
    · exact composite_balance_rightIso_middle F
    · exact composite_rightIso_assoc_inv F
    · exact (edge A C R).pentagon (i := 0) (j := 1) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge A B M).pentagon (i := 1) (j := 1) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge B C N).pentagon (i := 0) (j := 0) (l := 0) (p := 0) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge B C N).pentagon (i := 0) (j := 0) (l := 0) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge B C N).pentagon (i := 0) (j := 0) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge B C N).pentagon (i := 0) (j := 1) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
    · exact (edge B C N).pentagon (i := 1) (j := 1) (l := 1) (p := 1) (q := 1)
        (by decide) (by decide) (by decide) (by decide)
  triangle {i j l} h h' := by
    induction i, j, l, h, h' using forall_monotone_three
    · exact (edge A B M).triangle (i := 0) (j := 0) (l := 0)
        (by decide) (by decide)
    · exact (edge A B M).triangle (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge A C R).triangle (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge A B M).triangle (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact fun X Y ↦ F.triangle X Y
    · exact (edge A C R).triangle (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge A B M).triangle (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).triangle (i := 0) (j := 0) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).triangle (i := 0) (j := 1) (l := 1)
        (by decide) (by decide)
    · exact (edge B C N).triangle (i := 1) (j := 1) (l := 1)
        (by decide) (by decide)

/-- The first face of the collage of a composite. -/
theorem composite_pullback_first :
    (composite A B C M N R F hF).pullback (SimplexCategory.δ 2) = edge A B M := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) (fun {i j} h ↦ ?_)
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl

/-- The second face of the collage of a composite. -/
theorem composite_pullback_second :
    (composite A B C M N R F hF).pullback (SimplexCategory.δ 0) = edge B C N := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) (fun {i j} h ↦ ?_)
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl

/-- The composed face of the collage of a composite. -/
theorem composite_pullback_composed :
    (composite A B C M N R F hF).pullback (SimplexCategory.δ 1) = edge A C R := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) (fun {i j} h ↦ ?_)
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> rfl

end Collage

end BraidedDualizability.TensModel

end
