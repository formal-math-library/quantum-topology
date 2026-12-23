import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.PrTensor.Presentation.Proofs.Model.BimoduleRestriction
import Canon.PrTensor.Presentation.Proofs.Model.Collage

/-!
# Tensor categories and bimodule categories inside a collage

A collage carries a presentable tensor category over each point, a bimodule category over each edge,
and over each triangle its composition is a balanced functor compatible with the outer actions.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.Collage

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] (B : Collage k P)

attribute [local instance] monoidal leftAction rightAction

/-- Diagonal categories have bilinear tensor products. -/
theorem monoidalPreadditive (i : P) : MonoidalPreadditive (B.Cell i i le_rfl) where
  whiskerLeft_zero {X _ _} :=
    have := (B.cocontinuous_left le_rfl le_rfl X).additive
    ((B.comp le_rfl le_rfl).obj X).map_zero _ _
  zero_whiskerRight {X _ _} :=
    have := (B.cocontinuous_right le_rfl le_rfl X).additive
    ((B.comp le_rfl le_rfl).flip.obj X).map_zero _ _
  whiskerLeft_add {X _ _} _ _ :=
    have := (B.cocontinuous_left le_rfl le_rfl X).additive
    ((B.comp le_rfl le_rfl).obj X).map_add
  add_whiskerRight {X _ _} _ _ :=
    have := (B.cocontinuous_right le_rfl le_rfl X).additive
    ((B.comp le_rfl le_rfl).flip.obj X).map_add

/-- Diagonal categories have linear tensor products. -/
theorem monoidalLinear (i : P) :
    letI := B.monoidalPreadditive i
    MonoidalLinear k (B.Cell i i le_rfl) :=
  letI := B.monoidalPreadditive i
  { whiskerLeft_smul := fun X _ _ r f ↦
      have := (B.cocontinuous_left le_rfl le_rfl X).linear
      ((B.comp le_rfl le_rfl).obj X).map_smul r f
    smul_whiskerRight := fun r _ _ f X ↦
      have := (B.cocontinuous_right le_rfl le_rfl X).linear
      ((B.comp le_rfl le_rfl).flip.obj X).map_smul r f }

/-- An off-diagonal category is a bimodule category. -/
@[implicit_reducible]
def bimoduleCategory (i j : P) (h : i ≤ j) :
    BimoduleCategory k (B.Cell i i le_rfl) (B.Cell j j le_rfl) (B.Cell i j h) where
  left_actionLeft c := (B.cocontinuous_left le_rfl h c).isRightExactLinear k
  left_actionRight X := (B.cocontinuous_right le_rfl h X).isRightExactLinear k
  right_actionRight d := (B.cocontinuous_right h le_rfl d).isRightExactLinear k
  right_actionLeft X := (B.cocontinuous_left h le_rfl X).isRightExactLinear k
  middle c X d := B.assoc le_rfl h le_rfl c X d
  middle_naturality_left f X d := B.assoc_naturality_left le_rfl h le_rfl f X d
  middle_naturality c _ _ g d := B.assoc_naturality_middle le_rfl h le_rfl c g d
  middle_naturality_right c X _ _ e := B.assoc_naturality_right le_rfl h le_rfl c X e
  pentagon_left c c' X d := (B.pentagon le_rfl le_rfl h le_rfl c c' X d).symm
  pentagon_right c X d d' := by
    change (B.assoc le_rfl h le_rfl c X (B.mul le_rfl le_rfl d d')).hom ≫
        B.mulLeft le_rfl h c (B.assoc h le_rfl le_rfl X d d').inv =
      (B.assoc (le_rfl.trans h) le_rfl le_rfl (B.mul le_rfl h c X) d d').inv ≫
        B.mulRight h le_rfl (B.assoc le_rfl h le_rfl c X d).hom d' ≫
          (B.assoc le_rfl h le_rfl c (B.mul h le_rfl X d) d').hom
    have p := B.pentagon le_rfl h le_rfl le_rfl c X d d'
    have hinv : B.mulLeft le_rfl h c (B.assoc h le_rfl le_rfl X d d').hom ≫
        B.mulLeft le_rfl h c (B.assoc h le_rfl le_rfl X d d').inv = 𝟙 _ := by
      simp [mulLeft, ← Functor.map_comp]
    rw [Iso.eq_inv_comp, ← Category.assoc, ← p]
    simp only [Category.assoc]
    rw [hinv, Category.comp_id]
  triangle_left X d := B.assoc_lu h le_rfl X d
  triangle_right c X := B.assoc_ru le_rfl h c X

attribute [local instance] bimoduleCategory

/-- The actions on an off-diagonal category are cocontinuous. -/
theorem isCocontinuousBimodule (i j : P) (h : i ≤ j) :
    IsCocontinuousBimodule (B.Cell i i le_rfl) (B.Cell j j le_rfl) (B.Cell i j h) where
  preservesColimits_left c := (B.cocontinuous_left le_rfl h c).preservesColimits
  preservesColimits_left' X := (B.cocontinuous_right le_rfl h X).preservesColimits
  preservesColimits_right d := (B.cocontinuous_right h le_rfl d).preservesColimits
  preservesColimits_right' X := (B.cocontinuous_left h le_rfl X).preservesColimits

/-- Composition over a triangle, with its comparisons for the outer actions. -/
def bimoduleBalanced {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    BimoduleBalancedFunctor k (B.Cell i i le_rfl) (B.Cell j j le_rfl) (B.Cell l l le_rfl)
      (B.Cell i j h) (B.Cell j l h') (B.Cell i l (h.trans h')) where
  toBalancedFunctor := B.balanced h h'
  leftIso c X Y := (B.assoc le_rfl h h' c X Y).symm
  rightIso X Y e := B.assoc h h' le_rfl X Y e
  leftIso_naturality_left f X Y := by
    refine (Iso.comp_inv_eq _).mpr ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).mpr ?_
    exact (B.assoc_naturality_left le_rfl h h' f X Y).symm
  leftIso_naturality_middle c X X' g Y := by
    refine (Iso.comp_inv_eq _).mpr ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).mpr ?_
    exact (B.assoc_naturality_middle le_rfl h h' c g Y).symm
  leftIso_naturality_right c X Y Y' g := by
    refine (Iso.comp_inv_eq _).mpr ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).mpr ?_
    exact (B.assoc_naturality_right le_rfl h h' c X g).symm
  rightIso_naturality_left g Y e := B.assoc_naturality_left h h' le_rfl g Y e
  rightIso_naturality_middle X _ _ g e := B.assoc_naturality_middle h h' le_rfl X g e
  rightIso_naturality_right X Y _ _ f := B.assoc_naturality_right h h' le_rfl X Y f
  leftIso_assoc c c' X Y := by
    change (B.assoc le_rfl h h' (B.mul le_rfl le_rfl c c') X Y).inv ≫
        B.mulRight h h' (B.assoc le_rfl le_rfl h c c' X).hom Y =
      (B.assoc le_rfl le_rfl (h.trans h') c c' (B.mul h h' X Y)).hom ≫
        B.mulLeft le_rfl (h.trans h') c (B.assoc le_rfl h h' c' X Y).inv ≫
          (B.assoc le_rfl h h' c (B.mul le_rfl h c' X) Y).inv
    have hinv : B.mulLeft le_rfl (h.trans h') c (B.assoc le_rfl h h' c' X Y).hom ≫
        B.mulLeft le_rfl (h.trans h') c (B.assoc le_rfl h h' c' X Y).inv = 𝟙 _ := by
      simp [mulLeft, ← Functor.map_comp]
    rw [Iso.inv_comp_eq, ← reassoc_of% (B.pentagon le_rfl le_rfl h h' c c' X Y), reassoc_of% hinv,
      Iso.hom_inv_id, Category.comp_id]
  leftIso_unit X Y := by
    exact (Iso.inv_comp_eq _).mpr (B.assoc_lu h h' X Y).symm
  rightIso_assoc X Y e e' := by
    change (B.assoc h h' le_rfl X Y (B.mul le_rfl le_rfl e e')).hom ≫
        B.mulLeft h h' X (B.assoc h' le_rfl le_rfl Y e e').inv =
      (B.assoc (h.trans h') le_rfl le_rfl (B.mul h h' X Y) e e').inv ≫
        B.mulRight (h.trans h') le_rfl (B.assoc h h' le_rfl X Y e).hom e' ≫
          (B.assoc h h' le_rfl X (B.mul h' le_rfl Y e) e').hom
    have hinv : B.mulLeft h h' X (B.assoc h' le_rfl le_rfl Y e e').hom ≫
        B.mulLeft h h' X (B.assoc h' le_rfl le_rfl Y e e').inv = 𝟙 _ := by
      simp [mulLeft, ← Functor.map_comp]
    rw [Iso.eq_inv_comp, ← reassoc_of% (B.pentagon h h' le_rfl le_rfl X Y e e'), hinv,
      Category.comp_id]
  rightIso_unit X Y := B.assoc_ru h h' X Y
  leftIso_balance c X d Y := by
    change B.mulLeft le_rfl (h.trans h') c (B.assoc h le_rfl h' X d Y).hom ≫
        (B.assoc le_rfl h h' c X (B.mul le_rfl h' d Y)).inv =
      (B.assoc le_rfl h h' c (B.mul h le_rfl X d) Y).inv ≫
        B.mulRight h h' (B.assoc le_rfl h le_rfl c X d).inv Y ≫
          (B.assoc h le_rfl h' (B.mul le_rfl h c X) d Y).hom
    have hinv : B.mulRight h h' (B.assoc le_rfl h le_rfl c X d).inv Y ≫
        B.mulRight h h' (B.assoc le_rfl h le_rfl c X d).hom Y = 𝟙 _ := by
      simp [mulRight, ← NatTrans.comp_app, ← Functor.map_comp]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
      ← B.pentagon le_rfl h le_rfl h' c X d Y, reassoc_of% hinv]
  rightIso_balance X d Y e := by
    change B.mulRight (h.trans h') le_rfl (B.assoc h le_rfl h' X d Y).hom e ≫
        (B.assoc h h' le_rfl X (B.mul le_rfl h' d Y) e).hom =
      (B.assoc h h' le_rfl (B.mul h le_rfl X d) Y e).hom ≫
        (B.assoc h le_rfl h' X d (B.mul h' le_rfl Y e)).hom ≫
          B.mulLeft h h' X (B.assoc le_rfl h' le_rfl d Y e).inv
    have hinv : B.mulLeft h h' X (B.assoc le_rfl h' le_rfl d Y e).hom ≫
        B.mulLeft h h' X (B.assoc le_rfl h' le_rfl d Y e).inv = 𝟙 _ := by
      simp [mulLeft, ← Functor.map_comp]
    rw [← reassoc_of% (B.pentagon h le_rfl h' le_rfl X d Y e), hinv, Category.comp_id]
  leftIso_rightIso c X Y e := by
    change B.mulRight (h.trans h') le_rfl (B.assoc le_rfl h h' c X Y).inv e ≫
        (B.assoc h h' le_rfl (B.mul le_rfl h c X) Y e).hom =
      (B.assoc le_rfl (h.trans h') le_rfl c (B.mul h h' X Y) e).hom ≫
        B.mulLeft le_rfl (h.trans h') c (B.assoc h h' le_rfl X Y e).hom ≫
          (B.assoc le_rfl h h' c X (B.mul h' le_rfl Y e)).inv
    have hinv : B.mulRight (h.trans h') le_rfl (B.assoc le_rfl h h' c X Y).inv e ≫
        B.mulRight (h.trans h') le_rfl (B.assoc le_rfl h h' c X Y).hom e = 𝟙 _ := by
      simp [mulRight, ← NatTrans.comp_app, ← Functor.map_comp]
    rw [← Category.assoc ((B.assoc le_rfl (h.trans h') le_rfl c _ e).hom), Iso.eq_comp_inv,
      Category.assoc, ← B.pentagon le_rfl h h' le_rfl c X Y e, reassoc_of% hinv]

end BraidedDualizability.TensModel.Collage

end
