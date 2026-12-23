import Canon.PrTensor.Presentation.Proofs.Model.Spine.EndDatum
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Presentation
import Mathlib.Order.WithBot

/-!
# Tails over a last point

Given a collage with a last point and an end datum there, a tail chooses for each older point a
balanced Deligne–Kelly product with the edge and equips it with cocontinuous actions, known on
pure tensors. At the last point itself the edge takes the role of the product.

## Main definitions

* `Tail`, with `Tail.actPresentation` and `Tail.ractPresentation`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]

namespace Collage

variable (B : Collage k (WithTop I))

/-- The one-point collage at the top element. -/
abbrev lastPoint : Collage k PUnit.{1} :=
  B.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I))

/-- The cells from `x` to the top element. -/
abbrev CellTop (x : WithTop I) : Type (u + 1) := B.Cell x ⊤ le_top

/-- The endomorphism cells of the top element. -/
abbrev Last : Type (u + 1) := B.Cell (⊤ : WithTop I) ⊤ le_rfl

/-- Its monoidal structure. -/
@[implicit_reducible]
def lastMonoidal : MonoidalCategory B.Last := B.monoidal ⊤

attribute [local instance] lastMonoidal

/-- Its action on the categories towards the last point. -/
@[implicit_reducible]
def lastRightAction (x : WithTop I) : MonoidalRightAction B.Last (B.CellTop x) :=
  B.rightAction x ⊤ le_top

/-- Its action on the edge of an end datum. -/
@[implicit_reducible]
def edgeAction (D : EndDatum B.lastPoint) : MonoidalLeftAction B.Last D.edge.Obj :=
  D.leftAction

end Collage

attribute [local instance] Collage.lastMonoidal Collage.lastRightAction Collage.edgeAction

set_option genSizeOf false in
set_option genInjectivity false in
/-- Products of the cells towards the top element with an edge leaving it, with both actions given
on pure tensors. -/
structure Tail (B : Collage k (WithTop I)) (D : EndDatum B.lastPoint) where
  /-- The category from a point to the end. -/
  cat : I → PrCode k
  /-- Composition through the last point. -/
  product : ∀ x : I, BalancedFunctor k B.Last (B.CellTop x) D.edge.Obj (cat x).Obj
  /-- Each product is a balanced Deligne–Kelly product. -/
  product_universal : ∀ x, (product x).IsBalancedDeligneKellyProduct
  /-- Composition with the categories of the collage. -/
  act : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)),
    B.Cell x y h ⥤ (cat y).Obj ⥤ (cat x).Obj
  /-- The action of the collage is cocontinuous in the new cell. -/
  act_left : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) X,
    IsCocontinuousLinear k ((act h).obj X)
  /-- The action of the collage is cocontinuous in the acting cell. -/
  act_right : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) Z,
    IsCocontinuousLinear k ((act h).flip.obj Z)
  /-- Composition with the end. -/
  ract : ∀ x : I, (cat x).Obj ⥤ D.last.Obj ⥤ (cat x).Obj
  /-- The action of the end is cocontinuous in the acting object. -/
  ract_left : ∀ x Z, IsCocontinuousLinear k ((ract x).obj Z)
  /-- The action of the end is cocontinuous in the new cell. -/
  ract_right : ∀ x t, IsCocontinuousLinear k ((ract x).flip.obj t)
  /-- The value of composition on a product. -/
  actIso : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) X W n,
    ((act h).obj X).obj (((product y).toFunctor.obj W).obj n) ≅
      ((product x).toFunctor.obj (B.mul h le_top X W)).obj n
  /-- `actIso` is natural in the acting cell. -/
  actIso_param : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) {X X'} (f : X ⟶ X') W n,
    ((act h).map f).app _ ≫ (actIso h X' W n).hom =
      (actIso h X W n).hom ≫ ((product x).toFunctor.map (B.mulRight h le_top f W)).app n
  /-- `actIso` is natural in the first factor of a product. -/
  actIso_left : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) X {W W'} (g : W ⟶ W') n,
    ((act h).obj X).map (((product y).toFunctor.map g).app n) ≫ (actIso h X W' n).hom =
      (actIso h X W n).hom ≫ ((product x).toFunctor.map (B.mulLeft h le_top X g)).app n
  /-- `actIso` is natural in the second factor of a product. -/
  actIso_right : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) X W {n n'} (e : n ⟶ n'),
    ((act h).obj X).map (((product y).toFunctor.obj W).map e) ≫ (actIso h X W n').hom =
      (actIso h X W n).hom ≫ ((product x).toFunctor.obj (B.mul h le_top X W)).map e
  /-- `actIso` respects the balancings. -/
  actIso_balance : ∀ {x y : I} (h : (x : WithTop I) ≤ (y : WithTop I)) X W c n,
    ((act h).obj X).map ((product y).balance W c n).hom ≫ (actIso h X W (c ⊙ₗ n)).hom =
      (actIso h X (W ⊙ᵣ c) n).hom ≫
        ((product x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n ≫
          ((product x).balance (B.mul h le_top X W) c n).hom
  /-- The value of composition with the end on a product. -/
  ractIso : ∀ (x : I) W n t, ((ract x).obj (((product x).toFunctor.obj W).obj n)).obj t ≅
    ((product x).toFunctor.obj W).obj ((D.ract.obj n).obj t)
  /-- `ractIso` is natural in the object of the end. -/
  ractIso_param : ∀ (x : I) W n {t t'} (e : t ⟶ t'),
    ((ract x).obj (((product x).toFunctor.obj W).obj n)).map e ≫ (ractIso x W n t').hom =
      (ractIso x W n t).hom ≫ ((product x).toFunctor.obj W).map ((D.ract.obj n).map e)
  /-- `ractIso` is natural in the first factor of a product. -/
  ractIso_left : ∀ (x : I) {W W'} (g : W ⟶ W') n t,
    ((ract x).map (((product x).toFunctor.map g).app n)).app t ≫ (ractIso x W' n t).hom =
      (ractIso x W n t).hom ≫ ((product x).toFunctor.map g).app ((D.ract.obj n).obj t)
  /-- `ractIso` is natural in the second factor of a product. -/
  ractIso_right : ∀ (x : I) W {n n'} (e : n ⟶ n') t,
    ((ract x).map (((product x).toFunctor.obj W).map e)).app t ≫ (ractIso x W n' t).hom =
      (ractIso x W n t).hom ≫ ((product x).toFunctor.obj W).map ((D.ract.map e).app t)
  /-- `ractIso` respects the balancings. -/
  ractIso_balance : ∀ (x : I) W c n t,
    ((ract x).map ((product x).balance W c n).hom).app t ≫ (ractIso x W (c ⊙ₗ n) t).hom =
      (ractIso x (W ⊙ᵣ c) n t).hom ≫ ((product x).balance W c ((D.ract.obj n).obj t)).hom ≫
        ((product x).toFunctor.obj W).map (D.middle c n t).inv

namespace Tail

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint} (T : Tail B D)

/-- The new cells at any point, the edge at the top element. -/
def catTop : WithTop I → PrCode k
  | none => D.edge
  | some x => T.cat x

/-- The action on the edge as a balanced functor. -/
def edgeProduct : BalancedFunctor k B.Last (B.CellTop ⊤) D.edge.Obj D.edge.Obj where
  toFunctor := D.act
  rightExactLinear_left W := (D.act_left W).isRightExactLinear k
  rightExactLinear_right n := (D.act_right n).isRightExactLinear k
  balance W c n := D.actAssoc W c n
  balance_naturality_left f c n := D.actAssoc_left f c n
  balance_naturality_middle W _ _ g n := D.actAssoc_middle W g n
  balance_naturality_right W c _ _ e := D.actAssoc_right W c e
  pentagon W c c' n := by
    change (D.actAssoc W (B.mul le_rfl le_rfl c c') n).hom ≫
        (D.act.obj W).map (D.actAssoc c c' n).hom =
      (D.act.map (B.assoc le_rfl le_rfl le_rfl W c c').inv).app n ≫
        (D.actAssoc (B.mul le_rfl le_rfl W c) c' n).hom ≫
          (D.actAssoc W c ((D.act.obj c').obj n)).hom
    have p := D.pentagon_act W c c' n
    refine Eq.symm ((congrArg (_ ≫ ·) p.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun q ↦ NatTrans.app q n)
      ((D.act.map_comp _ _).symm.trans
        ((congrArg D.act.map (Iso.inv_hom_id _)).trans (D.act.map_id _))))
  triangle W n := D.triangle_act W n

/-- Composition through the last point. -/
def productTop : ∀ x : WithTop I,
    BalancedFunctor k B.Last (B.CellTop x) D.edge.Obj (T.catTop x).Obj
  | none => edgeProduct
  | some x => T.product x

/-- Composition with a category of the collage. -/
def actTop : ∀ {x y : WithTop I} (h : x ≤ y),
    B.Cell x y h ⥤ (T.catTop y).Obj ⥤ (T.catTop x).Obj
  | x, none, _ => (T.productTop x).toFunctor
  | some _, some _, h => T.act h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem actTop_left : ∀ {x y : WithTop I} (h : x ≤ y) X,
    IsCocontinuousLinear k ((T.actTop h).obj X)
  | some _, none, _ => fun X ↦
    (T.product_universal _).isCocontinuousBilinear.cocontinuousLinear_left X
  | none, none, _ => D.act_left
  | some _, some _, h => T.act_left h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem actTop_right : ∀ {x y : WithTop I} (h : x ≤ y) Z,
    IsCocontinuousLinear k ((T.actTop h).flip.obj Z)
  | some _, none, _ => fun Z ↦
    (T.product_universal _).isCocontinuousBilinear.cocontinuousLinear_right Z
  | none, none, _ => D.act_right
  | some _, some _, h => T.act_right h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

/-- Composition with the end. -/
def ractTop : ∀ x : WithTop I, (T.catTop x).Obj ⥤ D.last.Obj ⥤ (T.catTop x).Obj
  | none => D.ract
  | some x => T.ract x

theorem ractTop_left : ∀ x Z, IsCocontinuousLinear k ((T.ractTop x).obj Z)
  | none => D.ract_left
  | some x => T.ract_left x

theorem ractTop_right : ∀ x t, IsCocontinuousLinear k ((T.ractTop x).flip.obj t)
  | none => D.ract_right
  | some x => T.ract_right x

/-- The value of composition on a product. -/
def actTopIso : ∀ {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h) (W : B.CellTop y)
    (n : D.edge.Obj),
    ((T.actTop h).obj X).obj (((T.productTop y).toFunctor.obj W).obj n) ≅
      ((T.productTop x).toFunctor.obj (B.mul h le_top X W)).obj n
  | x, none, _ => fun X W n ↦ ((T.productTop x).balance X W n).symm
  | some _, some _, h => fun X W n ↦ T.actIso h X W n
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem actTopIso_param : ∀ {x y : WithTop I} (h : x ≤ y) {X X'} (f : X ⟶ X') W n,
    ((T.actTop h).map f).app _ ≫ (T.actTopIso h X' W n).hom =
      (T.actTopIso h X W n).hom ≫
        ((T.productTop x).toFunctor.map (B.mulRight h le_top f W)).app n
  | x, none, _ => fun f W n ↦ by
      refine (Iso.comp_inv_eq _).mpr ?_
      exact (Iso.eq_inv_comp _).mpr ((T.productTop x).balance_naturality_left f W n).symm
        |>.trans (Category.assoc _ _ _).symm
  | some _, some _, h => T.actIso_param h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem actTopIso_left : ∀ {x y : WithTop I} (h : x ≤ y) X {W W'} (g : W ⟶ W') n,
    ((T.actTop h).obj X).map (((T.productTop y).toFunctor.map g).app n) ≫
        (T.actTopIso h X W' n).hom =
      (T.actTopIso h X W n).hom ≫
        ((T.productTop x).toFunctor.map (B.mulLeft h le_top X g)).app n
  | x, none, _ => fun X W W' g n ↦ by
      refine (Iso.comp_inv_eq _).mpr ?_
      exact (Iso.eq_inv_comp _).mpr ((T.productTop x).balance_naturality_middle X g n).symm
        |>.trans (Category.assoc _ _ _).symm
  | some _, some _, h => T.actIso_left h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem actTopIso_right : ∀ {x y : WithTop I} (h : x ≤ y) X W {n n'} (e : n ⟶ n'),
    ((T.actTop h).obj X).map (((T.productTop y).toFunctor.obj W).map e) ≫
        (T.actTopIso h X W n').hom =
      (T.actTopIso h X W n).hom ≫ ((T.productTop x).toFunctor.obj (B.mul h le_top X W)).map e
  | x, none, _ => fun X W n n' e ↦ by
      refine (Iso.comp_inv_eq _).mpr ?_
      exact (Iso.eq_inv_comp _).mpr ((T.productTop x).balance_naturality_right X W e).symm
        |>.trans (Category.assoc _ _ _).symm
  | some _, some _, h => T.actIso_right h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem actTopIso_balance : ∀ {x y : WithTop I} (h : x ≤ y) X W c n,
    ((T.actTop h).obj X).map ((T.productTop y).balance W c n).hom ≫
        (T.actTopIso h X W (c ⊙ₗ n)).hom =
      (T.actTopIso h X (W ⊙ᵣ c) n).hom ≫
        ((T.productTop x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n ≫
          ((T.productTop x).balance (B.mul h le_top X W) c n).hom
  | x, none, _ => fun X W c n ↦ by
      refine (Iso.comp_inv_eq _).mpr ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Iso.eq_inv_comp _).mpr ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact (T.productTop x).pentagon X W c n
  | some _, some _, h => T.actIso_balance h
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

/-- The value of composition with the end on a product. -/
def ractTopIso : ∀ (x : WithTop I) W n t,
    ((T.ractTop x).obj (((T.productTop x).toFunctor.obj W).obj n)).obj t ≅
      ((T.productTop x).toFunctor.obj W).obj ((D.ract.obj n).obj t)
  | none => fun W n t ↦ D.middle W n t
  | some x => T.ractIso x

theorem ractTopIso_param : ∀ (x : WithTop I) W n {t t'} (e : t ⟶ t'),
    ((T.ractTop x).obj (((T.productTop x).toFunctor.obj W).obj n)).map e ≫
        (T.ractTopIso x W n t').hom =
      (T.ractTopIso x W n t).hom ≫
        ((T.productTop x).toFunctor.obj W).map ((D.ract.obj n).map e)
  | none => fun W n {_ _} e ↦ D.middle_right W n e
  | some x => T.ractIso_param x

theorem ractTopIso_left : ∀ (x : WithTop I) {W W'} (g : W ⟶ W') n t,
    ((T.ractTop x).map (((T.productTop x).toFunctor.map g).app n)).app t ≫
        (T.ractTopIso x W' n t).hom =
      (T.ractTopIso x W n t).hom ≫
        ((T.productTop x).toFunctor.map g).app ((D.ract.obj n).obj t)
  | none => fun g n t ↦ D.middle_left g n t
  | some x => T.ractIso_left x

theorem ractTopIso_right : ∀ (x : WithTop I) W {n n'} (e : n ⟶ n') t,
    ((T.ractTop x).map (((T.productTop x).toFunctor.obj W).map e)).app t ≫
        (T.ractTopIso x W n' t).hom =
      (T.ractTopIso x W n t).hom ≫
        ((T.productTop x).toFunctor.obj W).map ((D.ract.map e).app t)
  | none => fun W {_ _} e t ↦ D.middle_middle W e t
  | some x => T.ractIso_right x

theorem ractTopIso_balance : ∀ (x : WithTop I) W c n t,
    ((T.ractTop x).map ((T.productTop x).balance W c n).hom).app t ≫
        (T.ractTopIso x W (c ⊙ₗ n) t).hom =
      (T.ractTopIso x (W ⊙ᵣ c) n t).hom ≫
        ((T.productTop x).balance W c ((D.ract.obj n).obj t)).hom ≫
          ((T.productTop x).toFunctor.obj W).map (D.middle c n t).inv
  | none => fun W c n t ↦ by
      change (D.ract.map (D.actAssoc W c n).hom).app t ≫ (D.middle W ((D.act.obj c).obj n) t).hom =
        (D.middle (B.mul le_rfl le_rfl W c) n t).hom ≫
          (D.actAssoc W c ((D.ract.obj n).obj t)).hom ≫ (D.act.obj W).map (D.middle c n t).inv
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine (Iso.eq_comp_inv ((D.act.obj W).mapIso (D.middle c n t))).mpr ?_
      exact (Category.assoc _ _ _).trans (D.pentagon_actMiddle W c n t)
  | some x => T.ractIso_balance x

/-- Composition with an object of the collage, presented on pairs. -/
def actPresentation {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h) :
    PairPresentation (T.productTop y) (T.productTop x) where
  functor := (T.actTop h).obj X
  cocontinuous := T.actTop_left h X
  fst := (B.comp h le_top).obj X
  snd := 𝟭 _
  scalar c := c
  fstIso W c := (B.assoc h le_top le_rfl X W c).symm
  sndIso _ _ := Iso.refl _
  iso W n := T.actTopIso h X W n
  iso_naturality_left g n := T.actTopIso_left h X g n
  iso_naturality_right W _ _ e := T.actTopIso_right h X W e
  iso_balance W c n := by
    rw [T.actTopIso_balance h X W c n]
    exact congrArg (_ ≫ _ ≫ ·) (((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _))).trans
      (Category.comp_id _)).symm

/-- Composition with an object of the end, presented on pairs. -/
def ractPresentation (x : WithTop I) (t : D.last.Obj) :
    PairPresentation (T.productTop x) (T.productTop x) where
  functor := (T.ractTop x).flip.obj t
  cocontinuous := T.ractTop_right x t
  fst := 𝟭 _
  snd := D.ract.flip.obj t
  scalar c := c
  fstIso _ _ := Iso.refl _
  sndIso c n := (D.middle c n t).symm
  iso W n := T.ractTopIso x W n t
  iso_naturality_left g n := T.ractTopIso_left x g n t
  iso_naturality_right W _ _ e := T.ractTopIso_right x W e t
  iso_balance W c n := by
    refine (T.ractTopIso_balance x W c n t).trans (congrArg (_ ≫ ·) ?_)
    simp
    rfl

end Tail

end BraidedDualizability.TensModel

end
