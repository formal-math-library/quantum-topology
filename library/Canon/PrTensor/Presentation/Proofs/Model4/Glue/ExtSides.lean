import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueObjects
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtPentagon
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtTriangle

/-!
# Laws of a glued plane from its two sides

A chain with two added top elements has the old boxes, the box of the two last points and crossing
boxes, each cut at the shared point. So a law that passes to composite boxes holds everywhere as
soon as it holds on both sides.

## Main results

* `BraidedDualizability.BrTensModel.forall_boxes_of_restrictions`: the case distinction.
* `BraidedDualizability.BrTensModel.pentagon_of_sides`,
  `BraidedDualizability.BrTensModel.triangle_of_sides`: the coherence laws along `Q`.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {I Q : Type} [Preorder I] [Preorder Q]

/-- A property of boxes that holds on the restriction to the old points and to the two last points
and passes through the shared point holds on every box. -/
theorem forall_boxes_of_restrictions
    {Pr : ∀ i j : WithTop (WithTop I), i ≤ j → Prop}
    (old : ∀ (x y : WithTop I) (h : x ≤ y),
      Pr (Tail.oldPoints I x) (Tail.oldPoints I y) ((Tail.oldPoints I).monotone h))
    (last : ∀ (x y : WithTop PUnit.{1}) (h : x ≤ y),
      Pr (Tail.lastPoints I x) (Tail.lastPoints I y) ((Tail.lastPoints I).monotone h))
    (comp : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l),
      Pr i j h → Pr j l h' → Pr i l (h.trans h'))
    (i j : WithTop (WithTop I)) (h : i ≤ j) : Pr i j h :=
  match i, j, h with
  | some x, some y, h => old x y (WithTop.coe_le_coe.1 h)
  | some x, none, _ =>
    comp (i := ((x : WithTop I) : WithTop (WithTop I))) (WithTop.coe_le_coe.2 le_top) le_top
      (old x ⊤ le_top) (last ((PUnit.unit : PUnit.{1}) : WithTop PUnit) ⊤ le_top)
  | none, none, _ => last ⊤ ⊤ le_rfl
  | none, some y, h => absurd h (WithTop.not_top_le_coe y)

section Laws

variable {R : ∀ p q : Q, p ≤ q → Collage k (WithTop (WithTop I))}
  (V : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
    CollageProduct (R p q g) (R q r g') (R p r (g.trans g')))
  (α : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : WithTop (WithTop I)}
    (h : i ≤ j) (X : (R p q g).Cell i j h) (Y : (R q r g').Cell i j h)
    (Z : (R r s g'').Cell i j h),
    (V (g.trans g') g'').obj h ((V g g').obj h X Y) Z ≅
      (V g (g'.trans g'')).obj h X ((V g' g'').obj h Y Z))
  (nat : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : WithTop (WithTop I)}
    (h : i ≤ j) {X X' : (R p q g).Cell i j h} (f : X ⟶ X') {Y Y' : (R q r g').Cell i j h}
    (f' : Y ⟶ Y') {Z Z' : (R r s g'').Cell i j h} (f'' : Z ⟶ Z'),
    (V (g.trans g') g'').map h ((V g g').map h f f') f'' ≫ (α g g' g'' h X' Y' Z').hom =
      (α g g' g'' h X Y Z).hom ≫ (V g (g'.trans g'')).map h f ((V g' g'').map h f' f''))
  (comp : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j l : WithTop (WithTop I)}
    (h : i ≤ j) (h' : j ≤ l) (X : (R p q g).Cell i j h) (Y : (R q r g').Cell i j h)
    (Z : (R r s g'').Cell i j h) (X' : (R p q g).Cell j l h')
    (Y' : (R q r g').Cell j l h') (Z' : (R r s g'').Cell j l h'),
    ((V (g.trans g') g'').interchange h h' ((V g g').obj h X Y) Z
          ((V g g').obj h' X' Y') Z').hom ≫
        (V (g.trans g') g'').map (h.trans h')
            ((V g g').interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (α g g' g'' (h.trans h') ((R p q g).mul h h' X X')
            ((R q r g').mul h h' Y Y') ((R r s g'').mul h h' Z Z')).hom =
      (R p s ((g.trans g').trans g'')).mulHom h h' (α g g' g'' h X Y Z).hom
          (α g g' g'' h' X' Y' Z').hom ≫
        ((V g (g'.trans g'')).interchange h h' X ((V g' g'').obj h Y Z) X'
          ((V g' g'').obj h' Y' Z')).hom ≫
          (V g (g'.trans g'')).map (h.trans h') (𝟙 _)
            ((V g' g'').interchange h h' Y Z Y' Z').hom)
  (hR : ∀ p q g, (R p q g).IsMoritaDiagram)

include nat comp hR

/-- The pentagon of a glued plane follows from the pentagons of the two sides. -/
theorem pentagon_of_sides {p q r s t : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (e : s ≤ t)
    (old : ∀ (x y : WithTop I) (h : x ≤ y), ∀ X Y Z W,
      pentagonLong V α g g' g'' e ((Tail.oldPoints I).monotone h) X Y Z W =
        pentagonShort V α g g' g'' e ((Tail.oldPoints I).monotone h) X Y Z W)
    (last : ∀ (x y : WithTop PUnit.{1}) (h : x ≤ y), ∀ X Y Z W,
      pentagonLong V α g g' g'' e ((Tail.lastPoints I).monotone h) X Y Z W =
        pentagonShort V α g g' g'' e ((Tail.lastPoints I).monotone h) X Y Z W)
    {i j : WithTop (WithTop I)} (h : i ≤ j) : ∀ X Y Z W,
      pentagonLong V α g g' g'' e h X Y Z W = pentagonShort V α g g' g'' e h X Y Z W :=
  forall_boxes_of_restrictions
    (Pr := fun i j h ↦ ∀ X Y Z W, pentagonLong V α g g' g'' e (i := i) (j := j) h X Y Z W =
      pentagonShort V α g g' g'' e h X Y Z W)
    old last
    (fun h h' ↦ pentagon_of_parts V α nat comp g g' g'' e h h' ((hR p q g).universal h h')
      ((hR q r g').universal h h') ((hR r s g'').universal h h') ((hR s t e).universal h h'))
    i j h

/-- The triangle of a glued plane follows from the triangles of the two sides. -/
theorem triangle_of_sides {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
    {o : CollagePoint (R q q le_rfl)}
    (lu : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j),
      ((V le_rfl g').functor i j h).obj (o.cell i j h) ≅ 𝟭 _)
    (ru : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j),
      ((V g le_rfl).functor i j h).flip.obj (o.cell i j h) ≅ 𝟭 _)
    (lu_comp : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l)
      (Y : (R q r g').Cell i j h) (Y' : (R q r g').Cell j l h'),
      ((V le_rfl g').interchange h h' (o.cell i j h) Y (o.cell j l h') Y').hom ≫
          (V le_rfl g').map (h.trans h') (o.compIso h h').hom (𝟙 _) ≫
            (lu (h.trans h')).hom.app ((R q r g').mul h h' Y Y') =
        (R q r g').mulHom h h' ((lu h).hom.app Y) ((lu h').hom.app Y'))
    (ru_comp : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l)
      (X : (R p q g).Cell i j h) (X' : (R p q g).Cell j l h'),
      ((V g le_rfl).interchange h h' X (o.cell i j h) X' (o.cell j l h')).hom ≫
          (V g le_rfl).map (h.trans h') (𝟙 _) (o.compIso h h').hom ≫
            (ru (h.trans h')).hom.app ((R p q g).mul h h' X X') =
        (R p q g).mulHom h h' ((ru h).hom.app X) ((ru h').hom.app X'))
    (old : ∀ (x y : WithTop I) (h : x ≤ y),
      Triangle lu ru (Φ := V g g') (fun e X Z Y ↦ α g le_rfl g' e X Z Y)
        ((Tail.oldPoints I).monotone h))
    (last : ∀ (x y : WithTop PUnit.{1}) (h : x ≤ y),
      Triangle lu ru (Φ := V g g') (fun e X Z Y ↦ α g le_rfl g' e X Z Y)
        ((Tail.lastPoints I).monotone h))
    {i j : WithTop (WithTop I)} (h : i ≤ j) :
    Triangle lu ru (Φ := V g g') (fun e X Z Y ↦ α g le_rfl g' e X Z Y) h :=
  forall_boxes_of_restrictions
    (Pr := fun i j h ↦ Triangle lu ru (Φ := V g g') (fun e X Z Y ↦ α g le_rfl g' e X Z Y)
      (i := i) (j := j) h)
    old last
    (fun h h' ↦ triangle_of_parts lu ru _ (nat g le_rfl g') (comp g le_rfl g') lu_comp ru_comp h h'
      ((hR p q g).universal h h') ((hR q r g').universal h h')) i j h

end Laws

end BraidedDualizability.BrTensModel

end
