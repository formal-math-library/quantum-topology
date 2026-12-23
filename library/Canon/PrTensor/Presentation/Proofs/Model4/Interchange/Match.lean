import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneInterchange
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Transpose

/-!
# Matching balanced functors across four boxes of a plane

Take four boxes of a plane meeting at a corner, over `i ≤ j ≤ l` and `p ≤ q ≤ r`. A functor `K` on
the two composites along `P`, balanced over the box from `i` to `l` at `q`, matches a functor `H`
on the two composites along `Q`, balanced over the box from `p` to `r` at `j`, when they agree on
quadruples compatibly with the balancings over the four inner half-boxes. Matching is symmetric
under transposition, and the two compositions into the box from `(i, p)` to `(l, r)` match.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.Match`: matching functors.
* `BraidedDualizability.BrTensModel.Plane.Match.rowIso`: the agreement with the middle pairs
  exchanged.
* `BraidedDualizability.BrTensModel.Plane.Match.flip`: the match in the transposed plane.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel
open Transpose (bimap_id_left bimap_id_right)

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

variable {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
  (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]

/-- Balanced functors on the two composites along `P`. -/
abbrev RowsFunctor :=
  BalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
    ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L

/-- Balanced functors on the two composites along `Q`. -/
abbrev ColsFunctor :=
  BalancedFunctor k ((A.row p r (g.trans g')).Cell j j le_rfl)
    ((A.row p r (g.trans g')).Cell i j h) ((A.row p r (g.trans g')).Cell j l h') L

variable {L} (K : A.RowsFunctor h h' g g' L) (H : A.ColsFunctor h h' g g' L)

/-- Functors on the composites along `P` and on those along `Q` that agree on quadruples,
compatibly with both balancings. -/
structure Match where
  /-- The agreement on quadruples. -/
  iso : restrictBoth K.toFunctor ((A.colProd h h').pairs p q g) ((A.colProd h h').pairs q r g') ≅
    TensModel.quadFunctor ((A.col i j h).balanced g g') ((A.col j l h').balanced g g') H.toFunctor
  /-- It commutes with the balancings of the short composites along `Q`. -/
  commutes_col : (TensModel.balancing ((A.colProd h h').baseActions g g') K).Commutes
    (TensModel.quadBalancing ((A.col i j h).balanced g g') ((A.col j l h').balanced g g')
      H.toFunctor) fun x y => (iso.hom.app x).app y
  /-- It commutes with the balancings of the short composites along `P`. -/
  commutes_row : (TensModel.balancing ((A.vprod g g').baseActions h h') H).Commutes
    (TensModel.quadBalancing ((A.row p q g).balanced h h') ((A.row q r g').balanced h h')
      K.toFunctor) fun x y => (iso.inv.app (x.1, y.1)).app (x.2, y.2)

variable {A h h' g g' K H}

namespace Match

variable (M : A.Match h h' g g' K H)

/-- The comparison on a quadruple. -/
abbrev app (a : A.Cell i j h p q g) (b : A.Cell j l h' p q g) (c : A.Cell i j h q r g')
    (d : A.Cell j l h' q r g') :
    (K.toFunctor.obj ((A.row p q g).mul h h' a b)).obj ((A.row q r g').mul h h' c d) ≅
      (H.toFunctor.obj (A.vmul g g' h a c)).obj (A.vmul g g' h' b d) :=
  (M.iso.app (a, b)).app (c, d)

/-- The agreement is natural in the four objects. -/
theorem naturality {a a' : A.Cell i j h p q g} (f₁ : a ⟶ a') {b b' : A.Cell j l h' p q g}
    (f₂ : b ⟶ b') {c c' : A.Cell i j h q r g'} (f₃ : c ⟶ c') {d d' : A.Cell j l h' q r g'}
    (f₄ : d ⟶ d') :
    bimap K.toFunctor ((A.row p q g).mulHom h h' f₁ f₂) ((A.row q r g').mulHom h h' f₃ f₄) ≫
        (M.app a' b' c' d').hom =
      (M.app a b c d).hom ≫ bimap H.toFunctor ((A.vprod g g').map h f₁ f₃)
        ((A.vprod g g').map h' f₂ f₄) := by
  have n₁ := congr_app (M.iso.hom.naturality
    ((f₁ ×ₘ f₂) : ((a, b) : _ × _) ⟶ (a', b'))) (c, d)
  have n₂ := (M.iso.hom.app (a', b')).naturality
    ((f₃ ×ₘ f₄) : ((c, d) : _ × _) ⟶ (c', d'))
  simp only [bimap, Category.assoc]
  refine (congrArg (_ ≫ ·) n₂).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bimap_comp H.toFunctor _ _ _ _))

/-- The inverse agreement is natural in the four objects. -/
theorem naturality_inv {a a' : A.Cell i j h p q g} (f₁ : a ⟶ a') {b b' : A.Cell j l h' p q g}
    (f₂ : b ⟶ b') {c c' : A.Cell i j h q r g'} (f₃ : c ⟶ c') {d d' : A.Cell j l h' q r g'}
    (f₄ : d ⟶ d') :
    bimap H.toFunctor ((A.vprod g g').map h f₁ f₃) ((A.vprod g g').map h' f₂ f₄) ≫
        (M.app a' b' c' d').inv =
      (M.app a b c d).inv ≫ bimap K.toFunctor ((A.row p q g).mulHom h h' f₁ f₂)
        ((A.row q r g').mulHom h h' f₃ f₄) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, M.naturality]

/-- The agreement with the middle pairs exchanged. -/
def rowIso :
    restrictBoth H.toFunctor ((A.vprod g g').pairs i j h) ((A.vprod g g').pairs j l h') ≅
      TensModel.quadFunctor ((A.row p q g).balanced h h') ((A.row q r g').balanced h h')
        K.toFunctor :=
  NatIso.ofComponents (fun x => NatIso.ofComponents
    (fun y => (M.app x.1 y.1 x.2 y.2).symm) (fun {y y'} f => by
      have e := M.naturality_inv (𝟙 x.1) f.1 (𝟙 x.2) f.2
      rw [(A.vprod g g').map_id, bimap_id_left, Collage.mulHom_id_left, Collage.mulHom_id_left] at e
      exact e))
    (fun {x x'} f => NatTrans.ext (funext fun y => by
      have e := M.naturality_inv f.1 (𝟙 y.1) f.2 (𝟙 y.2)
      rw [(A.vprod g g').map_id, bimap_id_right, Collage.mulHom_id_right, Collage.mulHom_id_right]
        at e
      exact e))

/-- A match, read in the transposed plane. -/
def flip : A.transpose.Match g g' h h' H K where
  iso := M.rowIso
  commutes_col := M.commutes_row
  commutes_row := M.commutes_col

end Match
end Plane
end BraidedDualizability.BrTensModel

end
