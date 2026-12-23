import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Match

/-!
# The two compositions into the outer box match

In four boxes of a plane meeting at a corner, composition along `Q` of the composites along `P`
and composition along `P` of the composites along `Q` match through the interchange, and so they
do after any functor out of the outer box.

## Main results

* `BraidedDualizability.BrTensModel.Plane.rowsPostcomp`,
  `BraidedDualizability.BrTensModel.Plane.colsPostcomp`: the two compositions followed by a functor.
* `BraidedDualizability.BrTensModel.Plane.matchComposite`: they match.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- The image of a square, one edge of which is a composite of three morphisms. -/
theorem map_square₃₁ {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a₀ a₁ a₂ a₃ a₄ a₅ : C}
    {a : a₀ ⟶ a₁} {b : a₁ ⟶ a₂} {c : a₂ ⟶ a₃} {d : a₃ ⟶ a₅} {e : a₀ ⟶ a₄} {f : a₄ ⟶ a₅}
    (w : (a ≫ b ≫ c) ≫ d = e ≫ f) :
    (F.map a ≫ F.map b ≫ F.map c) ≫ F.map d = F.map e ≫ F.map f := by
  simp only [← Functor.map_comp, w]

/-- The image of a commutative square. -/
theorem map_square₁₁ {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a₀ a₁ a₂ a₃ : C}
    {a : a₀ ⟶ a₁} {b : a₁ ⟶ a₃} {c : a₀ ⟶ a₂} {d : a₂ ⟶ a₃} (w : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  simp only [← Functor.map_comp, w]

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

variable {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  (T : CocontinuousLinearFunctor k (A.Cell i l (h.trans h') p r (g.trans g')) L)

/-- Composition along `Q` is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_col :
    IsCocontinuousBilinear k ((A.col i l (h.trans h')).balanced g g').toFunctor :=
  ⟨fun X => (A.col i l (h.trans h')).cocontinuous_left g g' X,
    fun Y => (A.col i l (h.trans h')).cocontinuous_right g g' Y⟩

/-- Composition along `P` is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_row :
    IsCocontinuousBilinear k ((A.row p r (g.trans g')).balanced h h').toFunctor :=
  ⟨fun X => (A.row p r (g.trans g')).cocontinuous_left h h' X,
    fun Y => (A.row p r (g.trans g')).cocontinuous_right h h' Y⟩

/-- Composition along `Q` followed by a functor out of the outer box. -/
abbrev rowsPostcomp : CocontinuousBalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
    ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L :=
  (BalancedFunctor.cocontinuousPostcomp (A.isCocontinuousBilinear_col h h' g g') L).obj T

/-- Composition along `P` followed by a functor out of the outer box. -/
abbrev colsPostcomp : CocontinuousBalancedFunctor k ((A.row p r (g.trans g')).Cell j j le_rfl)
    ((A.row p r (g.trans g')).Cell i j h) ((A.row p r (g.trans g')).Cell j l h') L :=
  (BalancedFunctor.cocontinuousPostcomp (A.isCocontinuousBilinear_row h h' g g') L).obj T

/-- The two compositions followed by a functor match. -/
def matchComposite :
    A.Match h h' g g' (A.rowsPostcomp h h' g g' T).obj (A.colsPostcomp h h' g g' T).obj where
  iso := NatIso.ofComponents
    (fun x => NatIso.ofComponents
      (fun y => T.obj.mapIso (((pairsInterchange (A.colProd h h') g g').app x).app y))
      fun {_ _} f =>
        (map_square₁₁ T.obj
          (((pairsInterchange (A.colProd h h') g g').hom.app x).naturality f)).trans
          (congrArg (_ ≫ ·) (T.obj.map_comp _ _)))
    fun {_ _} f => NatTrans.ext (funext fun y =>
      (map_square₁₁ T.obj
        (congr_app ((pairsInterchange (A.colProd h h') g g').hom.naturality f) y)).trans
        (congrArg (_ ≫ ·) (T.obj.map_comp _ _)))
  commutes_col := fun x c y =>
    (map_square₃₁ T.obj (pairsInterchange_commutes (A.colProd h h') g g' x c y)).trans
      (congrArg (_ ≫ ·) (T.obj.map_comp _ _))
  commutes_row := fun x c y =>
    (map_square₃₁ T.obj (pairsInterchange_commutes (A.vprod g g') h h' x c y)).trans
      (congrArg (_ ≫ ·) (T.obj.map_comp _ _))

end Plane

end BraidedDualizability.BrTensModel

end
