/-
Handle cobordisms read backwards.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.CGP.UnitBall.CoBall.Core
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic

/-!
# Reversed handle cobordisms

The space of a handle cobordism with the opposite orientation is a bordism back from the glued
surface, which cuts it open along the glued circle.  Its graph is the vertical ribbons and the
arc, with upward sense turned over: the arc comes down to the foot of each glued circle from
inside.

## Main definitions

* `BordismPresentation.ModularFunctor.cohandleFigure`: the figure of a reversed handle.
* `BordismPresentation.ModularFunctor.IsCohandle G X Y E W`: `W` is a reversed handle of `G`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set
open CGP.UnitBall (flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface} (X : SmoothModel S) (a b : S.index)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of a reversed handle read through `q`: the verticals at the circles in `K` and at
the feet `a`, `b`, run through from the height `1` to `0`, and the expression `E` in the column of
the arc with the height reflected. -/
def cohandleFigure {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] (q : X.surface.carrier × ℝ → W)
    (K : Set S.index) (l : S.index → C) (r : ℝ) {V V' : C}
    (E : RibbonDiagramB C (.of (V', false)) (.of (V, true))) : BordismFigure C W :=
  verticalPart ((fun i => X.mark i (l i)) '' K) (Ioo 0 1) (fun t x => q (x, 1 - t)) ⊔
    verticalPart {X.mark a V, X.mark b V'} (Ico (3 / 4) 1) (fun t x => q (x, 1 - t)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q r ∘ flipHeight) (columnFigure E)

variable {T : ParametrizedSurface} {a b}

/-- `W` is a reversed handle cobordism of the gluing `G` between the models `Y` and `X`: with
the opposite orientation its space is that of a handle cobordism, and it has the reversed figure,
drawn at the radius `1 / 4`, for the labels, the colours at the feet and the expression `E`. -/
def IsCohandle (G : Gluing S a b T) (X : SmoothModel S) (Y : SmoothModel T) {lS : S.index → C}
    {l : T.index → C} {V V' : C} (E : RibbonDiagramB C (.of (V', false)) (.of (V, true)))
    (W : DecoratedCobordism (Y.decorate l) (X.decorate lS)) : Prop :=
  lS a = V ∧ lS b = V' ∧ (∀ j, lS (G.keep j) = l j) ∧ W.weight = 0 ∧
    ∃ q : X.surface.carrier × ℝ → W.toBordismB.carrier,
      IsHandleMap G X Y (BordismB.reverse W.toBordismB) q (1 / 4) ∧
        W.graph.figure = cohandleFigure X a b q (range G.keep) lS (1 / 4) E

end BordismPresentation.ModularFunctor

end
