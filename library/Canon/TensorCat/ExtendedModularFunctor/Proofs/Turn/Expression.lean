/-
The expression of a coupon turned round on its arc.
-/
import Canon.RibbonDiagram.Figure

/-!
# The expression of a turned coupon

A coupon `g : p ⟶ qᘁ` on an arc, seen from the other end, is the coupon between a lower turn of
the colour `p`, an elementary cup, and an upper turn of the colour `q`, a cap against the
elementary direction.  The turns and the coupon stand in slabs of height `1 / 8`, with slides
between, and the rows put the three lines at equal distances.

## Main definitions

* `BordismPresentation.ModularFunctor.turnedExpr g R`: the expression, with `R` for the upper
  turn.
* `BordismPresentation.ModularFunctor.turnedFigure g`: its figure with the arc as upper turn.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row with the point `a` at the second quarter and nothing to the right. -/
abbrev turnLowRow (a : C × Bool) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.unit.tensor (.of a)).tensor .unit

/-- The row with the points `a`, `b`, `c` at the second, third and fourth quarters. -/
abbrev turnRow (a b c : C × Bool) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.unit.tensor (.of a)).tensor ((FreeMonoidalCategory.of b).tensor (.of c))

/-- The row with the points `a`, `b`, `c` at the first, second and third quarters. -/
abbrev turnHighRow (a b c : C × Bool) : FreeMonoidalCategory (C × Bool) :=
  ((FreeMonoidalCategory.of a).tensor (.of b)).tensor ((FreeMonoidalCategory.of c).tensor .unit)

/-- The lower slide and the lower turn. -/
def turnLowExpr (q p : C) :
    RibbonDiagramB C (.of (q, true)) (turnRow (q, true) (p, true) (p, false)) :=
  (RibbonDiagramB.struct
    ((λ_ (FreeMonoidalCategory.of (q, true))).inv ≫ (ρ_ _).inv :
      FreeMonoidalCategory.of (q, true) ⟶ turnLowRow (q, true))).comp
    ((RibbonDiagramB.id _).tensor (RibbonDiagramB.cup p))

/-- The rebracketing above the coupon. -/
def turnShift (q p : C) : turnRow (q, true) (q, false) (p, false) ⟶
    turnHighRow (q, true) (q, false) (p, false) :=
  ((λ_ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).inv ≫ (𝟙 _ ⊗ₘ (ρ_ _).inv)

/-- The coupon between the two turns, with the rebracketing above it. -/
def turnMidExpr {q p : C} (g : p ⟶ qᘁ) :
    RibbonDiagramB C (turnRow (q, true) (p, true) (p, false))
      (turnHighRow (q, true) (q, false) (p, false)) :=
  ((RibbonDiagramB.id _).tensor
    ((RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).tensor (RibbonDiagramB.id _))).comp
    (RibbonDiagramB.struct (turnShift q p))

/-- The upper turn and the slide back to the middle. -/
def turnTopExpr {q : C} (p : C)
    (R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit) :
    RibbonDiagramB C (turnHighRow (q, true) (q, false) (p, false)) (.of (p, false)) :=
  ((R.tensor (RibbonDiagramB.id _)).comp (RibbonDiagramB.struct
    ((λ_ _).hom ≫ (ρ_ (FreeMonoidalCategory.of (p, false))).hom :
      FreeMonoidalCategory.unit.tensor ((FreeMonoidalCategory.of (p, false)).tensor .unit) ⟶
        .of (p, false)))).comp
    ((RibbonDiagramB.id _).comp (RibbonDiagramB.id _))

/-- **The turned coupon**, with `R` for the upper turn. -/
def turnedExpr {q p : C} (g : p ⟶ qᘁ)
    (R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit) :
    RibbonDiagramB C (.of (q, true)) (.of (p, false)) :=
  ((turnLowExpr q p).comp (turnMidExpr g)).comp (turnTopExpr p R)

/-- The upper turn and the slide back to the middle, as a figure with the plain arc. -/
def turnTopFigure (q p : C) : Figure C :=
  ((((Boundary.arcsFigure false 0 (RibbonDiagramB.point (q, false))).map
        (Block.tube fun _ => Block.lHalf) ⊔
      (RibbonDiagramB.id ((FreeMonoidalCategory.of (p, false)).tensor .unit)).figure.map
        (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
    (RibbonDiagramB.struct
      ((λ_ _).hom ≫ (ρ_ (FreeMonoidalCategory.of (p, false))).hom :
        FreeMonoidalCategory.unit.tensor ((FreeMonoidalCategory.of (p, false)).tensor .unit) ⟶
          .of (p, false))).figure.map (squeeze true))).map (squeeze false) ⊔
    ((RibbonDiagramB.id (FreeMonoidalCategory.of (p, false))).comp
      (RibbonDiagramB.id _)).figure.map (squeeze true)

/-- **The figure of the turned coupon** with the plain arc as upper turn. -/
def turnedFigure {q p : C} (g : p ⟶ qᘁ) : Figure C :=
  ((turnLowExpr q p).comp (turnMidExpr g)).figure.map (squeeze false) ⊔
    (turnTopFigure q p).map (squeeze true)

end BordismPresentation.ModularFunctor

end
