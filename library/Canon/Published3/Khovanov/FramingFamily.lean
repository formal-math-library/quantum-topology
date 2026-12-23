/-
Smooth families of framings of flow categories.
-/
import Canon.StatementNotions.FlowFraming

/-!
# Smooth families of framings of a flow category

The space of a framed flow category does not change if the neat immersion of the flow category and
its coherent framing move smoothly, as long as they are a neat immersion and a coherent framing at
every time.

## Main definitions

* `Published3.IsFramingFamily b ι φ`: the framings `(ι(t), φ(t))` form a smooth family.
-/

universe u

open CategoryTheory StatementNotions StatementNotions.FlowCategory

namespace Published3

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- A **smooth one-parameter family of framings** of the flow category of a diagram on the cube:
for every `t` in `[0, 1]` there are a neat immersion `ι(t)` and a coherent framing `φ(t)` of it, and
both depend smoothly on `t`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.20
Convention: the flow category is that of a diagram on the cube, with the number of ones plus `b` as the grading; `ι(t)` is an immersion and need not be an embedding. -/
def IsFramingFamily (b : ℕ) (ι : unitInterval → PointMap F d) (φ : unitInterval → FrameMap F d) :
    Prop :=
  IsFramedFamily b ι φ

end Published3
