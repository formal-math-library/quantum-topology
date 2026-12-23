import Mathlib.Data.List.OfFn
import Mathlib.Logic.Embedding.Basic

/-!
# Coloured-dot pictures of expressions

In the diagrammatic calculus of Soergel bimodules an expression in the simple reflections is drawn
as a row of coloured points, one point for each letter; such a row is the bottom or the top
boundary of a diagram.

* `Soergel.coloredDots colour x` is the row of colours of the expression `x`.
-/

namespace Soergel

variable {B Colour : Type*}

/-- The row of coloured dots that represents the expression `x = s_1 ⋯ s_m` in the simple
reflections, and with it the Bott–Samelson bimodule of `x`: a list of `m` colours, read from left
to right, whose `i`-th member is the colour of the `i`-th letter of `x`. Distinct simple
reflections have distinct colours, so the row determines the expression.

See more: elias-williamson-soergel-calculus p.5
See more: elias-williamson-soergel-calculus p.4
Convention: the simple reflections of the Coxeter system are indexed by a type `B`, as in Mathlib's `CoxeterSystem`, and an expression of length `m` is a function from `Fin m` to `B`; nothing else of the Coxeter system is used, so any type of letters is allowed. -/
def coloredDots (colour : B ↪ Colour) {m : ℕ} (x : Fin m → B) : List Colour :=
  List.ofFn fun i => colour (x i)

end Soergel
