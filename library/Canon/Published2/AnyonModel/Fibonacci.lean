/-
The R-symbols of the Fibonacci anyons.
-/
import Canon.YangLee.StringNet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The R-symbols of the Fibonacci anyons

The Fibonacci anyons have a vacuum `1` and one particle `τ`, with `τ × τ = 1 + τ`.  Their F-symbols
are those of the golden string net, `YangLee.StringNet.fSymbol s` for the square root `s` of the
golden ratio.  With the R-symbols of this file they form a braided theory.

## Main definition

* `Published2.AnyonModel.fibonacciR`: the R-symbols.
-/

noncomputable section

namespace Published2.AnyonModel

open Complex Real YangLee.StringNet

/-- The R-symbols `R^{ab}_c` of the Fibonacci anyons, the phases by which the counterclockwise
exchange of `a` and `b` acts when their total charge is `c`: for two particles `τ` these are
`R^{ττ}_1 = e^{-4πi/5}` and `R^{ττ}_τ = e^{3πi/5}`, and the exchange with the vacuum is trivial.
The value is zero when `c` does not occur in `a × b`.

See more: bfn-measurement-only-interferometry p.50
See more: rowell-stong-wang-classification-mtc p.37
Convention: `false` is the vacuum and `true` the particle `τ`, as in `YangLee.StringNet`. -/
def fibonacciR (a b c : Bool) : ℂ :=
  if vertexAllowed a b c then
    if a && b then if c then cexp (3 * π * I / 5) else cexp (-4 * π * I / 5) else 1
  else 0

end Published2.AnyonModel

end
