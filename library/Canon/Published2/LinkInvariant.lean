/-
Invariants of links with numbered components.
-/
import Canon.Knot.Basic

/-!
# Link invariants

A link invariant is a function on links whose value depends only on the isotopy class of the link.
For many invariants, such as linking numbers and the Kontsevich integral, the components have to be
numbered.

## Main definition

* `Published2.IsLinkInvariant f`: the function `f` of parametrized links is a link invariant.
-/

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {S : Type*}

/-- A function `f` on the links with `n` components in `M` is a **link invariant** if its value
depends only on the isotopy class of the link: isotopic links have the same value.  For `n = 1` it
is a knot invariant.

See more: purcell-hyperbolic-knot-theory p.18
See more: cdm-vassiliev-book p.41
Convention: the components of a link are oriented and numbered, and an isotopy respects this; a function that depends neither on the numbers is one on `Knot.Link.Class`. -/
def IsLinkInvariant (f : Knot.Link I M n → S) : Prop :=
  ∀ L L' : Knot.Link I M n, L.IsotopicB L' → f L = f L'

end Published2
