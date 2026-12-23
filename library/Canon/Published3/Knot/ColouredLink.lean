/-
Coloured links.
-/
import Canon.Knot.Basic

/-!
# Coloured links

A coloured link is an oriented link together with a colour for each of its components.  Coloured
links are what the coloured Jones polynomial and the other quantum invariants of links are defined
for, the colours being representations or numbers that stand for them.

## Main definitions

* `Published3.ColouredLink`: links with a colour for each component.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A coloured link with `n` components in the manifold `M`, with colours of the type `C`: an
oriented link `L` together with a colour for each of its components.

See more: hogancamp-mellit-torus-link-homology p.18
Convention: the colours may be of any type, and the link may lie in any smooth manifold; in the source the colours are natural numbers and the link lies in ℝ³. -/
structure ColouredLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (n : ℕ) (C : Type*) where
  /-- The link without its colours. -/
  link : Knot.Link I M n
  /-- The colour of each component. -/
  colour : Fin n → C

end Published3
