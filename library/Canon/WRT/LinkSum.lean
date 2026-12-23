/-
The sum of Reshetikhin and Turaev of a framed link in the 3-sphere, before normalisation.
-/
import Canon.WRT.Bracket
import Canon.Diagram.FramedDiagram

/-!
# The sum of Reshetikhin and Turaev of a framed link

The invariant `τ_ζ` of Reshetikhin and Turaev of a framed link in the 3-sphere is a quotient: its
numerator `I_ζ(L)` is the coloured Jones polynomial of the link with the Kirby colour on every
component, evaluated at the root of unity, and its denominator is a product of powers of the same
numbers for the unknots with framing `1` and `-1`.  This file contains the numerator.  It is
computed on a diagram of the link; that the number does not depend on the diagram is a theorem, so
the definition is a relation.

## Main definitions

* `WRT.IsLinkSum r A L s`: the number `s` is a value of the sum `I_ζ(L)` of level `r` of the
  framed link `L` in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

/-- The number `s` is a value of the sum `I_ζ(L)` of Reshetikhin and Turaev, of level `r ≥ 2`, of
the framed link `L` in the 3-sphere, where `A` is the variable of the Kauffman bracket: the
coloured Jones polynomial of `L` with the colour `Ω_r = ∑_{i=0}^{r-2} [i+1] V_i` on every
component, evaluated at the root of unity.

The values are the numbers computed by `WRT.colouredSum A {0, …, r - 2}` on the diagrams of `L`:
the Kauffman brackets at `A` of the oriented codes `(D, o)` of diagrams of the link of `L`, with
the framings of `L` written on their components and every component coloured by the Kirby colour
`ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`.

See more: habiro-unified-wrt p.37
Convention: a relation, as independence of the diagram is a theorem; `A` is the Kauffman bracket variable, the source's `ζ^{1/4}` being `-A` and its `V_i` being `(-1)^i e_i`; there is no value for `r < 2`; any unit `A` is allowed, the source's being the primitive `4r`-th roots of unity. -/
def IsLinkSum {n : ℕ} (r : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ) : Prop :=
  2 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
    D.IsFramedDiagramOfSphere o f L ∧ s = colouredSum A (Finset.range (r - 1)) D o f

end WRT
