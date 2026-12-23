import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.HExpansion

/-!
# Alternating sums over sublinks in colour two

For a set `S` of components of a diagram, the alternating sum over the subsets `U` of `S` of
`(-[2]) ^ |S \ U|` times the coloured Jones value in the two-dimensional colour on `U` and the
trivial colour elsewhere, the self-writhes of `U` taken off the framings, expanded at `A = exp h`.

## Main definitions

* `Canon.LinkDiagram.altTwo`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial

namespace Canon.LinkDiagram

/-- The alternating sum over the sublinks inside `S` of the zero-framed values in colour two, with
`A = exp h`. -/
def altTwo (D : LinkDiagram) (S : Finset D.Component) : PowerSeries ℚ :=
  expSubst 1 (∑ U ∈ S.powerset, (-bracketQInt 2) ^ #(S \ U) *
    (T (-3 * ∑ i ∈ U, D.selfWrithe i) * D.framedColoredJones fun i => if i ∈ U then 2 else 1))

end Canon.LinkDiagram

end
