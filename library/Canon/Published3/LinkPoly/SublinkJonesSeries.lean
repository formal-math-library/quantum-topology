/-
The coloured Jones polynomial of a link with Habiro's colour `P_1` on some of its components.
-/
import Canon.LinkPoly.MultiColoredJones
import Canon.RingTheory.PowerSeries.ExpExpansion

/-!
# The colour `P_1` on some components of a link

The coloured Jones polynomial of a link is linear in the colour of each component, so that a
component can be coloured by an element of the representation ring of quantum `sl₂`.  The element
`P_1 = V_1 - [2]`, where `V_1` is the representation of dimension two, is the first of Habiro's
basis elements, and the round circle has the value zero for it.  By linearity the value of a link
with this colour on some components is an alternating sum over sublinks.

## Main definition

* `Published3.sublinkJonesSeries D o S`: this value for a diagram and a set `S` of its components,
  as a power series in `h`.
-/

namespace Published3

open Diagram LaurentPolynomial

/-- The value of the coloured Jones polynomial of a link for the colour `P_1 = V_1 - [2]` on the
components in `S` and the trivial colour on the others, as a power series in `h`.  It is the
alternating sum of `(-[2]) ^ (|S| - |U|) * J_U` over the subsets `U` of `S`, where `J_U` is the
Jones polynomial of the sublink with the components in `U`, all its framings being zero, which is
`[2]` for the round circle.  The link is given by an oriented diagram, the polynomial is written in
the variable `A` of the Kauffman bracket, with `[2] = A ^ 2 + A ^ (-2)`, and `A = e^(h/4)` is put.

See more: habiro-unified-wrt p.20
See more: habiro-unified-wrt p.21
Convention: the source's `v = e^(h/2)` is `A ^ 2`, and its `q = e^h` is `A ^ 4`; all framings are zero, whatever the diagram. -/
noncomputable def sublinkJonesSeries (D : PD) (o : D.Orientation) (S : Finset D.Component) :
    PowerSeries ℚ :=
  LaurentPolynomial.expExpansion (1 / 4) (∑ U ∈ S.powerset, (-(T 2 + T (-2))) ^ (S \ U).card *
    ((-1) ^ U.card * LinkPoly.multiColoredJones D o fun k => if k ∈ U then 1 else 0))

end Published3
