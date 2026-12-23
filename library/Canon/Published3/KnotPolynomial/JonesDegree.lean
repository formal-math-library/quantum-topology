/-
The maximum and the minimum degree of the coloured Jones polynomials of a knot.
-/
import Canon.LinkPoly.ColoredJonesRatio

/-!
# The degrees of the coloured Jones polynomials

The coloured Jones function of a knot `K` is the sequence of the Laurent polynomials `J_{K,n}(q)`
for the representations of dimension `n + 1`, with the value `1` on the unknot.  Its maximum and
minimum degree in `q` are two functions of `n`, which for large `n` are quadratic quasi-polynomials
and whose growth gives the Jones slopes of the knot.

## Main definitions

* `Published3.maxJonesDegree D o n`: the maximum degree `δ_K(n)`, read off an oriented diagram
  `(D, o)` of `K`.
* `Published3.minJonesDegree D o n`: the minimum degree `δ*_K(n)`.
-/

namespace Published3

open Diagram LinkPoly

/-- The **maximum degree** `δ_K(n)` of the coloured Jones function of a knot `K`, read off an
oriented diagram `(D, o)` of `K`: the highest power of `q` in `J_{K,n}(q)`, the coloured Jones
polynomial for the representation of dimension `n + 1` with the value `1` on the unknot.  So
`J_{K,0} = 1`, and `J_{K,1}` is the Jones polynomial, `q + q ^ 3 - q ^ 4` for the right-handed
trefoil.

See more: garoufalidis-jones-slopes p.2
See more: garoufalidis-jones-slopes p.4
Convention: the colour `n` is the highest weight, the representation having dimension `n + 1`; `q = A ^ (-4)` for the variable `A` of the Kauffman bracket; the knot enters through an oriented diagram, and the same expression is taken for a diagram of a link, where the degree can be half-integral. -/
noncomputable def maxJonesDegree (D : PD) (o : D.Orientation) (n : ℕ) : ℚ :=
  maxQDegree (coloredJonesRatio D o (n + 1))

/-- The **minimum degree** `δ*_K(n)` of the coloured Jones function of a knot `K`, read off an
oriented diagram `(D, o)` of `K`: the lowest power of `q` in `J_{K,n}(q)`, the coloured Jones
polynomial for the representation of dimension `n + 1` with the value `1` on the unknot.

See more: garoufalidis-jones-slopes p.2
See more: garoufalidis-jones-slopes p.5
Convention: the colour `n` is the highest weight, the representation having dimension `n + 1`; `q = A ^ (-4)` for the variable `A` of the Kauffman bracket; the knot enters through an oriented diagram, and the same expression is taken for a diagram of a link, where the degree can be half-integral. -/
noncomputable def minJonesDegree (D : PD) (o : D.Orientation) (n : ℕ) : ℚ :=
  minQDegree (coloredJonesRatio D o (n + 1))

end Published3
