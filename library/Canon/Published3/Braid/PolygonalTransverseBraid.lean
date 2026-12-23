/-
Transverse closed braids made of straight edges.
-/
import Canon.Diagram.Polygonal
import Canon.Knot.Transverse

/-!
# Polygonal transverse closed braids

A closed braid about the `z`-axis is an oriented link along which the polar angle `θ` increases, and
it is transverse when the contact form `α = dz + r² dθ` is positive on it.  Both conditions make
sense for links made of straight edges, where they are inequalities between the ends of the edges.

## Main definitions

* `Published3.IsPolygonalTransverseBraid v`: the closed polygons with the vertex lists `v` form a
  transverse closed braid.
-/

namespace Published3

/-- The closed polygons in `ℝ³` with the vertex lists `v` form a *polygonal transverse closed
braid*: they are simple and pairwise disjoint, so that they form a link, and with each edge directed
from its vertex `v j i` to the next one, `v j (i + 1)`, the link winds counterclockwise about the
`z`-axis and is positively transverse to the standard contact structure. So at every point `p` of
every edge the forms `r² dθ = x dy - y dx` and `α = dz + x dy - y dx` are positive on the direction
of the edge. In particular the link does not meet the axis.

See more: orevkov-shevchishin-markov-theorem-transversal p.2
Convention: the source's conditions on smooth links, asked of links made of straight edges; the axis is the `z`-axis, each polygon is directed by the order of its vertices, and the polygons are numbered. -/
def IsPolygonalTransverseBraid {k : ℕ} {m : Fin k → ℕ}
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Set.InjOn (Diagram.polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
    ∀ (j : Fin k) (i : Fin (m j + 1)), ∀ p ∈ segment ℝ (v j i) (v j (i + 1)),
      0 < p 0 * (v j (i + 1) - v j i) 1 - p 1 * (v j (i + 1) - v j i) 0 ∧
        0 < Knot.standardContactForm p (v j (i + 1) - v j i)

end Published3
