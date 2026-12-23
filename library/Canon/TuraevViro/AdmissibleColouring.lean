/-
Admissible colourings of a triangulation by half-integer colours.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.TuraevViro.HalfIntegerAdmissible

/-!
# Admissible colourings of a triangulation by half-integer colours

In the convention in which the colours of the Turaev–Viro state sums at a level `r ≥ 3` are the
half-integers `0, 1/2, 1, …, (r - 2)/2`, an `r`-admissible colouring of a triangulation assigns a
colour to every edge so that the colours of the three edges of every triangle form an admissible
triple.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsAdmissibleColouring T r c`: the colouring `c` of the edges of the
  triangulation `T` by rational numbers is `r`-admissible.
-/

namespace TuraevViro

namespace GluedTetrahedra

/-- The colouring `c` of the edges of the triangulation `T` by rational numbers is an
`r`-admissible colouring: for every triangle of `T`, that is, for any three distinct vertices
`a`, `b`, `d` of any tetrahedron `t` of `T`, the colours of the three edges `{a, b}`, `{a, d}`,
`{b, d}` of `t` form an admissible triple of half-integer colours at the level `r`.  In particular
every colour lies in `I_r = {0, 1/2, 1, …, (r - 2)/2}`, every edge of `T` being an edge of a
triangle.

See more: chen-yang-volume-conjectures-rt-tv p.6
Convention: the triangles of `T` are the sides of its tetrahedra: a triangle is named by a tetrahedron and three of its vertices, in every order (admissibility does not depend on the order); the colours are rational numbers, which admissibility forces into `I_r`; for `r < 3` the same conditions are kept. -/
def IsAdmissibleColouring {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ)
    (c : T.Edge → ℚ) : Prop :=
  ∀ (t : T.Tet) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
    HalfInteger.IsAdmissibleTriple r (c (T.edge t ⟨{a, b}, Finset.card_pair hab⟩))
      (c (T.edge t ⟨{a, d}, Finset.card_pair had⟩)) (c (T.edge t ⟨{b, d}, Finset.card_pair hbd⟩))

end GluedTetrahedra

end TuraevViro
