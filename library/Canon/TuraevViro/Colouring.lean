/-
Admissible colourings of the edges of a triangulation by glued tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.TuraevViro.Admissible
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Admissible colourings

A colouring of a triangulation at the level `r` assigns a colour in `{0, …, r - 2}` to every edge.
It is admissible when the colours of the three edges of every triangle form an admissible triple.
The Turaev–Viro state sums run over the admissible colourings.

## Main definitions

* `TuraevViro.GluedTetrahedra.admissibleColourings`: the set `A_r` of admissible colourings.
-/

namespace TuraevViro

namespace GluedTetrahedra

/-- The colour that a colouring `c` of the edges of `T` gives to the edge of the tetrahedron `t`
joining its distinct vertices `a` and `b`. -/
def colour {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (c : T.Edge → ℕ) (t : T.Tet)
    (a b : Fin 4) (h : a ≠ b) : ℕ :=
  c (T.edge t ⟨{a, b}, Finset.card_pair h⟩)

/-- The colours of the three edges of the side `(t, a)` of a tetrahedron: if `b₀ < b₁ < b₂` are the
vertices of `t` other than `a`, these are the colours of `{b₀, b₁}`, `{b₀, b₂}` and `{b₁, b₂}`. -/
def sideColours {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (c : T.Edge → ℕ)
    (x : T.Tet × Fin 4) : ℕ × ℕ × ℕ :=
  (T.colour c x.1 (x.2.succAbove 0) (x.2.succAbove 1)
      (Fin.succAbove_right_injective.ne (by decide)),
    T.colour c x.1 (x.2.succAbove 0) (x.2.succAbove 2)
      (Fin.succAbove_right_injective.ne (by decide)),
    T.colour c x.1 (x.2.succAbove 1) (x.2.succAbove 2)
      (Fin.succAbove_right_injective.ne (by decide)))

/-- The set `A_r` of admissible colourings of a triangulation at the level `r`: the maps `c` from
the edges to `{0, …, r - 2}` such that, for every tetrahedron, the colours of the three edges of
each of its four sides form an admissible triple.  As every face is a side of a tetrahedron, these
are the colourings that are admissible on every face.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.10
Convention: the 6-tuple of colours of a tetrahedron is admissible when the triples of its four sides are; this is asked of every side of every tetrahedron. -/
noncomputable def admissibleColourings {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (r : ℕ) : Finset (T.Edge → ℕ) :=
  open Classical in
  (Fintype.piFinset fun _ : T.Edge => Finset.range (r - 1)).filter fun c =>
    ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2

end GluedTetrahedra

end TuraevViro
