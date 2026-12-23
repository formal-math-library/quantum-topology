/-
Admissible colourings of the edges of a tetrahedron at a level.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.TuraevViro.Admissible

/-!
# Admissible colourings of a tetrahedron

At a level `r ≥ 3` a colouring of a tetrahedron assigns a colour in `{0, …, r - 2}` to each of
its six edges (for a truncated tetrahedron, to the six edges that are not edges of the truncation
triangles).  It is admissible when the colours of the three edges of each of the four faces form
an admissible triple.

## Main definitions

* `TuraevViro.IsAdmissibleTetColouring r c`: the colouring `c` of the six edges of a tetrahedron
  is admissible at the level `r`.
-/

namespace TuraevViro

/-- The colouring `c` of the six edges of a tetrahedron with vertices `0, 1, 2, 3` is admissible
at the level `r`: for any three distinct vertices `a`, `b`, `d`, that is, for each of the four
faces, the colours of the three edges `{a, b}`, `{a, d}`, `{b, d}` of the face form an admissible
triple at the level `r`.  In particular every colour lies in `I_r = {0, …, r - 2}`.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: the edges are the sets of two vertices; a face is named by its three vertices, in every order (admissibility of a triple does not depend on the order); for `r < 3` the conditions of `Admissible` are kept. -/
def IsAdmissibleTetColouring (r : ℕ) (c : TetEdge → ℕ) : Prop :=
  ∀ (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
    Admissible r (c ⟨{a, b}, Finset.card_pair hab⟩) (c ⟨{a, d}, Finset.card_pair had⟩)
      (c ⟨{b, d}, Finset.card_pair hbd⟩)

instance (r : ℕ) (c : TetEdge → ℕ) : Decidable (IsAdmissibleTetColouring r c) := by
  unfold IsAdmissibleTetColouring
  infer_instance

end TuraevViro
