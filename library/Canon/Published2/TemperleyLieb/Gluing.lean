/-
Temperley–Lieb diagrams that are glued from two half-diagrams.
-/
import Canon.Skein.TemperleyLieb.Diagram
import Canon.TemperleyLieb.LinkModule

/-!
# Gluing half-diagrams

* `Published2.TemperleyLieb.IsGluing x y d`: the diagram `d` is glued from the half-diagram `x` and
  the mirror image of the half-diagram `y`.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

/-- The Temperley–Lieb diagram `d` is the **gluing** of two half-diagrams: when `d` is cut between
its two edges, the half-diagram `x` is left at the top edge and the mirror image of the half-diagram
`y` at the bottom edge. Then `x` and `y` have equally many defects, and `d` joins them in their
order without crossings; two half-diagrams with equally many defects have exactly one gluing.

See more: ridout-saint-aubin-temperley-lieb p.13
Convention: the strip is horizontal, so that its top edge is the left border of the source; the two edges may carry different numbers of points, and the source also extends the gluing bilinearly. -/
def IsGluing {m n : ℕ} (x : _root_.TemperleyLieb.HalfDiagram n)
    (y : _root_.TemperleyLieb.HalfDiagram m) (d : Diagram m n) : Prop :=
  d.top = x.pair ∧ d.flip.top = y.pair

end Published2.TemperleyLieb
