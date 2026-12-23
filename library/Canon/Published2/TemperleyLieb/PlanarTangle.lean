import Canon.TemperleyLieb.Diagram
import Canon.TemperleyLieb.SmoothDiagram

/-!
# Planar tangles of a Temperley–Lieb diagram

A compact 1-manifold in the square, with `m` boundary points on the bottom edge and `n` on the top
edge, consists of arcs, which pair the boundary points, and of circles.

## Main definitions

* `Published2.TemperleyLieb.IsPlanarTangle D c C`: the arcs of the 1-manifold `C` pair the boundary
  points as the diagram `D` does, and `C` has `c` circles.
-/

noncomputable section

namespace Published2.TemperleyLieb

open TemperleyLiebB _root_.TemperleyLieb

variable {m n : ℕ}

/-- The point of the unit square which stands for a boundary point of a diagram: a point of the
bottom edge for `Sum.inl` and of the top edge for `Sum.inr`, numbered from the left. -/
def endPoint : Fin m ⊕ Fin n → ℝ × ℝ
  | Sum.inl i => ((i + 1) / (m + 1), 0)
  | Sum.inr j => ((j + 1) / (n + 1), 1)

/-- The subset `C` of the unit square is a **planar tangle of the diagram `D` with `c` circles**: it
is a compact 1-manifold, smoothly embedded in the square, whose boundary points are the `m` chosen
points of the bottom edge and the `n` chosen points of the top edge; it has `c` closed components,
and every other component joins two boundary points that `D` pairs.

See more: gjs-finiteness-skein-modules p.16
Convention: the chosen points are `(j + 1) / (m + 1)` for `j < m`; the diagram `D` is given by its pairing of the boundary points, and the source's diagram is the isotopy class of `C`. -/
def IsPlanarTangle (D : Diagram m n) (c : ℕ) (C : Set (ℝ × ℝ)) : Prop :=
  IsEmbeddedDiagram m n C ∧ (circleComponents m n C).ncard = c ∧
    ∀ x, endPoint (D.1 x) ∈ connectedComponentIn C (endPoint x)

end Published2.TemperleyLieb
