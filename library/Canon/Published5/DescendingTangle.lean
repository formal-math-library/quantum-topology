/-
Descending tangle diagrams over a disc of the plane.
-/
import Canon.Diagram.Projection

/-!
# Descending tangle diagrams

A subset `L` of `ℝ³`, such as a link, is seen from above: the third coordinate is the height, and
the point `(x, y, z)` lies over the point `(x, y)` of the plane.  The part of `L` that lies over a
closed disc is a tangle when it consists of finitely many strands, each of them an arc that runs
from the rim of the disc to the rim or a closed curve.  To traverse the tangle one orders the
strands, gives each of them a direction and chooses a starting point on each closed curve; the
strands are then run through one after the other.  The diagram is descending when each of its
crossings is met first as an overcrossing.

## Main definitions

* `Published5.IsDescendingListing L c r γ`: the curves `γ 0, …, γ (n - 1)` run, in this order,
  through the strands of `L` over the disc with centre `c` and radius `r`, and the diagram is
  descending along this way.
* `Published5.IsDescendingOver L c r b`: the part of `L` over this disc has a descending diagram for
  the sequence `b` of base points, one on each strand.

## See more

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Chapter 15
* F. M. Goodman, H. Hauschild, Fundamenta Mathematicae 190 (2006), 77–137, Section 5.1
-/

open Set Metric

namespace Published5

/-- The curves `γ i`, run through one after the other for `i = 0, …, n - 1`, each from the
parameter `0` to the parameter `1`, traverse the part of `L` over the closed disc with centre `c`
and radius `r`, and the diagram of this part is descending along this way.

See more: goodman-hauschild-affine-bmw p.35
See more: goodman-hauschild-affine-bmw p.34
See more: morton-wassermann-basis-birman-wenzl-algebra p.8
Convention: a round disc takes the place of the rectangle, and the ends lie anywhere on its rim (for `r ≤ 0` there are no strands); the strands are continuous, arcs and closed strands come in any order, and the crossings need not be transverse double points. -/
structure IsDescendingListing (L : Set (EuclideanSpace ℝ (Fin 3))) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Each strand is a continuous curve. -/
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc 0 1)
  /-- The strands run through the part of `L` over the closed disc. -/
  iUnion_image : ⋃ i, γ i '' Icc 0 1 = {p ∈ L | Diagram.vertProj p ∈ closedBall c r}
  /-- No point is passed twice, except that a closed strand ends where it starts. -/
  eq_of_eq : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t →
    i = j ∧ (s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)
  /-- Between its ends a strand lies over the open disc. -/
  mem_ball : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, Diagram.vertProj (γ i s) ∈ ball c r
  /-- A strand is an arc from the rim of the disc to the rim, or a closed curve over the open
  disc. -/
  ends : ∀ i, (γ i 0 ≠ γ i 1 ∧ Diagram.vertProj (γ i 0) ∈ sphere c r ∧
      Diagram.vertProj (γ i 1) ∈ sphere c r) ∨
    (γ i 0 = γ i 1 ∧ Diagram.vertProj (γ i 0) ∈ ball c r)
  /-- Each crossing is first met as an overcrossing: of two different points of `L` over the same
  point of the disc, the one passed first is the higher one. -/
  descending : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, i < j ∨ i = j ∧ s < t →
    Diagram.vertProj (γ i s) = Diagram.vertProj (γ j t) → γ i s ≠ γ j t → γ j t 2 < γ i s 2

/-- The part of `L` over the closed disc with centre `c` and radius `r` has a descending diagram for
the base points `b 0, …, b (n - 1)`: one can run through its strands in this order, each of them
from its base point on, and pass every crossing from above the first time.

See more: morton-wassermann-basis-birman-wenzl-algebra p.8
See more: goodman-hauschild-affine-bmw p.35
Convention: the base points of arcs and of closed strands come in any order, while the source takes the arcs first; a closed strand is run through in one of its two directions. A round disc takes the place of the rectangle; for `r ≤ 0` there are no strands. -/
def IsDescendingOver (L : Set (EuclideanSpace ℝ (Fin 3))) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), IsDescendingListing L c r γ ∧ ∀ i, γ i 0 = b i

end Published5
