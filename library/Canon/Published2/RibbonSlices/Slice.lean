import Canon.Lemmas.Links2.RibbonSlices.Part
import Canon.Published2.RibbonSlices.Level
import Canon.RibbonDiagram.Basic

/-!
# Slicing ribbon graphs into elementary pieces

A coloured ribbon graph drawn in general position is cut by horizontal planes into slices.  In each
slice there is one elementary piece, a crossing, a minimum, a maximum or a coupon, with parallel
strands on its left and on its right.  The functor of Reshetikhin and Turaev is computed slice by
slice.

## Main definitions

* `Published2.RibbonSlices.Piece C l m`: the elementary ribbon graphs from the row `l` to `m`.
* `Published2.RibbonSlices.IsPiece T a b p`: between two heights a graph is the elementary one `p`.
* `Published2.RibbonSlices.Slice C`: an elementary ribbon graph between parallel strands.
* `Published2.RibbonSlices.IsSlice T a b s`: between two heights a graph is the slice `s`.
* `Published2.RibbonSlices.IsSliced T a b L`: horizontal planes cut a graph into the slices `L`.
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace Published2.RibbonSlices

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The **elementary ribbon graphs** from a row of signed colours below to a row above.

* `crossing x y front`: the strand `x` runs from the lower left to the upper right and the strand
  `y` from the lower right to the upper left; `x` is in front of `y` when `front` is true.
* `cup X ε`: a minimum, coloured by `X` and directed upwards on its left side when `ε` is true.
* `cap X ε`: a maximum, coloured by `X` and directed upwards on its left side when `ε` is true.
* `coupon f`: a coupon coloured by the morphism `f`, with the strands `l` on its bottom base and
  the strands `m` on its top base.

See more: cdm-vassiliev-book p.31
See more: gpt-modified-6j-symbols p.5
Convention: strands of any colours and directions; a coupon may have any number of strands on each of its two bases; parallel strands are not listed here, but surround the piece in a slice. -/
inductive Piece : List (C × Bool) → List (C × Bool) → Type (max u v)
  | crossing (x y : C × Bool) (front : Bool) : Piece [x, y] [y, x]
  | cup (X : C) (ε : Bool) : Piece [] [(X, ε), (X, !ε)]
  | cap (X : C) (ε : Bool) : Piece [(X, ε), (X, !ε)] []
  | coupon {l m : List (C × Bool)} (f : tensorList (l.map RibbonDiagramB.signedObj) ⟶
      tensorList (m.map RibbonDiagramB.signedObj)) : Piece l m

/-- A **slice** of a ribbon graph: an elementary ribbon graph with parallel strands on its left and
on its right.

See more: garoufalidis-le-nahm-sums p.41 -/
structure Slice where
  /-- The strands on the left. -/
  left : List (C × Bool)
  /-- The row below the elementary piece. -/
  source : List (C × Bool)
  /-- The row above the elementary piece. -/
  target : List (C × Bool)
  /-- The elementary piece. -/
  piece : Piece C source target
  /-- The strands on the right. -/
  right : List (C × Bool)

variable {C}

/-- Between the heights `a` and `b` the ribbon graph with figure `T` **is drawn as the elementary
ribbon graph** `p`, from the row `l` to the row `m`: all ribbons are flat with their front side
towards the viewer, the horizontal planes cut them in the row `l` up to a height `c` and in the row
`m` from a height `d` on, and in between lies the following.

* For a crossing, `c = d`, and in this plane there are just the points of two ribbons, one behind
  the other; the one that moves to the right compared with the other has the colour and direction of
  the first strand.
* For a minimum or a maximum, `c = d`, and this plane contains just one point of a ribbon.
* For a coupon, there is just this coupon, with its bases at the heights `c` and `d`.  The lines
  parallel to the bases are horizontal and run from left to right, and all ribbons end on it.

See more: cdm-vassiliev-book p.31
See more: gpt-modified-6j-symbols p.5
Convention: seen from large first coordinate, with the second from left to right and the third upwards. -/
def IsPiece (T : Figure C) (a b : ℝ) {l m : List (C × Bool)} (p : Piece C l m) : Prop :=
  (∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1) ∧
  ∃ c d, a < c ∧ c ≤ d ∧ d < b ∧ (∀ h ∈ Ico a c, IsRowAt T h l) ∧ (∀ h ∈ Ioc d b, IsRowAt T h m) ∧
    match p with
    | .crossing x y front => c = d ∧ (∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ c) ∧ ∃ z ∈ T.1, ∃ z' ∈ T.1,
        (∀ w ∈ T.1, w.1.2.2 = c ↔ w.1 = z.1 ∨ w.1 = z'.1) ∧ z.1.2.1 = z'.1.2.1 ∧
        (if front then z'.1.1 < z.1.1 else z.1.1 < z'.1.1) ∧
        z'.2.1.2.1 / z'.2.1.2.2 < z.2.1.2.1 / z.2.1.2.2 ∧
        (z.2.2.2 = x.1 ∧ 0 < outward x.2 * z.2.1.2.2) ∧
        (z'.2.2.2 = y.1 ∧ 0 < outward y.2 * z'.2.1.2.2)
    | .cup _ _ | .cap _ _ => c = d ∧ (∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ c) ∧
        ∃ z ∈ T.1, ∀ w ∈ T.1, w.1.2.2 = c ↔ w.1 = z.1
    | .coupon f => c < d ∧ ∃ κ : unitSquare → ℝ × ℝ × ℝ, (κ, Arrow.mk f) ∈ T.2 ∧
        (∀ k ∈ T.2, (∃ q, (k.1 q).2.2 ∈ Icc c d) → k = (κ, Arrow.mk f)) ∧
        (∀ q, (q.1.2 = 0 → (κ q).2.2 = c) ∧ (q.1.2 = 1 → (κ q).2.2 = d)) ∧
        (∀ q q', (κ q).2.2 < (κ q').2.2 ↔ q.1.2 < q'.1.2) ∧
        (∀ q q', q.1.2 = q'.1.2 → q.1.1 < q'.1.1 → (κ q).2.1 < (κ q').2.1) ∧
        ∀ z ∈ T.1, z.1.2.2 ∈ Icc c d → z.1 ∈ range κ

/-- Between the heights `a` and `b` the ribbon graph with figure `T` **is drawn as the slice** `s`:
two walls, the graphs of continuous functions `f < g` of the height, miss the graph and cut it into
three parts; from left to right these are the vertical strands `s.left`, the elementary ribbon graph
`s.piece` and the vertical strands `s.right`.

See more: garoufalidis-le-nahm-sums p.41 -/
def IsSlice (T : Figure C) (a b : ℝ) (s : Slice C) : Prop :=
  ∃ f g : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ ContinuousOn g (Icc a b) ∧ (∀ h ∈ Icc a b, f h < g h) ∧
    (∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc a b → p.2.1 = f p.2.2 ∨ p.2.1 = g p.2.2 →
      (∀ z ∈ T.1, z.1 ≠ p) ∧ ∀ κ ∈ T.2, ∀ q, κ.1 q ≠ p) ∧
    IsVertical (part T {p | p.2.2 ∈ Icc a b ∧ p.2.1 < f p.2.2}) a b s.left ∧
    IsPiece (part T {p | p.2.2 ∈ Icc a b ∧ f p.2.2 < p.2.1 ∧ p.2.1 < g p.2.2}) a b s.piece ∧
    IsVertical (part T {p | p.2.2 ∈ Icc a b ∧ g p.2.2 < p.2.1}) a b s.right

/-- Between the heights `a` and `b` horizontal planes **cut the ribbon graph** with figure `T`
**into the slices** of the list, from below to above.

See more: garoufalidis-le-nahm-sums p.42
See more: cdm-vassiliev-book p.31
Convention: below, between and above the slices there may be layers of parallel strands alone. -/
def IsSliced (T : Figure C) : ℝ → ℝ → List (Slice C) → Prop
  | a, b, [] => ∃ w, IsVertical T a b w
  | a, b, s :: L => ∃ h k, (∃ w, IsVertical T a h w) ∧ IsSlice T h k s ∧ IsSliced T k b L

end Published2.RibbonSlices
