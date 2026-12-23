/-
The points of a grid state, the rectangles between the states of a toroidal grid diagram, and the
pair counts behind the Maslov grading.
-/
import Canon.Topology.Knot.Grid.Diagram
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Grid states, rectangles and the Maslov grading

The torus of a grid diagram of grid number `n` is cut by `n` vertical and `n` horizontal circles,
both numbered by `Fin n` in a fundamental square, from the left and from the bottom. A grid state
is a permutation `x : Equiv.Perm (Fin n)`: its points are the crossings of the vertical circle `i`
with the horizontal circle `x i`.

## Main definitions

* `Grid.statePoints`: the points of a grid state in the fundamental square.
* `Grid.maslov`: the Maslov grading of a grid state, as an integer.
* `Grid.Rectangle`: a rectangle on the torus with its sides on grid circles, with its cells
  `Grid.Rectangle.squares` and the crossings `Grid.Rectangle.IsInterior` in its interior.
* `Grid.Rect`, `Grid.EmptyRect`: the rectangles, and the empty rectangles, connecting two states.
-/

namespace Grid

variable {n : ℕ}

/-- The points of the grid state `x`, drawn in the fundamental square of the torus: one point on
each vertical circle `i`, where it crosses the horizontal circle `x i`. No two of them lie on one
vertical or on one horizontal circle.

See more: most-combinatorial-link-floer p.2
See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: a grid state is the bijection `x` from vertical to horizontal circles, with the point `(i, x i)` on the vertical circle `i`: in the torus cut open along the circles numbered `0`, the vertical circle `i` is the line of first coordinate `i`, the horizontal circle `j` that of second coordinate `j`. -/
def statePoints (x : Equiv.Perm (Fin n)) : Finset (ℚ × ℚ) :=
  Finset.image (fun i : Fin n => (((i : ℕ) : ℚ), ((x i : ℕ) : ℚ))) Finset.univ

/-- `countI A B` is the number `I(A, B)` of pairs of a point `a` of `A` and a point `b` of `B`
such that both coordinates of `a` are smaller than the corresponding coordinates of `b`. -/
def countI {α β : Type*} [LT α] [LT β] [DecidableLT α] [DecidableLT β]
    (A B : Finset (α × β)) : ℕ :=
  Finset.card (Finset.filter (fun p : (α × β) × (α × β) => p.1.1 < p.2.1 ∧ p.1.2 < p.2.2) (A ×ˢ B))

/-- `countJ A B` is the symmetrised count `J(A, B) = (I(A, B) + I(B, A)) / 2`. -/
def countJ {α β : Type*} [LT α] [LT β] [DecidableLT α] [DecidableLT β]
    (A B : Finset (α × β)) : ℚ :=
  ((countI A B : ℚ) + (countI B A : ℚ)) / 2

/-- The markings `O` of a grid diagram as points of the plane: the centres
`(i + 1/2, O i + 1/2)` of the marked cells of the fundamental square. -/
def oPoints (G : GridDiagram n) : Finset (ℚ × ℚ) :=
  Finset.image (fun i : Fin n => (((i : ℕ) : ℚ) + 1 / 2, ((G.O i : ℕ) : ℚ) + 1 / 2)) Finset.univ

/-- The integer `I(x, x) - I(x, O) - I(O, x) + I(O, O) + 1` attached to a grid state `x` of the
grid diagram `G`, where `x` stands for its points in the fundamental square and `O` for the
centres of the cells marked `O`. It is the Maslov grading `J(x, x) - 2 J(x, O) + J(O, O) + 1`,
since `J(A, A) = I(A, A)` and `2 J(A, B) = I(A, B) + I(B, A)`. -/
def maslov (G : GridDiagram n) (x : Equiv.Perm (Fin n)) : ℤ :=
  (countI (statePoints x) (statePoints x) : ℤ) - (countI (statePoints x) (oPoints G) : ℤ) -
    (countI (oPoints G) (statePoints x) : ℤ) + (countI (oPoints G) (oPoints G) : ℤ) + 1

/-- A rectangle on the toroidal grid of grid number `n` with its four sides on grid circles. The
vertical circles `left` and `right` carry its left and right sides, the horizontal circles
`bottom` and `top` its lower and upper sides, and it is the region swept when going to the right
from `left` to `right` and upwards from `bottom` to `top`, cyclically; so it may cross the edges
of the fundamental square. Its two vertical sides lie on different circles, and so do its two
horizontal sides.

See more: most-combinatorial-link-floer p.3
Convention: vertical circles are numbered from the left and horizontal circles from the bottom; a rectangle is recorded by the four circles carrying its sides and is swept rightwards from `left` to `right` and upwards from `bottom` to `top`, cyclically. -/
structure Rectangle (n : ℕ) where
  /-- The vertical circle carrying the left side. -/
  left : Fin n
  /-- The vertical circle carrying the right side. -/
  right : Fin n
  /-- The horizontal circle carrying the lower side. -/
  bottom : Fin n
  /-- The horizontal circle carrying the upper side. -/
  top : Fin n
  left_ne_right : left ≠ right
  bottom_ne_top : bottom ≠ top

namespace Rectangle

/-- The cells of a rectangle. The cell `(i, j)` is the unit square whose lower left vertex is the
crossing of the vertical circle `i` with the horizontal circle `j`. It belongs to the rectangle
when, counting cyclically, `i` is fewer steps to the right of `left` than `right` is and `j` is
fewer steps above `bottom` than `top` is.

See more: most-combinatorial-link-floer p.3
Convention: the pair `(i, j)` names the unit cell of the grid whose lower left corner is the crossing of the vertical circle `i` with the horizontal circle `j`; the region of the torus determined by a rectangle is the union of the closed cells listed here. -/
def squares (r : Rectangle n) : Finset (Fin n × Fin n) :=
  Finset.filter (fun p : Fin n × Fin n => (p.1 - r.left).val < (r.right - r.left).val ∧
    (p.2 - r.bottom).val < (r.top - r.bottom).val) Finset.univ

/-- `r.IsInterior i j`: the crossing of the vertical circle `i` with the horizontal circle `j`
lies in the interior of the rectangle `r`, that is, strictly between its left and its right side
and strictly between its lower and its upper side, cyclically.

See more: most-combinatorial-link-floer p.3
Convention: the interior of a rectangle is recorded by the crossings of grid circles lying in it, the pair `(i, j)` naming the crossing of the vertical circle `i` with the horizontal circle `j`; the points of grid states are such crossings, so these are the only points at which a state can meet the interior. -/
def IsInterior (r : Rectangle n) (i j : Fin n) : Prop :=
  0 < (i - r.left).val ∧ (i - r.left).val < (r.right - r.left).val ∧
    0 < (j - r.bottom).val ∧ (j - r.bottom).val < (r.top - r.bottom).val

/-- `r.Connects x y`: the rectangle `r` connects the grid state `x` to the grid state `y`. Its
lower left and its upper right corner are points of `x`, its upper left and its lower right corner
are points of `y`, and the two states agree on every other vertical circle. So each horizontal
side of `r`, run through in the direction of the boundary of `r`, leads from a point of `x` to a
point of `y`.

See more: most-combinatorial-link-floer p.3
Convention: a grid state is the permutation sending a vertical circle to the horizontal circle that it meets in a point of the state. -/
def Connects (r : Rectangle n) (x y : Equiv.Perm (Fin n)) : Prop :=
  x r.left = r.bottom ∧ x r.right = r.top ∧ y r.left = r.top ∧ y r.right = r.bottom ∧
    ∀ c, c ≠ r.left → c ≠ r.right → x c = y c

/-- `r.IsEmptyFor x`: no point of the grid state `x` lies in the interior of the rectangle `r`.

See more: most-combinatorial-link-floer p.3
Convention: the points of the grid state `x` are the crossings of the vertical circle `c` with the horizontal circle `x c`; emptiness is asked of the one state named: a rectangle connecting `x` to `y` is empty for `x` exactly when it is empty for `y`, the states agreeing away from its corners. -/
def IsEmptyFor (r : Rectangle n) (x : Equiv.Perm (Fin n)) : Prop :=
  ∀ c, ¬ r.IsInterior c (x c)

end Rectangle

/-- `Rect x y` is the set of rectangles connecting the grid state `x` to the grid state `y`.

See more: most-combinatorial-link-floer p.3 -/
abbrev Rect (x y : Equiv.Perm (Fin n)) : Type :=
  {r : Rectangle n // r.Connects x y}

/-- `EmptyRect x y` is the set of empty rectangles connecting the grid state `x` to the grid state
`y`: those rectangles connecting `x` to `y` that have no point of `x` in their interior.

See more: most-combinatorial-link-floer p.3 -/
abbrev EmptyRect (x y : Equiv.Perm (Fin n)) : Type :=
  {r : Rectangle n // r.Connects x y ∧ r.IsEmptyFor x}

end Grid
