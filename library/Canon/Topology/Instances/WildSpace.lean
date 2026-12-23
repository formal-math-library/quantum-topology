import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Set

noncomputable section

namespace HouseWithTwoRooms

/-- The open vertical prism over the square `(1,2) × (1,2)`: the holes punched in the roof and in
the middle floor for the tunnel from the roof into the lower room.
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def lowerRoomHole : Set (ℝ × ℝ × ℝ) := Ioo 1 2 ×ˢ Ioo 1 2 ×ˢ univ

/-- The open vertical prism over the square `(4,5) × (1,2)`: the holes punched in the ground floor
and in the middle floor for the tunnel from below into the upper room.
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def upperRoomHole : Set (ℝ × ℝ × ℝ) := Ioo 4 5 ×ˢ Ioo 1 2 ×ˢ univ

/-- The three horizontal pieces of the house: the ground floor `z = 0`, the middle floor `z = 1`
(the dividing rectangle with its interior) and the roof `z = 2` of the box `[0,6] × [0,3]`, with
the tunnel holes removed (one from the ground and the roof, two from the middle floor).
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def floors : Set (ℝ × ℝ × ℝ) :=
  (Icc 0 6 ×ˢ Icc 0 3 ×ˢ {0}) \ upperRoomHole ∪
    (Icc 0 6 ×ˢ Icc 0 3 ×ˢ {1}) \ (lowerRoomHole ∪ upperRoomHole) ∪
    (Icc 0 6 ×ˢ Icc 0 3 ×ˢ {2}) \ lowerRoomHole

/-- The four outer walls of the box `[0,6] × [0,3] × [0,2]`.
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def outerWalls : Set (ℝ × ℝ × ℝ) :=
  ({0, 6} ×ˢ Icc 0 3 ×ˢ Icc 0 2) ∪ (Icc 0 6 ×ˢ {0, 3} ×ˢ Icc 0 2)

/-- The four vertical walls of each tunnel: over the boundary of `[1,2] × [1,2]` between heights
`1` and `2` (the tunnel into the lower room) and over the boundary of `[4,5] × [1,2]` between
heights `0` and `1` (the tunnel into the upper room).
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def tunnelWalls : Set (ℝ × ℝ × ℝ) :=
  ({1, 2} ×ˢ Icc 1 2 ×ˢ Icc 1 2) ∪ (Icc 1 2 ×ˢ {1, 2} ×ˢ Icc 1 2) ∪
    ({4, 5} ×ˢ Icc 1 2 ×ˢ Icc 0 1) ∪ (Icc 4 5 ×ˢ {1, 2} ×ˢ Icc 0 1)

/-- The two support walls: in the upper room, the rectangle `x = 3/2`, `2 ≤ y ≤ 3`, `1 ≤ z ≤ 2`
from the tunnel into the lower room to the outer wall `y = 3`; in the lower room, the rectangle
`x = 9/2`, `0 ≤ y ≤ 1`, `0 ≤ z ≤ 1` from the tunnel into the upper room to the outer wall `y = 0`.
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def supportWalls : Set (ℝ × ℝ × ℝ) :=
  ({3 / 2} ×ˢ Icc 2 3 ×ˢ Icc 1 2) ∪ ({9 / 2} ×ˢ Icc 0 1 ×ˢ Icc 0 1)

end HouseWithTwoRooms

open HouseWithTwoRooms in
/-- *Bing's house with two rooms*: the 2-dimensional subspace of `ℝ³` formed by a box divided into
two rooms by a horizontal rectangle, each room reached from outside through a vertical tunnel
through the other room (from the roof into the lower room, from the ground into the upper room),
with the four walls of each tunnel and one support wall per tunnel.
Original citation: Hatcher, Algebraic Topology, p. 4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467 (the house with two rooms).
Catalogue: ht-con-house-with-two-rooms. -/
def houseWithTwoRooms : Set (ℝ × ℝ × ℝ) :=
  floors ∪ outerWalls ∪ tunnelWalls ∪ supportWalls

namespace AlexanderHornedSphere

/-- The ball `B₀`: a U-shaped solid whose two prongs (the horns of `X₀`) end in the faces
`{-1} × [-1,1] × [-1,1]` and `{1} × [-1,1] × [-1,1]`, facing each other across the handle.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def baseBall : Set (ℝ × ℝ × ℝ) :=
  (Icc (-3) (-1) ∪ Icc 1 3) ×ˢ Icc (-1) 4 ×ˢ Icc (-1) 1 ∪ Icc (-3) 3 ×ˢ Icc 2 4 ×ˢ Icc (-1) 1

/-- The reference handle `[-1,1]³`, joining the horn ends `x = -1` and `x = 1`.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def handle : Set (ℝ × ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

/-- The two horns grown inside the reference handle: a C-shaped tube of half-width `1/8` in the
slab `|z| ≤ 1/8` on the face `x = -1`, open along `|y| < 1/8` at `x = 1/2`, and a C-shaped tube
in the slab `|y| ≤ 1/8` on the face `x = 1`, open along `|z| < 1/8` at `x = -1/2`. Each C closed
across its gap is a loop through the hole of the other: the two new handles are linked.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def horns : Set (ℝ × ℝ × ℝ) :=
  Icc (-1) (-3 / 4) ×ˢ Icc (-5 / 8) (5 / 8) ×ˢ Icc (-1 / 8) (1 / 8) ∪
    Icc (-1) (5 / 8) ×ˢ (Icc (-5 / 8) (-3 / 8) ∪ Icc (3 / 8) (5 / 8)) ×ˢ Icc (-1 / 8) (1 / 8) ∪
    Icc (3 / 8) (5 / 8) ×ˢ (Icc (-5 / 8) (-1 / 8) ∪ Icc (1 / 8) (5 / 8)) ×ˢ Icc (-1 / 8) (1 / 8) ∪
    Icc (3 / 4) 1 ×ˢ Icc (-1 / 8) (1 / 8) ×ˢ Icc (-5 / 8) (5 / 8) ∪
    Icc (-5 / 8) 1 ×ˢ Icc (-1 / 8) (1 / 8) ×ˢ (Icc (-5 / 8) (-3 / 8) ∪ Icc (3 / 8) (5 / 8)) ∪
    Icc (-5 / 8) (-3 / 8) ×ˢ Icc (-1 / 8) (1 / 8) ×ˢ (Icc (-5 / 8) (-1 / 8) ∪ Icc (1 / 8) (5 / 8))

/-- The two orientation-preserving similarities of ratio `1/8` carrying the reference handle onto
the gaps of the two horns: `step false` onto `[3/8,5/8] × [-1/8,1/8]²` (axis along `y`), `step true`
onto `[-5/8,-3/8] × [-1/8,1/8]²` (axis along `z`); the ends `x = ∓1` go to the horn tips.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def step : Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | false, p => (1 / 2 + p.2.1 / 8, p.1 / 8, -p.2.2 / 8)
  | true, p => (-1 / 2 + p.2.1 / 8, p.2.2 / 8, p.1 / 8)

/-- The similarity `φ_w = φ_{w₀} ∘ ⋯ ∘ φ_{wₖ}` attached to a word `w` of horn choices.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def wordMap : List Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | [] => id
  | b :: w => step b ∘ wordMap w

/-- Hatcher's `Xₙ`: the ball `Bₙ = B₀ ∪ ⋃_{|w|<n} φ_w(horns)` with its `2ⁿ` handles `φ_w(H)`,
`|w| = n`. `X₀ = B₀ ∪ H` is a solid torus and `Xₙ₊₁ ⊆ Xₙ`.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def stage (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  baseBall ∪ (⋃ (w : List Bool) (_ : w.length < n), wordMap w '' horns) ∪
    ⋃ (w : List Bool) (_ : w.length = n), wordMap w '' handle

/-- The Alexander horned ball `B = ⋂ₙ Xₙ ⊆ ℝ³`.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def hornedBall : Set (ℝ × ℝ × ℝ) := ⋂ n, stage n

end AlexanderHornedSphere

/-- The *Alexander horned sphere*: the boundary sphere `S ⊆ ℝ³` of the Alexander horned ball
`B = ⋂ₙ Xₙ`, i.e. its frontier in `ℝ³`.
Original citation: Hatcher, Algebraic Topology, Example 2B.2.
See more: Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological
manifolds, Example 5.13.
Catalogue: ht-con-alexander-horned-sphere. -/
def alexanderHornedSphere : Set (ℝ × ℝ × ℝ) := frontier AlexanderHornedSphere.hornedBall

end
