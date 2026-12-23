/-
The elementary tangle diagrams of Le, Murakami and Ohtsuki, On a universal perturbative invariant
of 3-manifolds, §1.2: a crossing, a cup or a cap in a horizontal strip, with straight vertical
strands on both sides.
-/
import Canon.Tangle.Elementary
import Canon.Tangle.Product
import Canon.Tangle.Isotopy
import Canon.Tangle.DiagramEquivalence

/-!
# Elementary tangle diagrams

The elementary tangle diagrams are the strips from which the diagram of a link is put together:
a horizontal strip with one crossing, one local minimum or one local maximum of the height, in
which all other strands are straight and vertical. They are the diagrams `X⁺_{k,n}`, `X⁻_{k,n}`,
`U_{k,n}` and `V_{k,n}`; the indices record the number of places in the strip and the place of
the piece that is not a straight strand.

Each family has standard models, in a strip of height `1` in which neighbouring places are at
distance `1`. They fix the combinatorics only: a diagram of the list may fill a strip of any
height, its strands may stand at any distances, and the piece that is not straight may have any
shape with one crossing, one local minimum or one local maximum.

## Main definition

* `TangleB.IsElementaryDiagram T`: the tangle `T` is an elementary tangle diagram, that is, one of
  the diagrams `X⁺_{k,n}`, `X⁻_{k,n}`, `U_{k,n}`, `V_{k,n}` with its components directed in some
  way. The standard models of the four families are `TangleB.IsXDiagram true k n`,
  `TangleB.IsXDiagram false k n`, `TangleB.IsUDiagram k n` and `TangleB.IsVDiagram k n`.
-/

namespace TangleB

/-- The tangle `T` consists of the vertical strands of the word `l`, of the tangle `P` on their
right and of the vertical strands of the word `r` on the right of `P`, in the box of height `1`:
its box is as wide as the three pieces together, and its oriented image is made of the oriented
images of the strands of `l`, of `P` moved to the right by the number of letters of `l`, and of
the strands of `r` moved to the right by that number and the width of `P`. A word without
letters contributes no strand and no width. -/
def IsBetweenStrands {a₀ c₀ a c : ℕ} (l : List Bool) (P : TangleB a₀ c₀) (r : List Bool)
    (T : TangleB a c) : Prop :=
  T.width = l.length + P.width + r.length ∧ T.height = 1 ∧
    T.orientedCarrier = (strands l).orientedCarrier ∪
      (fun q => (q.1 + ((l.length : ℝ), 0, 0), q.2)) '' P.orientedCarrier ∪
      (fun q => (q.1 + ((l.length : ℝ) + P.width, 0, 0), q.2)) '' (strands r).orientedCarrier

/-- The tangle `T` is a standard model of the diagram `X⁺_{k,n}`, for `pos = true`, or
`X⁻_{k,n}`, for `pos = false`, with some directions of its components, in the strip of height
`1` and width `n`: it has `n` components, the `k`-th and the
`(k+1)`-st of which, counted from the left, cross once, while the others are straight vertical
strands. The crossing is the tangle `TangleB.crossing pos` with any directions of its two
strands, so when both are directed downwards it is a positive crossing in `X⁺_{k,n}` and a
negative one in `X⁻_{k,n}`; `k - 1` straight strands stand on its left and `n - k - 1` on its
right. No tangle is such a model unless `1 ≤ k < n`. -/
def IsXDiagram (pos : Bool) (k n : ℕ) {a c : ℕ} (T : TangleB a c) : Prop :=
  ∃ (l r : List Bool) (up₀ up₁ : Bool), l.length + 1 = k ∧ l.length + 2 + r.length = n ∧
    IsBetweenStrands l (crossing pos up₀ up₁) r T

/-- The tangle `T` is a standard model of the diagram `U_{k,n}` with some directions of its
components, in the strip of height `1` and width `n`: it has
`n - 1` components, with `n` end points on the upper line of the strip and `n - 2` on the lower
line; the `k`-th component, counted from the left, joins two neighbouring end points of the
upper line and has one local minimum, and the others are straight vertical strands. The `k`-th
component is the tangle `TangleB.cup` with either direction; `k - 1` straight strands stand on
its left and `n - k - 1` on its right. No tangle is such a model unless `1 ≤ k < n`. -/
def IsUDiagram (k n : ℕ) {a c : ℕ} (T : TangleB a c) : Prop :=
  ∃ (l r : List Bool) (rightward : Bool), l.length + 1 = k ∧ l.length + 2 + r.length = n ∧
    IsBetweenStrands l (cup rightward) r T

/-- The tangle `T` is a standard model of the diagram `V_{k,n}` with some directions of its
components, in the strip of height `1` and width `n`: it has
`n - 1` components, with `n - 2` end points on the upper line of the strip and `n` on the lower
line; the `k`-th component, counted from the left, joins two neighbouring end points of the
lower line and has one local maximum, and the others are straight vertical strands. The `k`-th
component is the tangle `TangleB.cap` with either direction; `k - 1` straight strands stand on
its left and `n - k - 1` on its right. No tangle is such a model unless `1 ≤ k < n`. -/
def IsVDiagram (k n : ℕ) {a c : ℕ} (T : TangleB a c) : Prop :=
  ∃ (l r : List Bool) (rightward : Bool), l.length + 1 = k ∧ l.length + 2 + r.length = n ∧
    IsBetweenStrands l (cap rightward) r T

/-- The tangle `T` is an **elementary tangle diagram**: it is a tangle over one of the diagrams
`X⁺_{k,n}`, `X⁻_{k,n}`, `U_{k,n}` and `V_{k,n}`, for some indices `k` and `n`, with its components
directed in any way, in a horizontal strip of any height.

A tangle over a diagram may have any depths that put the right branch in front, and the diagram
itself may be drawn with any shapes and distances, so two conditions are asked of `T`.

* The diagram of `T` is of the combinatorial type of a standard model `M`
  (`TangleB.IsXDiagram`, `TangleB.IsUDiagram` or `TangleB.IsVDiagram`): it is equivalent, by
  moves of the plane that carry horizontal lines to horizontal lines
  (`TangleB.DiagramEquivalent`), to the image `M'` of `M` under a rescaling of strips, which puts
  the crossing or the local extremum at any height. Thus `T` has exactly one crossing, one local
  minimum or one local maximum, at the places `k` and `k + 1`, and for a crossing the branch in
  front is that of `M`.
* A component of `T` that contains no crossing and no critical point of the height is a straight
  vertical segment.

In `X⁺_{k,n}` and `X⁻_{k,n}` there are `n` components, the `k`-th and the `(k+1)`-st of which,
counted from the left, cross once; when both are directed downwards the crossing is positive in
`X⁺_{k,n}` and negative in `X⁻_{k,n}`. In `U_{k,n}` there are `n - 1` components, with `n` end
points on the upper line and `n - 2` on the lower one, and the `k`-th component joins two
neighbouring upper end points with one local minimum; `V_{k,n}` has the two lines exchanged and a
local maximum. The other components are straight, `k - 1` of them on the left.

See more: le-murakami-ohtsuki p.7
See more: le-murakami-ohtsuki p.7
Convention: a diagram is recorded by any tangle in generic position over it, in a strip with lower left corner at the origin; its type `(k, n)` is read from a model up to a rescaling of strips and moves of the plane keeping horizontal lines horizontal. -/
def IsElementaryDiagram {a c : ℕ} (T : TangleB a c) : Prop :=
  (∃ (k n : ℕ) (M M' : TangleB a c),
    ((∃ pos : Bool, IsXDiagram pos k n M) ∨ IsUDiagram k n M ∨ IsVDiagram k n M) ∧
      M.IsRescaling M' ∧ M'.DiagramEquivalent T) ∧
  ∀ i : Fin a,
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      proj (T.arc i t) ∉ T.crossings ∧ deriv (fun s => (T.arc i s).2.2) t ≠ 0) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (T.arc i t).1 = (T.arc i 0).1

end TangleB
