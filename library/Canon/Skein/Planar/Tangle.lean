/-
Planar networks and planar tangles in the plane, after V. F. R. Jones, Planar algebras I.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Connected.Basic

/-!
# Planar networks and planar tangles

The pictures of Jones's planar algebras, as subsets of the plane.  The plane `ℝ²` is `ℂ`, the
point `(x, y)` being `x + y i`, with its standard orientation.

Two families of pictures occur in the source.

* In its first section: the standard `k`-box with its `2 k` marked points, the planar networks
  (disjoint boxes, which are images of standard boxes under orientation-preserving
  diffeomorphisms of the plane, and disjoint oriented curves, closed or running between marked
  points, around which the regions of the complement can be oriented coherently), the labelled
  networks and the annuli `A_{j,k}`.
* In its introduction: the tangles of the planar operad.  Such a tangle is drawn in the closed
  unit disc and has internal discs, marked points on all the boundary circles, strings, a
  shading of its regions and starred white regions.  Tangles are compared by
  orientation-preserving diffeomorphisms and composed by inserting one tangle into an internal
  disc of another.

## Main definitions

* `PlanarAlgebra.IsOrientedDiffeo`: the orientation-preserving diffeomorphisms of the plane.
* `PlanarAlgebra.CurveSystem`: a finite system of disjoint smoothly embedded oriented curves.
* `PlanarAlgebra.standardBox`, `PlanarAlgebra.standardBoxMark`: the standard box and its marked
  points.
* `PlanarAlgebra.PlanarNetwork`, `PlanarAlgebra.PlanarNetwork.IsPositive`,
  `PlanarAlgebra.LabelledPlanarNetwork`: planar networks, the networks whose unbounded region is
  positively oriented, and labelled networks.
* `PlanarAlgebra.annulus`, `PlanarAlgebra.annulusOuterMark`: the annulus `A_{j,k}` and the
  marked points of its outer boundary.
* `PlanarAlgebra.PlanarDiagram`, `PlanarAlgebra.PlanarTangle`: the tangles of the planar operad,
  without and with their shading and stars.
* `PlanarAlgebra.PlanarTangle.Equiv`, `PlanarAlgebra.PlanarTangle.IsComposite`,
  `PlanarAlgebra.PlanarOperad`, `PlanarAlgebra.PlanarOperad.IsComp`: diffeomorphic tangles, the
  insertion of a tangle into a disc of another, and the operad of classes with its composition.
* `PlanarAlgebra.LabelSet`, `PlanarAlgebra.LabelledPlanarTangle`, `PlanarAlgebra.TangleClasses`:
  labels, labelled tangles and their classes.

## See more

* V. F. R. Jones, *Planar algebras, I*.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace PlanarAlgebra

/-! ### Diffeomorphisms and curves -/

/-- A homeomorphism `φ` of the plane is an orientation-preserving diffeomorphism when `φ` and
its inverse are smooth and the derivative of `φ` has positive determinant at every point.

See more: jones-planar-algebras-i p.13 -/
def IsOrientedDiffeo (φ : ℂ ≃ₜ ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧ ∀ z, 0 < LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ)

/-- A finite system of pairwise disjoint oriented curves, smoothly embedded in the plane: `m`
arcs and `l` closed curves.  Each curve is the image of `[0, 1]` under a smooth map from the
line with nowhere vanishing derivative, and is oriented by the increasing parameter.  The map
of an arc is injective on `[0, 1]`; the map of a closed curve has period `1` and is injective
on `[0, 1)`.

See more: jones-planar-algebras-i p.13 -/
structure CurveSystem where
  /-- The number of arcs. -/
  m : ℕ
  /-- The number of closed curves. -/
  l : ℕ
  /-- The parametrisations, of the arcs first and of the closed curves after them. -/
  curve : Fin m ⊕ Fin l → ℝ → ℂ
  /-- Every parametrisation is smooth. -/
  smooth : ∀ s, ContDiff ℝ ∞ (curve s)
  /-- The velocity of a parametrisation vanishes nowhere. -/
  regular : ∀ s t, deriv (curve s) t ≠ 0
  /-- An arc does not meet itself. -/
  injOn_arc : ∀ a, InjOn (curve (.inl a)) (Icc 0 1)
  /-- A closed curve closes up after one unit of the parameter. -/
  periodic : ∀ c, Function.Periodic (curve (.inr c)) 1
  /-- A closed curve does not meet itself within one period. -/
  injOn_loop : ∀ c, InjOn (curve (.inr c)) (Ico 0 1)
  /-- Distinct curves do not meet. -/
  disjoint : Pairwise fun s s' => Disjoint (curve s '' Icc 0 1) (curve s' '' Icc 0 1)

/-- The end points of the arcs of a curve system: `(a, false)` is the point where the arc `a`
starts and `(a, true)` the point where it ends.

See more: jones-planar-algebras-i p.13 -/
def CurveSystem.endpoint (C : CurveSystem) (x : Fin C.m × Bool) : ℂ :=
  C.curve (.inl x.1) (bif x.2 then 1 else 0)

/-- The subset of the plane covered by the curves of a curve system, end points included.

See more: jones-planar-algebras-i p.13 -/
def CurveSystem.support (C : CurveSystem) : Set ℂ := ⋃ s, C.curve s '' Icc 0 1

/-! ### Standard boxes and planar networks -/

/-- The standard `k`-box `B_k`: the rectangle of the points `(x, y)` with `0 ≤ x ≤ k + 1` and
`0 ≤ y ≤ 1`.

See more: jones-planar-algebras-i p.13 -/
def standardBox (k : ℕ) : Set ℂ := {z | z.re ∈ Icc 0 ((k : ℝ) + 1) ∧ z.im ∈ Icc 0 1}

/-- The marked points of the standard `k`-box: the point numbered `i + 1` is `(i + 1, 1)` on
the upper edge for `i < k` and `(2 k - i, 0)` on the lower edge for `k ≤ i < 2 k`, so that the
numbers run from left to right along the top and then from right to left along the bottom.

See more: jones-planar-algebras-i p.13 -/
def standardBoxMark (k : ℕ) (i : Fin (2 * k)) : ℂ :=
  if (i : ℕ) < k then ⟨(i : ℝ) + 1, 1⟩ else ⟨((2 * k - i : ℕ) : ℝ), 0⟩

/-- The union of the boxes of sizes `size i` placed by the maps `chart i`: the box `i` is the
image of the standard box of size `size i` under `chart i`. -/
def boxUnion {b : ℕ} (size : Fin b → ℕ) (chart : Fin b → ℂ ≃ₜ ℂ) : Set ℂ :=
  ⋃ i, chart i '' standardBox (size i)

/-- `C.IsCoherent B P` says that `P` is the union of the positively oriented regions for an
orientation of the regions of the complement of the curves of `C` and the set `B` which induces
on every curve its own direction from both sides: `P` is a union of connected components of the
complement, and at every point of a curve other than an end point of an arc the points just to
the left of the curve lie in `P` and the points just to the right lie in regions outside `P`.
A region induces on its boundary the direction that keeps the region on the left when it is
positively oriented, and the reverse direction when it is negatively oriented. -/
def CurveSystem.IsCoherent (C : CurveSystem) (B P : Set ℂ) : Prop :=
  P ⊆ (C.support ∪ B)ᶜ ∧ (∀ x ∈ P, connectedComponentIn (C.support ∪ B)ᶜ x ⊆ P) ∧
    ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, C.curve s t ∉ range C.endpoint →
      ∀ᶠ r : ℝ in 𝓝[>] 0, C.curve s t + r * Complex.I * deriv (C.curve s) t ∈ P ∧
        C.curve s t - r * Complex.I * deriv (C.curve s) t ∈ (C.support ∪ B)ᶜ \ P

/-- A planar network: finitely many pairwise disjoint boxes, the box `i` being the image of the
standard box of size `size i` under an orientation-preserving diffeomorphism `chart i` of the
plane and carrying the images of its marked points, and a finite system of disjoint oriented
curves.  A curve is closed or is an arc between marked points; it meets the boxes only at the
end points of arcs, where it crosses the edge of the box transversally, and every marked point
is the end point of an arc.  An arc leaves the box at every marked point with an odd number,
and the regions of the complement of the network can be oriented so that each curve has, from
both sides, the direction induced on the boundary of the adjacent region.

See more: jones-planar-algebras-i p.13
Convention: a network is given by its boxes (sizes, placing diffeomorphisms) and its parametrised curves, not by their union; the odd marked points are the even indices of `standardBoxMark`; an orientation of the regions is the union `P` of the positively oriented ones (`CurveSystem.IsCoherent`). -/
structure PlanarNetwork where
  /-- The number of boxes. -/
  b : ℕ
  /-- The size `k` of each box, which has `2 k` marked points. -/
  size : Fin b → ℕ
  /-- The diffeomorphism of the plane that carries the standard box onto each box. -/
  chart : Fin b → ℂ ≃ₜ ℂ
  /-- The boxes are placed by orientation-preserving diffeomorphisms. -/
  chart_diffeo : ∀ i, IsOrientedDiffeo (chart i)
  /-- Distinct boxes do not meet. -/
  disjoint : Pairwise fun i j =>
    Disjoint (chart i '' standardBox (size i)) (chart j '' standardBox (size j))
  /-- The oriented curves of the network. -/
  curves : CurveSystem
  /-- Away from the end points of the arcs, the curves do not meet the boxes. -/
  interior : Disjoint (curves.support \ range curves.endpoint) (boxUnion size chart)
  /-- An arc that ends at a marked point crosses the edge of the box there: seen in the
  standard box, its velocity is not horizontal. -/
  transversal : ∀ x i (j : Fin (2 * size i)), curves.endpoint x = chart i (standardBoxMark _ j) →
    (fderiv ℝ (chart i).symm (curves.endpoint x)
      (deriv (curves.curve (.inl x.1)) (bif x.2 then 1 else 0))).im ≠ 0
  /-- The end points of the arcs are the marked points of the boxes, each taken once. -/
  ends : BijOn curves.endpoint univ {p | ∃ i j, chart i (standardBoxMark (size i) j) = p}
  /-- No arc ends at a marked point with an odd number: the arc there starts, leaving the box. -/
  exits : ∀ a i (j : Fin (2 * size i)), Even (j : ℕ) →
    curves.endpoint (a, true) ≠ chart i (standardBoxMark _ j)
  /-- The regions of the complement admit a coherent orientation. -/
  coherent : ∃ P, curves.IsCoherent (boxUnion size chart) P

/-- The planar network `N`, with its regions oriented so that `P` is the union of the positively
oriented ones, is positive: the orientation is coherent with the curves of `N`, and the
unbounded region is positively oriented, that is, `P` contains all points far from the origin.
The network with this orientation is negative when `P` contains no point far from the origin.

See more: jones-planar-algebras-i p.13
Convention: the orientation of the regions is an argument, the union `P` of the positively oriented regions, since it is not determined by the network where no curve passes; the unbounded region is positively oriented when all points of large norm lie in `P`. -/
def PlanarNetwork.IsPositive (N : PlanarNetwork) (P : Set ℂ) : Prop :=
  N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∈ P

/-- A labelled planar network on the sets of labels `L 0`, `L 1`, `L 2`, ...: a planar network
together with a label in `L k` for each of its boxes of size `k`, for every `k` such that `L k`
is not empty.  When `L 0` is empty, the boxes of size `0` carry no label and the sets of labels
are `L 1`, `L 2`, ...

See more: jones-planar-algebras-i p.14
Convention: the family is indexed by all sizes `k : ℕ`; the source's families `L 1`, `L 2`, ... are those with `L 0` empty, for which boxes of size `0` carry no label; the box `i`, of size `k` with `L k` nonempty, has the label `label i _`, and a box whose set of labels is empty carries none. -/
structure LabelledPlanarNetwork (L : ℕ → Type*) extends PlanarNetwork where
  /-- The label of a box of size `k` whose set of labels `L k` is not empty. -/
  label : ∀ i : Fin b, Nonempty (L (size i)) → L (size i)

/-! ### Annuli -/

/-- The annulus `A_{j,k}`: the rectangle `(j + 2) B_k - (1/2, 1/2)`, which is the standard
`k`-box scaled by `j + 2` and then moved by `-(1/2, 1/2)`, with the interior of the standard
`j`-box removed.

See more: jones-planar-algebras-i p.16 -/
def annulus (j k : ℕ) : Set ℂ :=
  {z | ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩) ∈ standardBox k} \
    {z | z.re ∈ Ioo 0 ((j : ℝ) + 1) ∧ z.im ∈ Ioo 0 1}

/-- The marked points on the outer boundary of the annulus `A_{j,k}`: the images of the marked
points of the standard `k`-box under `p ↦ (j + 2) p - (1/2, 1/2)`.  The marked points on the
inner boundary are those of the standard `j`-box, `standardBoxMark j`.

See more: jones-planar-algebras-i p.16 -/
def annulusOuterMark (j k : ℕ) (i : Fin (2 * k)) : ℂ :=
  ((j : ℝ) + 2) • standardBoxMark k i - ⟨1 / 2, 1 / 2⟩

/-! ### Tangles of the planar operad -/

/-- The unshaded part of a tangle of the planar operad, the data on which `PlanarTangle` puts a
shading and stars: the closed unit disc `D_0`, internal discs `D_1, …, D_n`, which are the images
of the closed unit disc under `chart 1, …, chart n`, pairwise disjoint and inside the open unit
disc, `2 (colour i)` marked points on the boundary circle of each `D_i`, and a system of disjoint
curves, the strings.  Away from the end points of the arcs the strings lie in the open unit disc
outside the internal discs; the end points of the arcs are the marked points, each taken once,
and an arc crosses the circle transversally there.  These are the discs, marked points and strings
of a tangle; its two further data, the shading and the stars, are fields of `PlanarTangle`.

See more: jones-planar-algebras-i p.2
Convention: the part defined is the picture alone, discs, marked points and strings in disc form, before regions are oriented; an orientation of the regions is the shading, white being positive, a separate datum of `PlanarTangle` with the star that marks the corner, so the sign near the corner is asked there. -/
structure PlanarDiagram where
  /-- The number of internal discs. -/
  n : ℕ
  /-- The diffeomorphism that carries the closed unit disc onto the disc `D_i`. -/
  chart : Fin (n + 1) → ℂ ≃ₜ ℂ
  /-- The discs are placed by orientation-preserving diffeomorphisms. -/
  chart_diffeo : ∀ i, IsOrientedDiffeo (chart i)
  /-- The outer disc `D_0` is the closed unit disc itself. -/
  chart_zero : chart 0 = Homeomorph.refl ℂ
  /-- The internal discs lie in the interior of the outer disc. -/
  inside : ∀ i : Fin n, chart i.succ '' closedBall 0 1 ⊆ ball 0 1
  /-- Distinct internal discs do not meet. -/
  disjoint : Pairwise fun i j : Fin n =>
    Disjoint (chart i.succ '' closedBall 0 1) (chart j.succ '' closedBall 0 1)
  /-- The colour `k_i` of the disc `D_i`. -/
  colour : Fin (n + 1) → ℕ
  /-- The marked points of the disc `D_i`. -/
  marks : Fin (n + 1) → Finset ℂ
  /-- The disc `D_i` has `2 k_i` marked points. -/
  card_marks : ∀ i, (marks i).card = 2 * colour i
  /-- The marked points of `D_i` lie on its boundary circle. -/
  marks_sub : ∀ i, ↑(marks i) ⊆ chart i '' sphere 0 1
  /-- The strings. -/
  curves : CurveSystem
  /-- Away from the end points of the arcs, the strings lie in the open unit disc and outside
  the internal discs. -/
  interior : curves.support \ range curves.endpoint ⊆
    ball 0 1 \ ⋃ i : Fin n, chart i.succ '' closedBall 0 1
  /-- An arc that ends on the boundary circle of `D_i` crosses it: seen in the unit disc, its
  velocity is not tangent to the unit circle. -/
  transversal : ∀ x i, curves.endpoint x ∈ chart i '' sphere 0 1 →
    (starRingEnd ℂ ((chart i).symm (curves.endpoint x)) * fderiv ℝ (chart i).symm
      (curves.endpoint x) (deriv (curves.curve (.inl x.1)) (bif x.2 then 1 else 0))).re ≠ 0
  /-- The end points of the arcs are the marked points of the discs, each taken once. -/
  ends : BijOn curves.endpoint univ {p | ∃ i, p ∈ marks i}

/-- The disc `D_i` of a diagram: the outer disc for `i = 0`, an internal disc otherwise.

See more: jones-planar-algebras-i p.2 -/
def PlanarDiagram.disc (D : PlanarDiagram) (i : Fin (D.n + 1)) : Set ℂ :=
  D.chart i '' closedBall 0 1

/-- What the strings and the internal discs leave of the open unit disc.  Its connected
components are the regions of the diagram.

See more: jones-planar-algebras-i p.2 -/
def PlanarDiagram.complement (D : PlanarDiagram) : Set ℂ :=
  ball 0 1 \ (D.curves.support ∪ ⋃ i : Fin D.n, D.disc i.succ)

/-- A tangle of the planar operad: a diagram of discs, marked points and strings together with
a shading of its regions, black or white, in which two distinct regions with meeting closures
have different shadings, and with a star at every disc of nonzero colour: an interval of its
boundary circle between two consecutive marked points that lies in the closure of a white
region.  A disc of colour `0` has no star.

See more: jones-planar-algebras-i p.2
Convention: wider than Definition 1.7 at `k = 0` alone, by dropping its restriction to positive orientation: its tangles, in disc form, are the `T` with `k = 0 → ¬T.IsOuterBlack`; the others are the second kind of `0`-tangle of the introduction. A star gives the first point and positive corner. -/
structure PlanarTangle where
  /-- The discs, marked points and strings. -/
  diagram : PlanarDiagram
  /-- The union of the black regions. -/
  black : Set ℂ
  /-- The black set lies in the complement of the strings and the internal discs. -/
  black_sub : black ⊆ diagram.complement
  /-- The black set is a union of regions. -/
  black_union : ∀ x ∈ black, connectedComponentIn diagram.complement x ⊆ black
  /-- Two distinct regions with meeting closures have different shadings. -/
  alternate : ∀ x ∈ diagram.complement, ∀ y ∈ diagram.complement,
    connectedComponentIn diagram.complement x ≠ connectedComponentIn diagram.complement y →
    (closure (connectedComponentIn diagram.complement x) ∩
      closure (connectedComponentIn diagram.complement y)).Nonempty → (x ∈ black ↔ y ∉ black)
  /-- The starred boundary interval of each disc. -/
  star : Fin (diagram.n + 1) → Set ℂ
  /-- A disc of colour `0` has no star. -/
  star_zero : ∀ i, diagram.colour i = 0 → star i = ∅
  /-- At a disc of nonzero colour the star is an interval of the boundary circle between
  consecutive marked points, and it lies in the closure of a white region. -/
  star_spec : ∀ i, diagram.colour i ≠ 0 →
    (∃ z ∈ diagram.chart i '' sphere 0 1 \ ↑(diagram.marks i),
      star i = connectedComponentIn (diagram.chart i '' sphere 0 1 \ ↑(diagram.marks i)) z) ∧
    ∃ x ∈ diagram.complement \ black, star i ⊆ closure (connectedComponentIn diagram.complement x)

namespace PlanarTangle

/-- The strings of a tangle, as subsets of the plane: the arcs and the closed curves of its
curve system.

See more: jones-planar-algebras-i p.15 -/
def strings (T : PlanarTangle) (s : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) : Set ℂ :=
  T.diagram.curves.curve s '' Icc 0 1

/-- Two tangles are equivalent when an orientation-preserving diffeomorphism of the plane that
preserves the closed unit disc carries one onto the other: the discs in their order, with
their colours, marked points and stars, the union of the strings and the black set.

See more: jones-planar-algebras-i p.3 -/
def Equiv (T S : PlanarTangle) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧
    T.diagram.n = S.diagram.n ∧ (∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)),
      (i : ℕ) = (j : ℕ) → φ '' T.diagram.disc i =
      S.diagram.disc j ∧ T.diagram.colour i = S.diagram.colour j ∧
      φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) ∧ φ '' T.star i = S.star j) ∧
    φ '' T.diagram.curves.support = S.diagram.curves.support ∧ φ '' T.black = S.black

/-- `T.IsRenumbering S σ`: the tangle `S` is the tangle `T` up to an orientation-preserving
diffeomorphism preserving the closed unit disc, its internal discs being renumbered by `σ`. -/
def IsRenumbering (T S : PlanarTangle) (σ : Fin T.diagram.n ≃ Fin S.diagram.n) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧
    (∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)),
      (i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ a).succ) → φ '' T.diagram.disc i =
      S.diagram.disc j ∧ T.diagram.colour i = S.diagram.colour j ∧
      φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) ∧ φ '' T.star i = S.star j) ∧
    φ '' T.diagram.curves.support = S.diagram.curves.support ∧ φ '' T.black = S.black

/-- `T.IsComposite i S R`: the tangle `R` is a composite `T ∘_i S`, obtained by inserting `S`
into the internal disc `D_i` of `T`.  After `T` and `S` are replaced by equivalent tangles, an
orientation-preserving diffeomorphism `ψ` carries the unit disc with the marked points and the
star of the outer disc of `S` onto `D_i` with its marked points and its star; then `R` has the
other discs of `T` followed in their place by the images of the internal discs of `S`, its
strings are those of `T` together with the images of those of `S`, and its black set is made
of the black sets of both, up to the circle bounding `D_i`.

See more: jones-planar-algebras-i p.3
Convention: one disc is filled, with an unlabelled tangle, as in the operad composition `∘_i` of the introduction; the representatives `T'` and `S'` are chosen so that the joined strings are already smooth, which stands for the smoothing. -/
def IsComposite (T : PlanarTangle) (i : ℕ) (S R : PlanarTangle) : Prop :=
  ∃ T' S' : PlanarTangle, ∃ ψ : ℂ ≃ₜ ℂ, ∃ t : Fin (T'.diagram.n + 1), T.Equiv T' ∧ S.Equiv S' ∧
    IsOrientedDiffeo ψ ∧ (t : ℕ) = i ∧ t ≠ 0 ∧ ψ '' closedBall 0 1 = T'.diagram.disc t ∧
    ψ '' ↑(S'.diagram.marks 0) = ↑(T'.diagram.marks t) ∧ ψ '' S'.star 0 = T'.star t ∧
    R.diagram.n + 1 = T'.diagram.n + S'.diagram.n ∧
    (∀ (j : Fin (T'.diagram.n + 1)) (r : Fin (R.diagram.n + 1)), j ≠ t →
      (r : ℕ) = (if (j : ℕ) < i then (j : ℕ) else j + S'.diagram.n - 1) →
      R.diagram.disc r = T'.diagram.disc j ∧ R.diagram.colour r = T'.diagram.colour j ∧
      R.diagram.marks r = T'.diagram.marks j ∧ R.star r = T'.star j) ∧
    (∀ (j : Fin (S'.diagram.n + 1)) (r : Fin (R.diagram.n + 1)), j ≠ 0 →
      (r : ℕ) = i + j - 1 → R.diagram.disc r = ψ '' S'.diagram.disc j ∧
      R.diagram.colour r = S'.diagram.colour j ∧
      ↑(R.diagram.marks r) = ψ '' ↑(S'.diagram.marks j) ∧ R.star r = ψ '' S'.star j) ∧
    R.diagram.curves.support = T'.diagram.curves.support ∪ ψ '' S'.diagram.curves.support ∧
    T'.black ∪ ψ '' S'.black ⊆ R.black ∧ R.black ⊆ T'.black ∪ ψ '' (S'.black ∪ sphere 0 1)

/-- The region of the tangle next to the boundary of the outer disc is black, that is,
negatively oriented.  At colour `0` the tangles that satisfy it are one of the two kinds of
`0`-tangle, and those that do not are the positive ones; at other colours no tangle satisfies it.

See more: jones-planar-algebras-i p.2
Convention: white is the positive orientation; at colour `0`, where one region meets the whole boundary, positivity of the tangle near its boundary is the negation of this predicate. -/
def IsOuterBlack (T : PlanarTangle) : Prop :=
  ∃ r < 1, {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ T.black

/-- The tangle has exactly one internal disc: the annular tangles of the introduction.

See more: jones-planar-algebras-i p.6
Convention: an annular tangle is a tangle of the planar operad, in which colour `0` has two kinds, told apart by the shading next to the circle; either kind may occur at each of the two circles. -/
def IsAnnular (T : PlanarTangle) : Prop := T.diagram.n = 1

/-- `IsMultiplication k T`: the tangle `T` is a multiplication tangle of colour `k`.  It has
two internal discs, all three discs have colour `k`, there is no closed string, and no string
has both its end points on one disc.  When `k ≠ 0`, one white region touches the stars of the
three discs, and, counting anticlockwise along the outer circle from a point of its star, the
marked points joined to the second internal disc come before those joined to the first.

See more: jones-planar-algebras-i p.6
Convention: the two kinds of colour `0` of the planar operad each have a multiplication tangle, so for `k = 0` either shading of the region between the discs is admitted. -/
def IsMultiplication (k : ℕ) (T : PlanarTangle) : Prop :=
  T.diagram.n = 2 ∧ (∀ i, T.diagram.colour i = k) ∧ T.diagram.curves.l = 0 ∧
    (∀ a i, ¬(T.diagram.curves.endpoint (a, false) ∈ T.diagram.marks i ∧
      T.diagram.curves.endpoint (a, true) ∈ T.diagram.marks i)) ∧
    (k ≠ 0 → (∃ x ∈ T.diagram.complement \ T.black,
      ∀ i, T.star i ⊆ closure (connectedComponentIn T.diagram.complement x)) ∧
      ∃ w ∈ T.star 0, ∀ x y : Fin T.diagram.curves.m × Bool,
        T.diagram.curves.endpoint x ∈ T.diagram.marks 0 →
        T.diagram.curves.endpoint (x.1, !x.2) ∈ T.diagram.marks 2 →
        T.diagram.curves.endpoint y ∈ T.diagram.marks 0 →
        T.diagram.curves.endpoint (y.1, !y.2) ∈ T.diagram.marks 1 →
        toIcoMod Real.two_pi_pos 0 (Complex.arg (T.diagram.curves.endpoint x / w)) <
          toIcoMod Real.two_pi_pos 0 (Complex.arg (T.diagram.curves.endpoint y / w)))

end PlanarTangle

/-- The underlying set of the planar operad: the tangles up to the relation generated by
orientation-preserving diffeomorphisms that preserve the closed unit disc. -/
def PlanarOperad : Type := Quot PlanarTangle.Equiv

/-! ### Labels -/

/-- The set of labels `L = ∐ L_k` of a family of sets `L k`: their disjoint union.  A label is
a pair of an index `k` and an element of `L k`, and `L k` is the component of index `k`.

See more: jones-planar-algebras-i p.13
Convention: the family may be indexed by any type; the source's families are indexed by the positive integers, and the labelled tangles of this file use families indexed by the colours `k : ℕ` of the discs. -/
def LabelSet {ι : Type*} (L : ι → Type*) : Type _ := Σ k, L k

/-- A labelled tangle: a tangle of the planar operad with, on each internal disc, a label from
the set of labels of the colour of that disc.

See more: jones-planar-algebras-i p.15
Convention: every internal disc is labelled from its colour's `L k`; the variant with bare discs where `L k` is empty is this over `L` with one blank label in those colours. At outer colour `0` both kinds of tangle carry labels; `TangleClasses` keeps the positive one, `¬IsOuterBlack`. -/
structure LabelledPlanarTangle (L : ℕ → Type*) extends PlanarTangle where
  /-- The label of each internal disc. -/
  label : ∀ i : Fin diagram.n, L (diagram.colour i.succ)

/-- The classes of labelled tangles whose outer disc has colour `k`, with a white outer region
when `k = 0`: two labelled tangles are identified when an orientation-preserving diffeomorphism
preserving the unit disc carries one onto the other, the internal discs being matched in any
order with equal labels.

See more: jones-planar-algebras-i p.15 -/
def TangleClasses (L : ℕ → Type*) (k : ℕ) : Type _ :=
  Quot fun T S : {T : LabelledPlanarTangle L //
      T.diagram.colour 0 = k ∧ (k = 0 → ¬T.IsOuterBlack)} =>
    ∃ σ : Fin T.1.diagram.n ≃ Fin S.1.diagram.n,
      T.1.IsRenumbering S.1.toPlanarTangle σ ∧ ∀ i : Fin T.1.diagram.n,
        (Sigma.mk _ (T.1.label i) : LabelSet L) = Sigma.mk _ (S.1.label (σ i))

end PlanarAlgebra
