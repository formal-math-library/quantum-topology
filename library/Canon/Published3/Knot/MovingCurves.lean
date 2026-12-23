/-
Moving curves on a surface, and the singular moments of a generic motion.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Moving curves on a surface

When a link or a tangle moves in space, its projection to a surface is a system of curves which
moves with it.  At most times the projection is generic: the curves are immersed and meet only in
transversal double points.  Three other things happen, each at single moments, in a generic motion
of closed curves and of arcs with fixed ends: a cusp, through which a kink appears or disappears; a
tangency, in which two branches touch as they pass through each other; and a triple point, as a
branch passes over the crossing of two others.  These are the moments of the three Reidemeister
moves.

## Main definitions

* `Published3.MovingCurves J F ι`: smooth moving curves on the surface `F`, numbered by `ι`.
* `Published3.MovingCurves.HasNoTriplePoint`, `Published3.MovingCurves.IsGenericAt`: at a given time
  the curves have no triple point, or are generic.
* `Published3.MovingCurves.IsCuspAt`, `Published3.MovingCurves.IsTangencyAt`,
  `Published3.MovingCurves.IsTripleAt`: the three singular moments.
* `Published3.MovingCurves.IsInGeneralPosition`: motions in general position.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- Curves that move on the surface `F` during the time interval `[0, 1]`, one for each element of
`ι`.  The position `toFun t i s` at the time `t` of the point with parameter `s` of the `i`-th curve
is a smooth function of the pair `(t, s)`.  The parameter runs through the interval `domain i`, in
which every point of the curve has one parameter: `[0, 1]` for an arc, or `[0, 2π)` for a closed
curve given by a function of period `2π`.  This interval is neither empty nor a single point.  The
curves stay in the interior of the surface.

The surface is part of the notion: `F` is a Hausdorff smooth manifold whose model vector space has
dimension two.  It may have a boundary.

See more: standard textbooks
Convention: arcs and closed curves alike are given by functions on the whole real line, of which only the part over the parameter interval counts; these functions are smooth at all real times, but only the times from `0` to `1` count. -/
structure MovingCurves (J : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] (ι : Type*) where
  /-- The surface is a smooth manifold: its charts are smoothly compatible. -/
  [isManifold : IsManifold J ∞ F]
  /-- The surface is a Hausdorff space. -/
  [t2Space : T2Space F]
  /-- The model vector space of `F` has dimension two: `F` is a surface. -/
  finrank_eq_two' : Module.finrank ℝ E = 2
  /-- The position at the time `t` of the point with parameter `s` of the `i`-th curve. -/
  toFun : ℝ → ι → ℝ → F
  /-- The parameters of the points of the `i`-th curve. -/
  domain : ι → Set ℝ
  /-- The parameters of a curve form an interval. -/
  ordConnected' : ∀ i, (domain i).OrdConnected
  /-- The interval has more than one point. -/
  nontrivial' : ∀ i, (domain i).Nontrivial
  /-- The motion is smooth in the time and the parameter together. -/
  contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ∞ fun p : ℝ × ℝ => toFun p.1 i p.2
  /-- The curves avoid the boundary of the surface. -/
  interior' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ domain i, J.IsInteriorPoint (toFun t i s)

namespace MovingCurves

variable {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {ι : Type*} (c : MovingCurves J F ι)

/-- The points of the moving curves: a curve and one of its parameters. -/
abbrev Point : Type _ := Σ i, c.domain i

/-- The position of the point `x` of the curves at the time `t`. -/
def pos (t : ℝ) (x : c.Point) : F := c.toFun t x.1 x.2

/-- A partial derivative of the motion at the time `t` and the point `x`, taken `k` times in the
time and `l` times along the curve, in the preferred chart of the surface at the position of `x`.
For `k = 0` and `l = 1` this is the tangent vector of the curve at `x`, for `k = 1` and `l = 0` the
velocity with which `x` moves. -/
noncomputable def partialDeriv (k l : ℕ) (t : ℝ) (x : c.Point) : E :=
  iteratedDeriv k (fun t' => iteratedDeriv l
    (fun s => extChartAt J (c.pos t x) (c.toFun t' x.1 s)) x.2) t

/-- At the time `t` the curves have **no triple point**: of three points of the curves with the same
position, two are equal.

See more: khovanov-functor-valued-tangles p.27 -/
def HasNoTriplePoint (t : ℝ) : Prop :=
  ∀ x y z : c.Point, c.pos t x = c.pos t y → c.pos t y = c.pos t z → x = y ∨ y = z ∨ x = z

/-- At the time `t` the curves are **generic**.  They have no cusps: their tangent vectors do not
vanish.  They have no tangencies: two different points with the same position have linearly
independent tangent vectors.  And they have no triple points.

See more: khovanov-functor-valued-tangles p.27 -/
structure IsGenericAt (t : ℝ) : Prop where
  /-- The tangent vectors do not vanish. -/
  tangent_ne_zero : ∀ x, c.partialDeriv 0 1 t x ≠ 0
  /-- Double points are transversal. -/
  transversal : ∀ x y, x ≠ y → c.pos t x = c.pos t y →
    LinearIndependent ℝ ![c.partialDeriv 0 1 t x, c.partialDeriv 0 1 t y]
  /-- There are no triple points. -/
  hasNoTriplePoint : c.HasNoTriplePoint t

/-- At the time `t` the curves pass through a **cusp** at the point `x` and are otherwise generic.
The tangent vector vanishes at `x` and at no other point.  The cusp is semicubical: the second and
third derivatives of the curve at `x` are linearly independent.  The motion unfolds it: the rate at
which the tangent vector at `x` changes in time is not a multiple of the second derivative.  Double
points are transversal, and there are no triple points.  A kink appears or disappears at this
moment, as in the first Reidemeister move.

See more: ekholm-shende-skeins-branes p.21 -/
structure IsCuspAt (t : ℝ) (x : c.Point) : Prop where
  /-- The tangent vector vanishes at `x` and at no other point. -/
  tangent_eq_zero_iff : ∀ y, c.partialDeriv 0 1 t y = 0 ↔ y = x
  /-- The cusp is semicubical. -/
  semicubical : LinearIndependent ℝ ![c.partialDeriv 0 2 t x, c.partialDeriv 0 3 t x]
  /-- The motion unfolds the cusp. -/
  unfolds : LinearIndependent ℝ ![c.partialDeriv 0 2 t x, c.partialDeriv 1 1 t x]
  /-- Double points are transversal. -/
  transversal : ∀ y z, y ≠ z → c.pos t y = c.pos t z →
    LinearIndependent ℝ ![c.partialDeriv 0 1 t y, c.partialDeriv 0 1 t z]
  /-- There are no triple points. -/
  hasNoTriplePoint : c.HasNoTriplePoint t

/-- At the time `t` the curves pass through a **tangency** of the branches at the points `x` and `y`
and are otherwise generic.  The two points are different, have the same position, and their tangent
vectors are parallel.  The tangency is simple: if one of the branches is run through at such a speed
that the two tangent vectors agree, then the second derivatives differ by a vector that is not
tangent to the branches.  The branches pass through each other: the velocities with which the two
points move differ by a vector that is not tangent to the branches.  No tangent vector vanishes, the
other double points are transversal, and there are no triple points.  Two crossings appear or
disappear at this moment, as in the second Reidemeister move.

See more: orevkov-shevchishin-markov-theorem-transversal p.5
Convention: an ordinary tangency is one of the lowest order of contact; that the branches pass through each other with nonzero speed is the part of the genericity of the motion that concerns this moment. -/
structure IsTangencyAt (t : ℝ) (x y : c.Point) : Prop where
  /-- The two points are different. -/
  ne : x ≠ y
  /-- The two points have the same position. -/
  pos_eq : c.pos t x = c.pos t y
  /-- The two branches have a simple tangency. -/
  simple : ∃ r : ℝ, c.partialDeriv 0 1 t y = r • c.partialDeriv 0 1 t x ∧
    LinearIndependent ℝ
      ![c.partialDeriv 0 1 t x, r ^ 2 • c.partialDeriv 0 2 t x - c.partialDeriv 0 2 t y]
  /-- The two branches pass through each other. -/
  passes : LinearIndependent ℝ
    ![c.partialDeriv 0 1 t x, c.partialDeriv 1 0 t x - c.partialDeriv 1 0 t y]
  /-- The tangent vectors do not vanish. -/
  tangent_ne_zero : ∀ z, c.partialDeriv 0 1 t z ≠ 0
  /-- The other double points are transversal. -/
  transversal : ∀ z w, z ≠ w → c.pos t z = c.pos t w → s(z, w) ≠ s(x, y) →
    LinearIndependent ℝ ![c.partialDeriv 0 1 t z, c.partialDeriv 0 1 t w]
  /-- There are no triple points. -/
  hasNoTriplePoint : c.HasNoTriplePoint t

/-- At the time `t` the curves pass through a **triple point** of the branches at the points `x`,
`y` and `z` and are otherwise generic.  The three points are different and have the same position,
and no other three different points have a common position.  No tangent vector vanishes, and two
different points with the same position, be it two of these three, have linearly independent tangent
vectors.  The branches do not go on to meet in one point: for no vector `u` is the velocity of each
of the three points the sum of `u` and a vector tangent to its branch.  One branch is moved across
the crossing of the other two at this moment, as in the third Reidemeister move.

See more: orevkov-shevchishin-markov-theorem-transversal p.5
Convention: an ordinary triple point is one whose branches are pairwise transversal; that the three branches do not go on to meet in one point, to first order in the time, is the part of the genericity of the motion that concerns this moment. -/
structure IsTripleAt (t : ℝ) (x y z : c.Point) : Prop where
  /-- The three points are different. -/
  ne : x ≠ y ∧ y ≠ z ∧ x ≠ z
  /-- The three points have the same position. -/
  pos_eq : c.pos t x = c.pos t y ∧ c.pos t y = c.pos t z
  /-- No point of the surface can follow all three branches. -/
  passes : ∀ u : E, ∃ w ∈ ({x, y, z} : Set c.Point),
    LinearIndependent ℝ ![c.partialDeriv 0 1 t w, c.partialDeriv 1 0 t w - u]
  /-- The tangent vectors do not vanish. -/
  tangent_ne_zero : ∀ w, c.partialDeriv 0 1 t w ≠ 0
  /-- Double points are transversal. -/
  transversal : ∀ v w, v ≠ w → c.pos t v = c.pos t w →
    LinearIndependent ℝ ![c.partialDeriv 0 1 t v, c.partialDeriv 0 1 t w]
  /-- There is no other triple point. -/
  unique : ∀ x' y' z', x' ≠ y' → y' ≠ z' → x' ≠ z' → c.pos t x' = c.pos t y' →
    c.pos t y' = c.pos t z' → ({x', y', z'} : Set c.Point) = {x, y, z}

/-- The motion is **in general position**: at every time from `0` to `1` the curves are generic,
except that at a time strictly between `0` and `1` they may pass through a single cusp, tangency or
triple point.

See more: orevkov-shevchishin-markov-theorem-transversal p.5
See more: mww-invariants-4-manifolds p.19
Convention: nothing is asked of the ends of arcs, so an end may pass through another branch; in the sources the ends are fixed and lie on no other branch. -/
def IsInGeneralPosition : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, c.IsGenericAt t ∨ t ∈ Set.Ioo (0 : ℝ) 1 ∧
    ((∃ x, c.IsCuspAt t x) ∨ (∃ x y, c.IsTangencyAt t x y) ∨ ∃ x y z, c.IsTripleAt t x y z)

end MovingCurves

end Published3
