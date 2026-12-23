import Canon.Geometry.Orbifold.Topological
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Seifert-fibred three-orbifolds and their invariants

A Seifert fibration of an oriented three-dimensional orbifold `O`, with underlying space `Y`,
over a two-dimensional orbifold `B`, with underlying space `X`, is given by fibred charts.  Over
a linear chart of `B`, whose open set is a copy of the plane `ℂ` acted on by the cyclic group
`Z_n` or the dihedral group `D_n`, the chart of `O` is the quotient of `ℂ × S¹` by the same
group, acting on the circle through a twist `k < n`.  The orbifold structure and the orientation
of `O` are those of these charts: two of them are related near any common point by a lift of the
identity of `Y` that preserves the orientation of `ℂ × S¹`.

* `SeifertFiberedOrbifold.LinearChart`, `SeifertFiberedOrbifold.FibredChart`: the local models.
* `SeifertFiberedOrbifold`: an oriented three-orbifold fibred in circles over a two-orbifold.
* `SeifertFiberedOrbifold.IsRationalSectionOff`: a rational section away from finitely many
  points of the base, and `SeifertFiberedOrbifold.HasIndexAt`: its index at such a point.
* `SeifertFiberedOrbifold.HasEulerNumber`: the rational Euler number.
* `SeifertInvariants`, `SeifertFiberedOrbifold.HasInvariants`: the Seifert invariants.

Conventions: the twist is `0` at the points of the base that are neither cone points nor corner
reflectors; the index of a section is counted in a chart with the product orientation of the
counterclockwise orientations of `ℂ` and of `S¹`, which is the orientation of `O`, so that the
unit tangent bundle of an orbifold has Euler number its Euler characteristic; the Euler number
is defined for a connected base.
-/

open scoped ComplexConjugate
open Set Filter Topology TopologicalSpace

universe u v

namespace SeifertFiberedOrbifold

/-- The rotation of `ℂ` through the fraction `1/n` of a full turn. -/
noncomputable def baseRotation (n : ℕ) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (Circle.exp (2 * Real.pi / n) : ℂ) (Circle.coe_ne_zero _)

/-- The reflection of `ℂ` across the real line. -/
noncomputable def baseReflection : ℂ ≃ₜ ℂ :=
  Complex.conjLIE.toHomeomorph

/-- The generator of `Z_n` on `ℂ × S¹` with twist `k`: the plane turns through `1/n` and the
circle through `k/n` of a full turn. -/
noncomputable def totalRotation (n k : ℕ) : ℂ × Circle ≃ₜ ℂ × Circle :=
  (baseRotation n).prodCongr (Homeomorph.mulLeft (Circle.exp (2 * Real.pi / n) ^ k))

/-- The reflection of `ℂ × S¹` across the real lines of the plane and of the plane of the unit
circle.  Its product with `totalRotation n k` reflects the plane in the line at angle `π/n` and
the circle in the line at angle `kπ/n`. -/
noncomputable def totalReflection : ℂ × Circle ≃ₜ ℂ × Circle :=
  baseReflection.prodCongr (Homeomorph.inv Circle)

/-- The group `Z_n`, or `D_n` if there are mirrors, acting linearly on `ℂ`. -/
noncomputable def baseGroup (n : ℕ) (hasMirror : Bool) : Subgroup (ℂ ≃ₜ ℂ) :=
  Subgroup.closure (if hasMirror then {baseRotation n, baseReflection} else {baseRotation n})

/-- The group `Z_n`, or `D_n` if there are mirrors, acting on `ℂ × S¹` with twist `k`. -/
noncomputable def totalGroup (n k : ℕ) (hasMirror : Bool) :
    Subgroup (ℂ × Circle ≃ₜ ℂ × Circle) :=
  Subgroup.closure
    (if hasMirror then {totalRotation n k, totalReflection} else {totalRotation n k})

/-- A linear chart of a two-orbifold, the local model of an ordinary point, a mirror point, an
elliptic point or a corner reflector: a chart whose open set is identified with `ℂ` so that its
group becomes `Z_n`, or `D_n` if it has mirrors, acting by rotations through multiples of `1/n`
of a turn and by reflections in lines meeting at angles that are multiples of `π/n`.
Convention: `n ≥ 1`; without mirrors and for `n = 1` this is a chart of an ordinary point, with
mirrors and for `n = 1` it is the mirror.
See more: thurston-gt3m-notes p.326 -/
structure LinearChart (X : Type v) [TopologicalSpace X] where
  /-- The underlying chart. -/
  chart : TopologicalOrbifold.Chart 2 X
  /-- The number `n`. -/
  order : ℕ
  order_pos : 0 < order
  /-- Whether the group contains reflections. -/
  hasMirror : Bool
  /-- The linear coordinate. -/
  coord : chart.cover ≃ₜ ℂ
  /-- The identification of the groups. -/
  groupEquiv : chart.Γ ≃* baseGroup order hasMirror
  coord_smul : ∀ (γ : chart.Γ) (y : chart.cover),
    coord (γ • y) = (groupEquiv γ : ℂ ≃ₜ ℂ) (coord y)

namespace LinearChart

variable {X : Type v} [TopologicalSpace X]

/-- The point of the base under a point of the plane. -/
noncomputable def point (c : LinearChart X) (z : ℂ) : X :=
  c.chart.proj (c.coord.symm z)

open scoped Classical in
/-- The order of the cone point or corner reflector `x` in the chart: `n` if `x` is the centre
of the chart, and `1` otherwise. -/
noncomputable def orderAt (c : LinearChart X) (x : X) : ℕ :=
  if c.point 0 = x then c.order else 1

end LinearChart

/-- A fibred chart for a map `p` to the base: over a linear chart of the base, the part of the
total space is the quotient of `ℂ × S¹` by the group of the chart with a twist `k < n`, and `p`
is induced by the projection to `ℂ`.
See more: thurston-gt3m-notes p.341 -/
structure FibredChart {Y : Type u} {X : Type v} [TopologicalSpace Y] [TopologicalSpace X]
    (p : C(Y, X)) extends LinearChart X where
  /-- The twist `k`. -/
  twist : ℕ
  twist_lt : twist < order
  /-- The quotient map onto the part of the total space over the chart. -/
  quotientMap : ℂ × Circle → Y
  continuous_quotientMap : Continuous quotientMap
  isOpenMap_quotientMap : IsOpenMap quotientMap
  range_quotientMap : range quotientMap = p ⁻¹' (chart.domain : Set X)
  quotientMap_eq_iff : ∀ v w, quotientMap v = quotientMap w ↔
    ∃ g ∈ totalGroup order twist hasMirror, g v = w
  map_quotientMap : ∀ v, p (quotientMap v) = chart.proj (coord.symm v.1)

open scoped Classical in
/-- The twist at the point `x` read in the chart: `k` if `x` is the centre, and `0` otherwise. -/
noncomputable def FibredChart.twistAt {Y : Type u} {X : Type v} [TopologicalSpace Y]
    [TopologicalSpace X] {p : C(Y, X)} (c : FibredChart p) (x : X) : ℕ :=
  if c.point 0 = x then c.twist else 0

/-- The path `γ` in `ℂ ∖ {0}` of period `2π` turns `d` times counterclockwise about the origin
in one period: it has a continuous argument that grows by `2π d` over a period. -/
def Turns (γ : ℝ → ℂ) (d : ℤ) : Prop :=
  ∃ θ ρ : ℝ → ℝ, Continuous θ ∧ (∀ t, 0 < ρ t) ∧
    (∀ t, γ t = (ρ t : ℂ) * (Circle.exp (θ t) : ℂ)) ∧
    ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi * d

/-- A local homeomorphism `h` of `ℂ × S¹` that carries circles into circles preserves the
orientation at `v`: for one sign `d`, the map of the planes turns small circles about the point
`d` times and the map of the circles moves in the direction `d`. -/
def PreservesOrientationAt (h : OpenPartialHomeomorph (ℂ × Circle) (ℂ × Circle))
    (v : ℂ × Circle) : Prop :=
  ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∃ r > (0 : ℝ),
    (∀ s ∈ Ioo 0 r, (∀ t : ℝ, (v.1 + (s : ℂ) * (Circle.exp t : ℂ), v.2) ∈ h.source) ∧
      Turns (fun t => (h (v.1 + (s : ℂ) * (Circle.exp t : ℂ), v.2)).1 - (h v).1) d) ∧
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ContinuousOn θ (Ioo (-r) r) ∧
      StrictMonoOn (fun t => (d : ℝ) * θ t) (Ioo (-r) r) ∧
      ∀ t ∈ Ioo (-r) r, (v.1, v.2 * Circle.exp t) ∈ h.source ∧
        (h (v.1, v.2 * Circle.exp t)).2 = (h v).2 * Circle.exp (θ t)

end SeifertFiberedOrbifold

/-- A Seifert-fibred orbifold: an oriented three-dimensional orbifold on the Hausdorff space `Y`
fibred over a two-dimensional orbifold on `X` with generic fibre a circle.  It consists of the
projection, an atlas of the base and fibred charts over charts of that atlas covering the base;
these charts give the orbifold structure and the orientation of the total space, so near any two
points with one image the lift of the identity between two charts exists and preserves the
orientation.
See more: thurston-gt3m-notes p.341; thurston-gt3m-notes p.341 -/
structure SeifertFiberedOrbifold (Y : Type u) (X : Type v) [TopologicalSpace Y]
    [TopologicalSpace X] [T2Space X] where
  t2Space : T2Space Y
  /-- The projection onto the base. -/
  proj : C(Y, X)
  /-- An atlas of the base orbifold. -/
  baseAtlas : TopologicalOrbifold.Atlas 2 X
  /-- The fibred charts. -/
  charts : Set (SeifertFiberedOrbifold.FibredChart proj)
  chart_mem_baseAtlas : ∀ c ∈ charts, c.chart ∈ baseAtlas.charts
  exists_mem_domain : ∀ x : X, ∃ c ∈ charts, x ∈ c.chart.domain
  oriented : ∀ c ∈ charts, ∀ c' ∈ charts, ∀ v w : ℂ × Circle,
    c.quotientMap v = c'.quotientMap w →
      ∃ h : OpenPartialHomeomorph (ℂ × Circle) (ℂ × Circle), v ∈ h.source ∧ h v = w ∧
        (∀ u ∈ h.source, c'.quotientMap (h u) = c.quotientMap u) ∧
        SeifertFiberedOrbifold.PreservesOrientationAt h v

/-- The Seifert invariants on the space `X`: a base orbifold, for every point the twist `k`,
which is below the order `n` of the point as a cone point or corner reflector (so `0` at every
other point), and a rational number, the Euler number.
The base orbifold is given by one of its atlases.
Convention: the twist is recorded at every point, with value `0` where the order is one.
See more: thurston-gt3m-notes p.341; thurston-gt3m-notes p.341 -/
structure SeifertInvariants (X : Type v) [TopologicalSpace X] [T2Space X] where
  /-- An atlas of the base orbifold. -/
  baseAtlas : TopologicalOrbifold.Atlas 2 X
  /-- The twist at each point. -/
  twist : X → ℕ
  twist_lt : ∀ x, ∃ c : SeifertFiberedOrbifold.LinearChart X,
    c.chart ∈ baseAtlas.charts ∧ x ∈ c.chart.domain ∧ twist x < c.orderAt x
  /-- The Euler number. -/
  eulerNumber : ℚ

/-- The base orbifold of the invariants. -/
def SeifertInvariants.base {X : Type v} [TopologicalSpace X] [T2Space X]
    (I : SeifertInvariants X) : TopologicalOrbifold 2 X :=
  TopologicalOrbifold.mk I.baseAtlas

namespace SeifertFiberedOrbifold

variable {Y : Type u} {X : Type v} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]

/-- The base orbifold. -/
def base (S : SeifertFiberedOrbifold Y X) : TopologicalOrbifold 2 X :=
  TopologicalOrbifold.mk S.baseAtlas

open scoped Classical in
/-- `W` is a rational section away from the finite set `F` of the base: in every chart, near
every point not over `F`, the lift of `W` is given by finitely many continuous sheets carrying
positive rational weights with sum one, the value at a point being the sum of the weights of the
sheets through it. -/
def IsRationalSectionOff (S : SeifertFiberedOrbifold Y X) (W : Y → ℚ) (F : Set X) : Prop :=
  F.Finite ∧ ∀ c ∈ S.charts, ∀ z₀ : ℂ, c.point z₀ ∉ F →
    ∃ (U : Set ℂ) (m : ℕ) (s : Fin m → ℂ → Circle) (a : Fin m → ℚ),
      U ∈ 𝓝 z₀ ∧ (∀ i, ContinuousOn (s i) U ∧ 0 < a i) ∧ ∑ i, a i = 1 ∧
      ∀ z ∈ U, ∀ w : Circle, W (c.quotientMap (z, w)) = ∑ i, if s i z = w then a i else 0

/-- A rational section: a multiple-valued section, each sheet with a rational weight, the
weights adding up to one. -/
def HasRationalSection (S : SeifertFiberedOrbifold Y X) : Prop :=
  ∃ W : Y → ℚ, S.IsRationalSectionOff W ∅

open scoped Classical in
/-- The rational section `W` away from `F` has index `q` at `x`: in a chart, around a circle
about a point `z₀` over `x` with no other point of `F` in its disc, the product of the values,
each counted `L` times its weight, turns `d` times, and `q = d / (L · |stabiliser of z₀|)`. -/
def HasIndexAt (S : SeifertFiberedOrbifold Y X) (W : Y → ℚ) (F : Set X) (x : X) (q : ℚ) :
    Prop :=
  ∃ c ∈ S.charts, ∃ (z₀ : ℂ) (r : ℝ) (L : ℕ) (d : ℤ), c.point z₀ = x ∧ 0 < r ∧ 0 < L ∧
    (∀ z : ℂ, z ≠ z₀ → ‖z - z₀‖ ≤ r → c.point z ∉ F) ∧
    q = d / (L * Nat.card {g : baseGroup c.order c.hasMirror // (g : ℂ ≃ₜ ℂ) z₀ = z₀}) ∧
    ∃ P : ℝ → Circle, Turns (fun t => (P t : ℂ)) d ∧
      ∀ t : ℝ, ∃ (A : Finset Circle) (m : Circle → ℕ), P t = ∏ w ∈ A, w ^ m w ∧
        ∀ w : Circle, (L : ℚ) * W (c.quotientMap (z₀ + (r : ℂ) * (Circle.exp t : ℂ), w)) =
          if w ∈ A then (m w : ℚ) else 0

/-- `e` is the Euler number of the fibration over a connected base: the sum of the indices of a
rational section with finitely many singular points, which is the obstruction to a rational
section, so that it vanishes if one exists. -/
def HasEulerNumber [ConnectedSpace X] (S : SeifertFiberedOrbifold Y X) (e : ℚ) : Prop :=
  (∃ (W : Y → ℚ) (F : Finset X) (i : X → ℚ), S.IsRationalSectionOff W F ∧
    (∀ x ∈ F, S.HasIndexAt W F x (i x)) ∧ e = ∑ x ∈ F, i x) ∧
  (S.HasRationalSection → e = 0)

/-- The data `I` are the Seifert invariants of the fibration: its base, at each point the twist
of the local model there, and the rational Euler number.  The Euler number is the sum of the
indices of a rational section with finitely many singular points, and is `0` whenever a rational
section without singular points exists: it is the obstruction to such a section.  It is not shown
here that every fibration has only one Euler number, nor what it is for unit tangent bundles.
Convention: twists are read in oriented fibred charts, `0` off their centres; an index is the turning number along the fibre, `O` oriented base times fibre; the base is connected, else one number is not determined; with a rational section it is `0`.
See more: thurston-gt3m-notes p.341; thurston-gt3m-notes p.341 -/
def HasInvariants [ConnectedSpace X] (S : SeifertFiberedOrbifold Y X) (I : SeifertInvariants X) :
    Prop :=
  I.base = S.base ∧ (∀ x, ∃ c ∈ S.charts, x ∈ c.chart.domain ∧ I.twist x = c.twistAt x) ∧
    S.HasEulerNumber I.eulerNumber

end SeifertFiberedOrbifold
