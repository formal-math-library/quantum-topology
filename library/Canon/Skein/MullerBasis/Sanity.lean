/-
Tests for positively ordered stated tangles and for Müller's basis of the reduced stated skein
algebra.
-/
import Canon.Skein.MullerBasis
import Canon.Skein.Bigon
import Canon.Surface.Torus
import Canon.Skein.ReducedStated.Sanity
import Canon.Skein.Torus.Sanity
import Canon.Surface.RelMulticurve.Sanity
import Canon.Surface.PuncturedBordered.Sanity
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.CornerPair
import Canon.Lemmas.Skein.CornerProjection
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.TangentArc
import Canon.Lemmas.Skein.StripCorner
import Canon.Lemmas.Skein.AnnulusArc
import Canon.Lemmas.Skein.AnnulusCharts
import Canon.Lemmas.Skein.AnnulusEndWeight
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.ReducedStatedHom
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# Tests for Müller's basis

* The direction of the boundary: in the closed half-plane with its standard orientation a
  boundary point comes before another one exactly when it lies above it on the boundary line.
* Positive order: the empty tangle is positively ordered; the U-turn of the half-plane, between
  the boundary points `(0, 0)` and `(0, 1)`, is positively ordered exactly when its end over
  `(0, 1)` is the lower one, so that exactly one of its two orders of heights is positive.
* The pictures of the boundary relations: in a trivial arc relation of the stated skein module
  the lower end of the arc comes first in the direction of the boundary, on every oriented
  surface, and the standard trivial arc of the half-plane is positively ordered; so the order of
  heights of the boundary relations is the positive order.
* Simple diagrams: their curves form a relative multicurve; the empty set is one; the end
  points of the arcs are the points of the diagram on the boundary of the surface, so they
  need not be given; a simple diagram is compact
  and has an even number of points on the boundary; on a surface without boundary the simple
  diagrams are the multicurves; simple diagrams are kept by the homeomorphisms of the surface
  that keep the boundary.  The arc across the strip, the radial arc of the annulus, the curves
  of coprime slope of the torus, the corner arc of the half-plane without the origin, two
  parallel corner arcs and two corner arcs at two punctures are simple diagrams.  The arc of
  parabola of the half-plane and the arc touching its boundary are not, being trivial arcs; the
  unit circle of the plane is not, because it bounds a disc; the union of the curves of slopes
  `(1, 0)` and `(0, 1)` of the torus is not, because it has a double point.
* Stated simple diagrams: the empty tangle is one; a positively ordered diagram is needed; the
  U-turn is never one, because it cuts off a half-disc; all the ends on one component of a
  diagram have the same state; a stack of two tangles over a common point is never one.
* A trivial arc may touch the boundary: the arc `x₀ = (x₁ (1 - x₁))²` of the half-plane touches
  the boundary line at both ends; it is a trivial arc, though not through a smooth chart with
  injective differential, and the stated tangle over it is never a stated simple diagram.
* A trivial loop: the cylinder over the unit circle of the plane is not a stated simple diagram,
  because the circle bounds a disc.
* The arc across the strip `[0, 1] × ℝ`, the bigon: it is positively ordered; the two ends of
  the strip are boundary punctures, and the arc is a corner arc; with one and the same state at
  both ends, `+` or `-`, it is a stated simple diagram, for every orientation of the strip, and
  with two different states it is not.
* An arc that is not a corner arc: the radial arc of the closed annulus `[0, 1] × Circle`, a
  compact surface, which has no boundary puncture.  With the state `+` at both ends it is a
  stated simple diagram, for every orientation of the annulus, and its class is an element of
  Müller's basis; with the state `-` at an end it is not, so the states `- -` that a corner arc
  may have are excluded here.
* Boundary edges: on a punctured bordered surface, the surfaces with boundary of the source,
  two boundary points never come before each other in both directions, so that, together with
  irreflexivity, the positive order never asks for contradictory heights.
* A closed boundary curve, which the source excludes: on the boundary circle `{0} × Circle` of the closed annulus, with
  its product orientation, every point comes before every other point, and no point comes
  before itself; so no stated tangle with points over two different points of this circle is
  positively ordered, for instance the tangle over an arc from `(0, 1)` to `(0, exp i)`, in
  neither order of the heights of its ends.
* Closed curves: for coprime `p` and `q` a framed link that stands vertically over the curve of
  slope `(p, q)` of the torus is a stated simple diagram, for every orientation of the torus,
  and its class is an element of Müller's basis.  A crossing: the curve of slope `(1, 0)` below
  the curve of slope `(0, 1)` is a framed link that is not a stated simple diagram.
* The arc around the puncture of the half-plane without the origin is a corner arc: with one
  and the same state at both ends, `+` or `-`, it is a stated simple diagram, and with two
  different states, as for the bad arc, it is not.
* The sign at a puncture is part of the element: over a ring with `3 = 0` and `r² = -1`, as
  the field with nine elements for its unit `i`, the classes of that arc with the states `+ +`
  and `- -` are two different elements of Müller's basis, neither is zero, and the first is
  not the unit.
* The sign belongs to the puncture: all the ends on the corner arcs at one boundary puncture
  have the same state.  Two parallel arcs around the puncture of the half-plane without the
  origin, with heights increasing along both boundary edges, form a stated simple diagram when
  all four ends have one and the same state, `+` or `-`; when the inner arc has the states
  `+ +` and the outer arc the states `- -`, or the other way round, they do not.
* Different punctures may have different signs.  The half-plane without the line `x₁ = 0` and
  the boundary points `(0, 2)` and `(0, -2)` has two components, each with a boundary puncture;
  the corner arc at one puncture with the states `μ μ` and the corner arc at the other with the
  states `ν ν` form a stated simple diagram for all `μ` and `ν`, also for `+ +` and `- -`.
* On a surface without boundary punctures, in particular on a compact surface, every end of a
  stated simple diagram has the state `+`.
* A non-member on a surface with boundary: over the field with nine elements, on the closed
  annulus, the class of the radial arc with the states `- +` is not an element of Müller's basis.
* An end with the state `-` lies on a boundary component that is not compact, whatever other
  punctures the surface has: an arc that reaches a closed boundary circle has `+` there.
* On a surface without boundary the stated simple diagrams are the stated tangles that stand
  vertically over a multicurve, and Müller's basis is the set of their classes: the classes of
  the simple closed diagrams without trivial loops.
* Trivial arcs and corner arcs are topological notions: they are kept by the homeomorphisms of
  the surface that keep the boundary, and the arcs given by smooth charts are among them.  They
  depend on the surface: the arc of parabola around the origin is a trivial arc of the
  half-plane, and in the half-plane without the origin it is a corner arc and not a trivial
  arc; the arcs across the strip and the annulus are not trivial; the corner arc at one of two
  punctures is not a corner arc at the other.
* The corner arcs of the reduced stated skein algebra: the projection of a stated corner arc,
  which is given by a smooth orientation-preserving chart at a boundary puncture, is a corner
  arc here; with two different states at its ends, in particular as a bad arc, it is never a
  stated simple diagram, on any oriented surface.
* The end points of a stated simple diagram are its points on the boundary of the surface: the
  set of end points in the first condition is determined by the diagram.
* Müller's basis contains the unit, the class of the empty diagram, the classes of the arc
  across the bigon with the states `+ +` and `- -`, and the classes of the corner arc with the
  states `+ +` and `- -`.
* The empty surface: its only stated tangle is the empty diagram, and its basis is the unit
  alone.
* Elements outside Müller's basis: on a surface without boundary, when `r² + r⁻² = 1`, a
  homomorphism to the ground ring is `1` on every element of the basis, so the basis contains
  neither `0`, nor a multiple `c • x` with `c ≠ 1` of one of its elements, nor the sum of two of
  its elements; for the plane over `ZMod 13` at `r = 2` the unit is in the basis, and `0` and
  `1 + 1` are not.
-/

namespace Skein.MullerBasisSanity

open scoped Manifold ContDiff Topology

open Set Skein.HalfPlaneBoundary Skein.StripBoundary Skein.PuncturedHalfPlane
  Skein.PuncturedBoundary

/-! ### The direction of the boundary of the half-plane -/

/-- In the closed half-plane with its standard orientation, a boundary point comes before
another one exactly when it lies above it: the boundary line runs in the direction of
decreasing `x₁`. -/
theorem boundaryPrecedes_halfPlane_iff (v w : EuclideanHalfSpace 2) :
    BoundaryPrecedes halfPlaneOrientation v w ↔ v.1 0 = 0 ∧ w.1 0 = 0 ∧ w.1 1 < v.1 1 := by
  constructor
  · rintro ⟨ψ, hψ, x, -, y, -, hx, hy, hyx, rfl, rfl⟩
    exact ⟨(Surface.HalfSpace.mem_boundary_iff _).1 ((hψ.2.2.2 x).2 hx),
      (Surface.HalfSpace.mem_boundary_iff _).1 ((hψ.2.2.2 y).2 hy),
      snd_lt_snd_of_isOrientedHalfDisc hψ hx hy hyx⟩
  · rintro ⟨hv, hw, hwv⟩
    refine ⟨stretch ((v.1 1 - w.1 1) / 2) ((v.1 1 + w.1 1) / 2),
      isOrientedHalfDisc_stretch (by linarith) _, bpt 1, ?_, bpt (-1), ?_, bpt_val_zero 1,
      bpt_val_zero (-1), ?_, ?_, ?_⟩
    · exact bpt_mem_standardHalfDisc (by norm_num)
    · exact bpt_mem_standardHalfDisc (by norm_num)
    · rw [bpt_val_one, bpt_val_one]
      norm_num
    · rw [stretch_bpt]
      exact (congrArg bpt (by ring)).trans (eq_bpt hv).symm
    · rw [stretch_bpt]
      exact (congrArg bpt (by ring)).trans (eq_bpt hw).symm

/-- No boundary point of the half-plane comes before itself, and of two different boundary
points exactly one comes before the other. -/
theorem boundaryPrecedes_halfPlane_trichotomy {v w : EuclideanHalfSpace 2} (hv : v.1 0 = 0)
    (hw : w.1 0 = 0) :
    ¬ BoundaryPrecedes halfPlaneOrientation v v ∧
      (v ≠ w → (BoundaryPrecedes halfPlaneOrientation v w ↔
        ¬ BoundaryPrecedes halfPlaneOrientation w v)) := by
  refine ⟨fun h => ?_, fun hne => ?_⟩
  · exact lt_irrefl _ ((boundaryPrecedes_halfPlane_iff v v).1 h).2.2
  · rw [boundaryPrecedes_halfPlane_iff, boundaryPrecedes_halfPlane_iff]
    constructor
    · rintro ⟨-, -, h⟩ ⟨-, -, h'⟩
      exact lt_asymm h h'
    · intro h
      refine ⟨hv, hw, lt_of_le_of_ne (not_lt.1 fun h' => h ⟨hw, hv, h'⟩) fun e => hne ?_⟩
      rw [eq_bpt hv, eq_bpt hw, e]

/-- The boundary point `(0, 1)` of the half-plane comes before the boundary point `(0, 0)`, and
not after it. -/
theorem boundaryPrecedes_one_zero :
    BoundaryPrecedes halfPlaneOrientation (bpt 1) (bpt 0) ∧
      ¬ BoundaryPrecedes halfPlaneOrientation (bpt 0) (bpt 1) := by
  simp only [boundaryPrecedes_halfPlane_iff, bpt_val_zero, bpt_val_one, true_and]
  norm_num

/-! ### Positive order -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The empty tangle is positively ordered. -/
theorem isPositivelyOrdered_empty :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsPositivelyOrdered o :=
  fun _ hp => absurd hp (notMem_empty _)

/-- On every oriented surface no boundary point comes before itself: an orientation-preserving
chart at the boundary is injective on the standard half-disc. -/
theorem not_boundaryPrecedes_self (v : S) : ¬ BoundaryPrecedes o v v := by
  rintro ⟨ψ, hψ, x, hx, y, hy, -, -, hyx, hxv, hyv⟩
  rw [hψ.2.2.1 hx hy (hxv.trans hyv.symm)] at hyx
  exact lt_irrefl _ hyx

end

/-- **The source's surfaces.**  On a punctured bordered surface every boundary component is an
edge, and no two boundary points come before each other in both directions: the degenerate order
of a closed boundary circle does not occur there. -/
theorem not_boundaryPrecedes_symm_of_isPuncturedBordered {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o) {v w : S}
    (hvw : BoundaryPrecedes o v w) : ¬ BoundaryPrecedes o w v := by
  have : T2Space S := Surface.PuncturedBorderedSanity.t2Space_of_isPuncturedBordered hS
  refine BoundaryDirection.not_boundaryPrecedes_symm
    (Surface.PuncturedBorderedSanity.not_isCompact_connectedComponentIn_boundary hS ?_) hvw
  obtain ⟨ψ, hψ, x, -, y, -, hx, -, -, rfl, -⟩ := hvw
  exact (hψ.2.2.2 x).2 hx

/-- The U-turn of the half-plane, which leaves the boundary point `(0, 0)` at the height `h₀`
and returns to the boundary point `(0, 1)` at the height `h₁`, is positively ordered exactly
when `h₁ < h₀`: the point `(0, 1)` comes first on the boundary line, so the end over it has to be
the lower one. -/
theorem isPositivelyOrdered_uTurn_iff (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).IsPositivelyOrdered halfPlaneOrientation ↔ h₁ < h₀ := by
  constructor
  · intro h
    exact h (bpt 1, h₁) (bpt_one_mem_uTurnTangle hh ε₀ ε₁) (bpt 0, h₀)
      (bpt_zero_mem_uTurnTangle hh ε₀ ε₁) boundaryPrecedes_one_zero.1
  · intro hlt p hp q hq hpq
    obtain ⟨hp0, hq0, hqp⟩ := (boundaryPrecedes_halfPlane_iff _ _).1 hpq
    exact snd_lt_snd_of_mem_uTurnTangle hh ε₀ ε₁ hlt hp hq hp0 hq0 hqp

/-- Of the two orders of heights of the U-turn exactly one is positive. -/
theorem isPositivelyOrdered_uTurn_zero_two (ε₀ ε₁ : ℤˣ) :
    (uTurnTangle 2 0 (by norm_num) ε₀ ε₁).IsPositivelyOrdered halfPlaneOrientation ∧
      ¬ (uTurnTangle 0 2 (by norm_num) ε₀ ε₁).IsPositivelyOrdered halfPlaneOrientation := by
  rw [isPositivelyOrdered_uTurn_iff, isPositivelyOrdered_uTurn_iff]
  norm_num

/-! ### The pictures of the boundary relations -/

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **The trivial arc of a boundary relation is positively ordered.**  Let the stated tangle
`T'` be the stated tangle `T` together with a trivial arc at the boundary, as in the boundary
relations of the stated skein module (`Skein.StatedTangle.IsTrivialArcUnion`), with the label
`μ` on the higher end of the arc and the label `ν` on its lower end.  Then the lower end comes
first in the direction of the boundary: `T'` has an end point with the label `ν` and an end
point with the label `μ` such that the boundary point under the first comes before the boundary
point under the second, and the first is lower than the second.  So the order of heights in
the pictures of the boundary relations is the positive order. -/
theorem exists_boundaryPrecedes_of_isTrivialArcUnion {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTrivialArcUnion o μ ν T T') :
    ∃ p ∈ T'.1.2 ν, ∃ q ∈ T'.1.2 μ,
      p ∈ T'.1.1 ∧ q ∈ T'.1.1 ∧ BoundaryPrecedes o p.1 q.1 ∧ p.2 < q.2 := by
  obtain ⟨ψ, f, hψ, hf, -, -, hB, hE⟩ := h
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hlow : ((bpt 1, 0) : EuclideanHalfSpace 2 × ℝ) ∈ lowerEnd :=
    ⟨bpt_val_zero 1, bpt_val_one 1, by norm_num⟩
  have hup : ((bpt (-1), 1) : EuclideanHalfSpace 2 × ℝ) ∈ upperEnd :=
    ⟨bpt_val_zero (-1), bpt_val_one (-1), by norm_num⟩
  have hlow' : ((bpt 1, 0) : EuclideanHalfSpace 2 × ℝ) ∈ returnArc := by
    refine ⟨?_, ?_⟩
    · change 4 * (bpt 1).1 0 = 1 - (bpt 1).1 1 ^ 2
      rw [bpt_val_zero, bpt_val_one]
      norm_num
    · change |(0 : ℝ) - (1 - (bpt 1).1 1) / 2| ≤ 1 / 4
      rw [bpt_val_one]
      norm_num
  have hup' : ((bpt (-1), 1) : EuclideanHalfSpace 2 × ℝ) ∈ returnArc := by
    refine ⟨?_, ?_⟩
    · change 4 * (bpt (-1)).1 0 = 1 - (bpt (-1)).1 1 ^ 2
      rw [bpt_val_zero, bpt_val_one]
      norm_num
    · change |(1 : ℝ) - (1 - (bpt (-1)).1 1) / 2| ≤ 1 / 4
      rw [bpt_val_one]
      norm_num
  refine ⟨(ψ (bpt 1), f 0), ?_, (ψ (bpt (-1)), f 1), ?_, ?_, ?_, ?_, hmono zero_lt_one⟩
  · rw [hE]
    exact Or.inr ⟨⟨_, hlow, rfl⟩, rfl⟩
  · rw [hE]
    exact Or.inl (Or.inr ⟨⟨_, hup, rfl⟩, rfl⟩)
  · rw [hB]
    exact Or.inr ⟨_, hlow', rfl⟩
  · rw [hB]
    exact Or.inr ⟨_, hup', rfl⟩
  · exact ⟨ψ, hψ, bpt 1, bpt_mem_standardHalfDisc (by norm_num), bpt (-1),
      bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 1, bpt_val_zero (-1),
      by rw [bpt_val_one, bpt_val_one]; norm_num, rfl, rfl⟩

end Relations

/-- The standard trivial arc of the thickened half-plane, the arc `Skein.returnArc` on which the
boundary relations of the stated skein module are drawn, leaves the boundary over the point
`(0, -1)` at the height `1` and returns to it over the point `(0, 1)` at the height `0`.  The
stated tangle of this arc is positively ordered, for all states of its two ends: the point
`(0, 1)` comes first on the boundary line, and the end over it is the lower one. -/
theorem isPositivelyOrdered_returnTangle (μ ν : ℤˣ) :
    (returnTangle μ ν).1.1 = returnArc ∧
      (returnTangle μ ν).IsPositivelyOrdered halfPlaneOrientation := by
  refine ⟨returnTangle_bands μ ν, fun p hp q hq hpq => ?_⟩
  obtain ⟨hp0, hq0, hqp⟩ := (boundaryPrecedes_halfPlane_iff _ _).1 hpq
  rw [returnTangle_bands] at hp hq
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [hp0] at hp1
  rw [hq0] at hq1
  rw [abs_le] at hp2 hq2
  have hp' : p.1.1 1 = 1 ∨ p.1.1 1 = -1 := by
    have h : (p.1.1 1 - 1) * (p.1.1 1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hq' : q.1.1 1 = 1 ∨ q.1.1 1 = -1 := by
    have h : (q.1.1 1 - 1) * (q.1.1 1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> rw [hp'] at hp2 hqp <;>
    rw [hq'] at hq2 hqp <;> linarith [hp2.1, hp2.2, hq2.1, hq2.2]

/-! ### Trivial arcs and corner arcs are topological -/

section Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A compact surface has no boundary puncture: no map to it is a chart at a boundary puncture,
because the standard half-disc without the origin is not compact. -/
theorem not_isCornerChart_of_compactSpace [CompactSpace S] (ψ : EuclideanHalfSpace 2 → S) :
    ¬IsCornerChart I ψ := by
  rintro ⟨-, hemb, -⟩
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hcs : CompactSpace ↥(standardHalfDisc \ {0} : Set (EuclideanHalfSpace 2)) :=
    hemb.compactSpace
  have hclosed : IsClosed (standardHalfDisc \ {0} : Set (EuclideanHalfSpace 2)) :=
    (isCompact_iff_compactSpace.2 hcs).isClosed
  have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc \ {0} := by
    have h2 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc :=
      nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hy0
    exact ⟨hy, hy0⟩
  have : (𝓝[≠] (0 : EuclideanHalfSpace 2)).NeBot := TwoPunctures.neBot_nhdsNE_zero
  have h0 : (0 : EuclideanHalfSpace 2) ∈ closure (standardHalfDisc \ {0}) :=
    mem_closure_iff_frequently.2 (h1.frequently.filter_mono nhdsWithin_le_nhds)
  rw [hclosed.closure_eq] at h0
  exact h0.2 rfl

/-- Trivial arcs are kept by the homeomorphisms of the surface that keep the boundary. -/
theorem isTrivialArc_image_homeomorph (e : S ≃ₜ S)
    (he : ∀ x, e x ∈ I.boundary S ↔ x ∈ I.boundary S) {α : Set S} (h : IsTrivialArc I α) :
    IsTrivialArc I (e '' α) := by
  obtain ⟨ψ, hc, hinj, hb, rfl⟩ := h
  exact ⟨e ∘ ψ, e.continuous.comp hc, fun x hx y hy hxy => hinj hx hy (e.injective hxy),
    fun x => (he _).trans (hb x), image_comp e ψ _⟩

/-- Corner arcs at a boundary puncture are kept by the homeomorphisms of the surface that keep
the boundary: the image of a corner arc at the puncture of the chart `ψ` is a corner arc at the
puncture of the chart `e ∘ ψ`. -/
theorem isCornerCurveAt_image_homeomorph (e : S ≃ₜ S)
    (he : ∀ x, e x ∈ I.boundary S ↔ x ∈ I.boundary S) {ψ : EuclideanHalfSpace 2 → S}
    {α : Set S} (h : IsCornerCurveAt I ψ α) : IsCornerCurveAt I (e ∘ ψ) (e '' α) := by
  obtain ⟨ψ', ⟨hc, hemb, hb⟩, hev, rfl⟩ := h
  refine ⟨e ∘ ψ', ⟨e.continuous.comp_continuousOn hc, e.isClosedEmbedding.comp hemb,
    fun x hx => (he _).trans (hb x hx)⟩, ?_, image_comp e ψ' _⟩
  filter_upwards [hev] with x hx
  obtain ⟨y, hy, e1⟩ := hx
  exact ⟨y, hy, congrArg e e1⟩

/-- A trivial arc is not empty: it contains the image of the point `(1/4, 0)` of the standard
curve. -/
theorem not_isTrivialArc_empty : ¬ IsTrivialArc I (∅ : Set S) := by
  rintro ⟨ψ, -, -, -, h⟩
  have h1 : ψ ⟨!₂[(1 / 4 : ℝ), 0], by norm_num⟩ ∈ ψ '' cornerCurve :=
    mem_image_of_mem ψ (by norm_num)
  rw [h] at h1
  exact h1

/-- A trivial arc has a point on the boundary of the surface, the image of the end `(0, 1)` of
the standard curve; so a curve that misses the boundary, as a loop does, is not a trivial
arc. -/
theorem inter_boundary_nonempty_of_isTrivialArc {α : Set S} (h : IsTrivialArc I α) :
    (α ∩ I.boundary S).Nonempty := by
  obtain ⟨ψ, -, -, hb, rfl⟩ := h
  refine ⟨ψ (bpt 1), mem_image_of_mem ψ ?_, (hb _).2 (bpt_val_zero 1)⟩
  change 4 * (bpt 1).1 0 = 1 - (bpt 1).1 1 ^ 2
  rw [bpt_val_zero, bpt_val_one]
  norm_num

end Topological

/-! ### Simple diagrams -/

section Simple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **The end points of the arcs are determined by the diagram.**  A subset of the surface is a
simple diagram exactly when it is a system of disjoint loops, none bounding a disc, and properly
embedded arcs, for some set of end points of the arcs, and none of its components is a trivial
arc.  The end points of the arcs are then the points of the diagram on the boundary, so taking
these in the definition is no restriction. -/
theorem isSimpleDiagram_iff_exists {D : Set S} :
    IsSimpleDiagram I D ↔ (∃ P : Set S, Surface.IsRelMulticurve I P D) ∧
      ∀ x : S, ¬ IsTrivialArc I (connectedComponentIn D x) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, h1⟩, h2⟩
  · rintro ⟨⟨P, hP⟩, h2⟩
    refine ⟨?_, h2⟩
    rw [Surface.RelMulticurveSanity.inter_boundary_eq hP]
    exact hP

/-- **The relative multicurves.**  The curves of a simple diagram form a relative multicurve
whose end points are the points of the diagram on the boundary. -/
theorem isSimpleDiagram_iff_isRelMulticurve {D : Set S} :
    IsSimpleDiagram I D ↔ Surface.IsRelMulticurve I (D ∩ I.boundary S) D ∧
      ∀ x : S, ¬ IsTrivialArc I (connectedComponentIn D x) :=
  Iff.rfl

/-- The empty set is a simple diagram. -/
theorem isSimpleDiagram_empty : IsSimpleDiagram I (∅ : Set S) := by
  refine isSimpleDiagram_iff_exists.2
    ⟨⟨∅, Surface.RelMulticurveSanity.isRelMulticurve_empty⟩, fun x h => ?_⟩
  rw [connectedComponentIn_eq_empty (notMem_empty x)] at h
  exact not_isTrivialArc_empty h

/-- A connected system of loops and arcs, which is a single loop or a single arc, is a simple
diagram as soon as it is not a trivial arc. -/
theorem isSimpleDiagram_of_isPreconnected {D : Set S} (hD : IsPreconnected D)
    (h : ∃ P : Set S, Surface.IsRelMulticurve I P D) (ht : ¬ IsTrivialArc I D) :
    IsSimpleDiagram I D := by
  refine isSimpleDiagram_iff_exists.2 ⟨h, fun x hx => ?_⟩
  by_cases hxD : x ∈ D
  · rw [hD.connectedComponentIn hxD] at hx
    exact ht hx
  · rw [connectedComponentIn_eq_empty hxD] at hx
    exact not_isTrivialArc_empty hx

/-- A connected trivial arc is not a simple diagram. -/
theorem not_isSimpleDiagram_of_isTrivialArc {D : Set S} (hD : IsPreconnected D)
    (ht : IsTrivialArc I D) : ¬ IsSimpleDiagram I D := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx, -⟩ := inter_boundary_nonempty_of_isTrivialArc ht
  refine h x ?_
  rwa [hD.connectedComponentIn hx]

/-- A simple diagram is compact, and it meets the boundary of the surface in finitely many
points, the end points of its arcs, whose number is even. -/
theorem isCompact_and_even_of_isSimpleDiagram {D : Set S} (h : IsSimpleDiagram I D) :
    IsCompact D ∧ (D ∩ I.boundary S).Finite ∧ Even (D ∩ I.boundary S).ncard :=
  ⟨Surface.RelMulticurveSanity.isCompact_of_isRelMulticurve h.1,
    Surface.RelMulticurveSanity.even_ncard_ends h.1⟩

/-- **Surfaces without boundary.**  On a surface without boundary the simple diagrams are the
multicurves: the unions of finitely many pairwise disjoint simple closed curves none of which
bounds a disc.  There are no arcs. -/
theorem isSimpleDiagram_iff_isMulticurve [BoundarylessManifold I S] {D : Set S} :
    IsSimpleDiagram I D ↔ Surface.IsMulticurve D := by
  have hbd : I.boundary S = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · rintro ⟨h1, -⟩
    have h1 : Surface.IsRelMulticurve I (D ∩ I.boundary S) D := h1
    rw [hbd, inter_empty] at h1
    exact (Surface.RelMulticurveSanity.isRelMulticurve_empty_iff.1 h1).1
  · intro hC
    refine ⟨?_, fun x h => ?_⟩
    · change Surface.IsRelMulticurve I (D ∩ I.boundary S) D
      rw [hbd, inter_empty]
      refine Surface.RelMulticurveSanity.isRelMulticurve_empty_iff.2 ⟨hC, ?_⟩
      rw [hbd]
      exact disjoint_empty _
    · obtain ⟨y, -, hy⟩ := inter_boundary_nonempty_of_isTrivialArc h
      rw [hbd] at hy
      exact hy

/-- **Simple diagrams are kept by homeomorphisms.**  A homeomorphism of the surface that keeps
the boundary carries simple diagrams to simple diagrams: being a loop that bounds no disc, a
properly embedded arc or a trivial arc is a topological property of a curve in the surface with
its boundary. -/
theorem isSimpleDiagram_image_homeomorph (e : S ≃ₜ S)
    (he : ∀ x, e x ∈ I.boundary S ↔ x ∈ I.boundary S) {D : Set S} (h : IsSimpleDiagram I D) :
    IsSimpleDiagram I (e '' D) := by
  have he' : ∀ x, e.symm x ∈ I.boundary S ↔ x ∈ I.boundary S := fun x => by
    rw [← he (e.symm x), e.apply_symm_apply]
  obtain ⟨⟨P, n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, hD, -⟩, htriv⟩ := isSimpleDiagram_iff_exists.1 h
  refine isSimpleDiagram_iff_exists.2 ⟨⟨_, n, m, fun i => e '' c i, fun j => e ∘ γ j,
    fun i => ⟨?_, ?_, ?_⟩, fun j => ⟨e.isEmbedding.comp (hγ j).1, fun t => ?_⟩,
    fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_, ?_, rfl⟩, fun x hx => ?_⟩
  · obtain ⟨g, hg, hgr⟩ := (hc i).1
    exact ⟨e ∘ g, e.isEmbedding.comp hg, by rw [range_comp, hgr]⟩
  · rintro ⟨f, hf, hfi⟩
    refine (hc i).2.1 ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_⟩
    rw [image_comp, hfi, ← image_comp, e.symm_comp_self, image_id]
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hb
    exact Set.disjoint_left.1 (hc i).2.2 hy ((he y).1 hb)
  · exact (he _).trans ((hγ j).2 t)
  · exact Set.disjoint_image_of_injective e.injective (hcc hij)
  · change Disjoint (range (e ∘ γ i)) (range (e ∘ γ j))
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective e.injective (hγγ hij)
  · rw [range_comp]
    exact Set.disjoint_image_of_injective e.injective (hcγ i j)
  · rw [hD, image_union, image_iUnion, image_iUnion]
    congr 1
    exact iUnion_congr fun j => (range_comp _ _).symm
  · by_cases hxD : x ∈ e '' D
    · have h1 := isTrivialArc_image_homeomorph e.symm he' hx
      rw [e.symm.image_connectedComponentIn hxD, ← image_comp, e.symm_comp_self, image_id] at h1
      exact htriv (e.symm x) h1
    · rw [connectedComponentIn_eq_empty hxD] at hx
      exact not_isTrivialArc_empty hx

end Simple

/-! ### Stated simple diagrams of Müller's basis -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The empty tangle is a stated simple diagram of Müller's basis. -/
theorem isMullerDiagram_empty : (StatedTangle.empty I (I.boundary S) ℤˣ).IsMullerDiagram o := by
  have hD : Prod.fst '' (StatedTangle.empty I (I.boundary S) ℤˣ).1.1 = (∅ : Set S) :=
    image_empty _
  refine ⟨?_, fun z => ?_, isPositivelyOrdered_empty o,
    fun x _ l p hp => absurd hp (notMem_empty _),
    fun ψ _ => ⟨1, fun x _ l p hp => absurd hp (notMem_empty _)⟩⟩
  · rw [hD]
    exact isSimpleDiagram_empty
  · have h1 : {h : ℝ | (z, h) ∈ (StatedTangle.empty I (I.boundary S) ℤˣ).1.1} = ∅ :=
      eq_empty_of_forall_notMem fun h hh => hh
    rw [h1]
    exact ordConnected_empty

/-- A stated simple diagram of Müller's basis is positively ordered. -/
theorem isPositivelyOrdered_of_isMullerDiagram {T : StatedSurfaceTangle I S}
    (h : T.IsMullerDiagram o) : T.IsPositivelyOrdered o :=
  h.2.2.1

/-- The projection of a stated simple diagram of Müller's basis is a simple diagram. -/
theorem isSimpleDiagram_of_isMullerDiagram {T : StatedSurfaceTangle I S}
    (h : T.IsMullerDiagram o) : IsSimpleDiagram I (Prod.fst '' T.1.1) :=
  h.1

/-- The unit of the reduced stated skein algebra, the class of the empty diagram, is an element
of Müller's basis. -/
theorem one_mem_mullerBasis [FiniteDimensional ℝ E] (R : Type*) [CommRing R] (r : Rˣ) :
    (1 : ReducedStatedSkein o R r) ∈ ReducedStatedSkein.mullerBasis o R r :=
  ⟨StatedTangle.empty I (I.boundary S) ℤˣ, isMullerDiagram_empty o,
    (map_one (ReducedStatedSkein.ofStatedSkein o R r)).symm⟩

/-- **The empty surface.**  On an empty surface the empty diagram is the only stated tangle, and
Müller's basis consists of the unit alone, the class of the empty diagram. -/
theorem mullerBasis_eq_singleton_of_isEmpty [FiniteDimensional ℝ E] [IsEmpty S] (R : Type*)
    [CommRing R] (r : Rˣ) :
    ReducedStatedSkein.mullerBasis o R r = {(1 : ReducedStatedSkein o R r)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 (one_mem_mullerBasis o R r))
  rintro x ⟨T, -, rfl⟩
  have hT : T = StatedTangle.empty I (I.boundary S) ℤˣ :=
    Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [hT]
  exact map_one (ReducedStatedSkein.ofStatedSkein o R r)

/-- In a stated simple diagram of Müller's basis all the ends on one component of the diagram
have the same state: `+` on a component that is not a corner arc, and the state of the puncture
on a corner arc.  In particular the two ends of an arc have the same state. -/
theorem state_eq_of_isMullerDiagram {T : StatedSurfaceTangle I S}
    (h : T.IsMullerDiagram o) {x : S} {l l' : ℤˣ} {p p' : S × ℝ} (hp : p ∈ T.1.2 l)
    (hp' : p' ∈ T.1.2 l') (hx : p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x)
    (hx' : p'.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x) : l = l' := by
  obtain ⟨-, -, -, h5, h6⟩ := h
  by_cases hc : ∃ ψ, IsCornerCurveAt I ψ (connectedComponentIn (Prod.fst '' T.1.1) x)
  · obtain ⟨-, ψ', hψ', -, himg⟩ := hc
    obtain ⟨ε, hε⟩ := h6 ψ' hψ'
    have hat : IsCornerCurveAt I ψ' (connectedComponentIn (Prod.fst '' T.1.1) x) := by
      refine ⟨ψ', hψ', ?_, himg⟩
      have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc :=
        nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hy0
      exact mem_image_of_mem ψ' ⟨hy, hy0⟩
    exact (hε x hat l p hp hx).trans (hε x hat l' p' hp' hx').symm
  · exact (h5 x hc l p hp hx).trans (h5 x hc l' p' hp' hx').symm

/-- In a stated simple diagram of Müller's basis an end with the state `-` lies on a component
that is a corner arc at some boundary puncture. -/
theorem exists_isCornerCurveAt_of_mem_ends_neg [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} (h : T.IsMullerDiagram o) {p : S × ℝ}
    (hp : p ∈ T.1.2 (-1)) :
    ∃ ψ, IsCornerCurveAt I ψ (connectedComponentIn (Prod.fst '' T.1.1) p.1) := by
  by_contra hc
  have hpT : p ∈ T.1.1 := (T.ends_subset_inter_boundary (-1) hp).1
  have h1 := h.2.2.2.1 p.1 hc (-1) p hp
    (mem_connectedComponentIn (mem_image_of_mem Prod.fst hpT))
  exact absurd h1 (by decide)

/-- **The state `-` lies next to a puncture.**  The boundary component under an end with the
state `-` of a stated simple diagram is not compact: it runs into the puncture of the corner arc
on which the end lies.  So an arc that reaches a closed boundary circle has the state `+` there,
also on a surface with boundary punctures elsewhere. -/
theorem not_isCompact_boundary_of_mem_ends_neg [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} (h : T.IsMullerDiagram o) {p : S × ℝ}
    (hp : p ∈ T.1.2 (-1)) :
    ¬ IsCompact (connectedComponentIn (I.boundary S) p.1) := by
  intro hC
  obtain ⟨hpT, hpb⟩ := T.ends_subset_inter_boundary (-1) hp
  have hp1 : p.1 ∈ I.boundary S := by
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hpb
    exact hpb.1
  obtain ⟨-, ψ, ⟨hcont, hemb, hbd⟩, -, himg⟩ := exists_isCornerCurveAt_of_mem_ends_neg o h hp
  have hmem : p.1 ∈ ψ '' cornerCurve :=
    himg ▸ mem_connectedComponentIn (mem_image_of_mem Prod.fst hpT)
  obtain ⟨x, hx, hxp⟩ := hmem
  have hx0 : x ≠ 0 := by
    rintro rfl
    change 4 * ((0 : EuclideanHalfSpace 2).1 0) = 1 - (0 : EuclideanHalfSpace 2).1 1 ^ 2 at hx
    norm_num [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl] at hx
  have hxz : x.1 0 = 0 := (hbd x hx0).1 (hxp ▸ hp1)
  have hxx : x.1 1 * x.1 1 = 1 := by
    have h1 : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    rw [hxz] at h1
    nlinarith
  have habs : |x.1 1| = 1 := by rcases mul_self_eq_one_iff.1 hxx with e | e <;> simp [e]
  set g : ℝ → EuclideanHalfSpace 2 := fun t => bpt (t * x.1 1)
  have hg : Continuous g := continuous_bpt.comp (continuous_id.mul continuous_const)
  have hg0 : ∀ t ∈ Ioc (0 : ℝ) 1, g t ∈ standardHalfDisc \ {0} := by
    refine fun t ht => ⟨bpt_mem_standardHalfDisc ?_, fun he => ?_⟩
    · rw [abs_mul, habs, mul_one, abs_of_pos ht.1]
      linarith [ht.2]
    · have h2 := congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) (mem_singleton_iff.1 he)
      simp only [g, bpt_val_one] at h2
      change t * x.1 1 = 0 at h2
      rcases mul_eq_zero.1 h2 with e | e
      · linarith [ht.1]
      · rw [e] at hxx
        norm_num at hxx
  have hsub : ψ '' (g '' Ioc (0 : ℝ) 1) ⊆ connectedComponentIn (I.boundary S) p.1 := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · refine (isPreconnected_Ioc.image g hg.continuousOn).image ψ (hcont.mono ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact (hg0 t ht).2
    · refine ⟨g 1, mem_image_of_mem g (right_mem_Ioc.2 one_pos), ?_⟩
      rw [show g 1 = x by simp only [g, one_mul]; exact (eq_bpt hxz).symm, hxp]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact (hbd _ (hg0 t ht).2).2 (bpt_val_zero _)
  set K : Set ↥(standardHalfDisc \ {0} : Set (EuclideanHalfSpace 2)) :=
    Subtype.val ⁻¹' (g '' Icc 0 1)
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hK : Subtype.val '' K = g '' Ioc (0 : ℝ) 1 := by
    rw [Subtype.image_preimage_coe]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨hy, t, ht, rfl⟩
      refine mem_image_of_mem g ⟨lt_of_le_of_ne ht.1 fun e => hy.2 ?_, ht.2⟩
      simp only [g, ← e, zero_mul, mem_singleton_iff]
      exact (eq_bpt (x := (0 : EuclideanHalfSpace 2)) rfl).symm
    · obtain ⟨t, ht, rfl⟩ := hy
      exact ⟨hg0 t ht, mem_image_of_mem g (Ioc_subset_Icc_self ht)⟩
  have hKc : IsClosed K :=
    ((isCompact_Icc.image hg).isClosed).preimage continuous_subtype_val
  have himgK : (standardHalfDisc \ {0}).domRestrict ψ '' K = ψ '' (g '' Ioc (0 : ℝ) 1) := by
    rw [← hK, image_image]
    rfl
  have hcomp : IsCompact (g '' Ioc (0 : ℝ) 1) := by
    rw [← hK]
    refine (hemb.isInducing.isCompact_iff.2 ?_).image continuous_subtype_val
    exact hC.of_isClosed_subset (hemb.isClosedMap K hKc) (himgK ▸ hsub)
  have h00 : g 0 ∈ g '' Ioc (0 : ℝ) 1 := by
    rw [← hcomp.isClosed.closure_eq]
    refine image_closure_subset_closure_image hg ⟨0, ?_, rfl⟩
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  obtain ⟨t, ht, hte⟩ := h00
  have h2 := congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) hte
  simp only [g, bpt_val_one, zero_mul] at h2
  rcases mul_eq_zero.1 h2 with e | e
  · linarith [ht.1]
  · rw [e] at hxx
    norm_num at hxx

/-- In a stated simple diagram of Müller's basis all the ends on the corner arcs at one and the
same boundary puncture have the same state: the sign belongs to the puncture, not to the single
arc. -/
theorem state_eq_of_isCornerCurveAt [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} (h : T.IsMullerDiagram o)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsCornerChart I ψ) {x x' : S}
    (hx : IsCornerCurveAt I ψ (connectedComponentIn (Prod.fst '' T.1.1) x))
    (hx' : IsCornerCurveAt I ψ (connectedComponentIn (Prod.fst '' T.1.1) x')) {l l' : ℤˣ}
    {p p' : S × ℝ} (hp : p ∈ T.1.2 l) (hp' : p' ∈ T.1.2 l')
    (hpx : p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x)
    (hpx' : p'.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x') : l = l' := by
  obtain ⟨ε, hε⟩ := h.2.2.2.2 ψ hψ
  exact (hε x hx l p hp hpx).trans (hε x' hx' l' p' hp' hpx').symm

/-- On a surface without boundary punctures every end of a stated simple diagram of Müller's
basis has the state `+`: no component of the diagram is a corner arc. -/
theorem state_eq_one_of_forall_not_isCornerChart [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} (h : T.IsMullerDiagram o)
    (hno : ∀ ψ : EuclideanHalfSpace 2 → S, ¬IsCornerChart I ψ) {l : ℤˣ} {p : S × ℝ}
    (hp : p ∈ T.1.2 l) : l = 1 := by
  obtain ⟨-, -, -, h5, -⟩ := h
  have hpT : p ∈ T.1.1 := (T.ends_subset_inter_boundary l hp).1
  refine h5 p.1 ?_ l p hp (mem_connectedComponentIn (mem_image_of_mem Prod.fst hpT))
  rintro ⟨ψ, ψ', hψ', -⟩
  exact hno ψ' hψ'

/-- On a compact surface every end of a stated simple diagram of Müller's basis has the state
`+`: a compact surface has no boundary puncture, so no component of the diagram is a corner
arc. -/
theorem state_eq_one_of_compactSpace [FiniteDimensional ℝ E] [CompactSpace S]
    {T : StatedSurfaceTangle I S} (h : T.IsMullerDiagram o) {l : ℤˣ} {p : S × ℝ}
    (hp : p ∈ T.1.2 l) : l = 1 :=
  state_eq_one_of_forall_not_isCornerChart o h not_isCornerChart_of_compactSpace hp

/-- A smooth orientation-preserving chart of the surface at a boundary puncture
(`Skein.IsOrientedCorner`) is a topological chart at this puncture. -/
theorem isCornerChart_of_isOrientedCorner [FiniteDimensional ℝ E]
    {ψ : EuclideanHalfSpace 2 → S} (h : IsOrientedCorner o ψ) : IsCornerChart I ψ :=
  ⟨h.1.continuousOn, h.2.2.1, h.2.2.2.1⟩

/-- An arc that cuts off a half-disc through a smooth orientation-preserving chart of the
surface at a boundary point (`Skein.IsOrientedHalfDisc`) is a trivial arc. -/
theorem isTrivialArc_of_isOrientedHalfDisc [FiniteDimensional ℝ E]
    {ψ : EuclideanHalfSpace 2 → S} (h : IsOrientedHalfDisc o ψ) :
    IsTrivialArc I (ψ '' cornerCurve) :=
  ⟨ψ, h.1.continuous, h.2.2.1, h.2.2.2, rfl⟩

/-- A stack of two stated tangles that have points over one and the same point of the surface
is not a stated simple diagram of Müller's basis: over this point the stack has a point above
the height `0`, a point below it and no point at the height `0`, so it does not stand vertically
over its projection.  So the product of two diagrams is in general not given by a diagram. -/
theorem not_isMullerDiagram_stack {T₁ T₂ : StatedSurfaceTangle I S} {z : S} {h₁ h₂ : ℝ}
    (hz₁ : (z, h₁) ∈ T₁.1.1) (hz₂ : (z, h₂) ∈ T₂.1.1) : ¬ (T₁.stack T₂).IsMullerDiagram o := by
  rintro ⟨-, hord, -⟩
  have hup : (z, Height.up h₁) ∈ (T₁.stack T₂).1.1 := Or.inl ⟨(z, h₁), hz₁, rfl⟩
  have hdown : (z, Height.down h₂) ∈ (T₁.stack T₂).1.1 := Or.inr ⟨(z, h₂), hz₂, rfl⟩
  have h0 : (z, (0 : ℝ)) ∈ (T₁.stack T₂).1.1 :=
    (hord z).out hdown hup ⟨(Height.down_neg h₂).le, (Height.up_pos h₁).le⟩
  rcases h0 with ⟨p, -, hp⟩ | ⟨p, -, hp⟩
  · exact (Height.up_pos p.2).ne' (congrArg Prod.snd hp)
  · exact (Height.down_neg p.2).ne (congrArg Prod.snd hp)

end

/-- The U-turn of the half-plane is not a stated simple diagram of Müller's basis, whatever its
heights and its states: it cuts off a half-disc, the image of the standard one under the chart
`(x₀, x₁) ↦ (x₀, (x₁ + 1) / 2)`. -/
theorem not_isMullerDiagram_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ¬ (uTurnTangle h₀ h₁ hh ε₀ ε₁).IsMullerDiagram halfPlaneOrientation := by
  rintro ⟨⟨-, htriv⟩, -⟩
  refine htriv (bpt 0) ?_
  rw [fst_image_uTurnTangle, isPreconnected_parabola.connectedComponentIn bpt_zero_mem_parabola,
    ← stretch_image_cornerCurve]
  exact isTrivialArc_of_isOrientedHalfDisc halfPlaneOrientation
    (isOrientedHalfDisc_stretch (by norm_num) _)

/-- The U-turn arc of the half-plane, the arc of parabola between the boundary points `(0, 0)`
and `(0, 1)`, is a trivial arc: it cuts off a half-disc. -/
theorem isTrivialArc_parabola : IsTrivialArc (𝓡∂ 2) parabola := by
  rw [← stretch_image_cornerCurve]
  exact isTrivialArc_of_isOrientedHalfDisc halfPlaneOrientation
    (isOrientedHalfDisc_stretch (by norm_num) _)

/-- **A trivial arc is not a simple diagram.**  The U-turn arc of the half-plane is a properly
embedded arc, but it is not a simple diagram: it cuts off a half-disc. -/
theorem not_isSimpleDiagram_parabola :
    (∃ P, Surface.IsRelMulticurve (𝓡∂ 2) P parabola) ∧ ¬ IsSimpleDiagram (𝓡∂ 2) parabola :=
  ⟨exists_isRelMulticurve_parabola,
    not_isSimpleDiagram_of_isTrivialArc isPreconnected_parabola isTrivialArc_parabola⟩

/-! ### An arc that touches the boundary -/

section Tangent

open Skein.TangentArc

/-- The arc `x₀ = (x₁ (1 - x₁))²` of the half-plane, which touches the boundary line at its two
end points, is a trivial arc: it is the image of the standard curve under the map
`(x₀, x₁) ↦ (x₀², (x₁ + 1) / 2)`, a chart of the half-plane at its boundary which is not
smooth with invertible differential there. -/
theorem isTrivialArc_tangentArc : IsTrivialArc (𝓡∂ 2) tangentArc :=
  ⟨sq ∘ stretch (1 / 2) (1 / 2),
    continuous_sq.comp (isOrientedHalfDisc_stretch (by norm_num) _).1.continuous,
    fun _ hx _ hy h =>
      (isOrientedHalfDisc_stretch (a := 1 / 2) (by norm_num) (1 / 2)).2.2.1 hx hy
        (injective_sq h),
    fun x => (sq_mem_boundary_iff _).trans (by rw [stretch_val_zero]),
    image_cornerCurve_eq_tangentArc⟩

/-- The arc `x₀ = (x₁ (1 - x₁))²` of the half-plane is a trivial arc, but it is not cut off
through a smooth chart: no smooth map of the half-plane to itself with injective differential
that sends exactly the boundary line to the boundary line carries the standard curve onto it,
because the standard curve crosses the boundary line and the arc touches it.  So the charts that
tell trivial arcs cannot be asked to be smooth. -/
theorem isTrivialArc_tangentArc_not_smooth :
    IsTrivialArc (𝓡∂ 2) tangentArc ∧
      ∀ ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ →
        (∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) →
        (∀ x, ψ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0) →
        ψ '' cornerCurve ≠ tangentArc :=
  ⟨isTrivialArc_tangentArc, fun _ hψ hinj hbd => image_cornerCurve_ne_tangentArc hψ hinj hbd⟩

/-- **A trivial arc that touches the boundary.**  The stated tangle over the arc
`x₀ = (x₁ (1 - x₁))²` of the half-plane, which touches the boundary line at both ends, is not a
stated simple diagram of Müller's basis, whatever its heights and its states: the arc cuts off
a half-disc, as the U-turn does, to which it is isotopic. -/
theorem not_isMullerDiagram_tangentTangle (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ¬ (tangentTangle h₀ h₁ hh ε₀ ε₁).IsMullerDiagram halfPlaneOrientation := by
  rintro ⟨⟨-, htriv⟩, -⟩
  refine htriv (tangentCurve 0) ?_
  rw [fst_image_tangentTangle,
    isPreconnected_tangentArc.connectedComponentIn tangentCurve_zero_mem]
  exact isTrivialArc_tangentArc

/-- The arc `x₀ = (x₁ (1 - x₁))²` of the half-plane, which touches the boundary line at both
ends, is not a simple diagram: it is a trivial arc. -/
theorem not_isSimpleDiagram_tangentArc : ¬ IsSimpleDiagram (𝓡∂ 2) tangentArc :=
  not_isSimpleDiagram_of_isTrivialArc isPreconnected_tangentArc isTrivialArc_tangentArc

end Tangent

/-! ### A trivial loop -/

/-- **A trivial loop is not a simple diagram.**  The unit circle of the plane is not a simple
diagram: it bounds a disc. -/
theorem not_isSimpleDiagram_unit_circle : ¬ IsSimpleDiagram 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) :=
  fun h => Surface.not_isMulticurve_unit_circle (isSimpleDiagram_iff_isMulticurve.1 h)

/-- **A trivial loop.**  The cylinder over the unit circle of the plane, the unknot with its
vertical framing, is not a stated simple diagram of Müller's basis, for any orientation of the
plane: the unit circle bounds a disc, so it is not a simple diagram. -/
theorem not_isMullerDiagram_circle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ¬ (linkTangle (𝓘(ℝ, ℂ).boundary ℂ) ℤˣ CircleBand.isBandFamily_band).IsMullerDiagram o := by
  rintro ⟨hD, -⟩
  have hfst : Prod.fst '' (linkTangle (𝓘(ℝ, ℂ).boundary ℂ) ℤˣ
      CircleBand.isBandFamily_band).1.1 = Metric.sphere (0 : ℂ) 1 := by
    change Prod.fst '' bandSet (fun _ : Fin 1 => CircleBand.band) = _
    rw [CircleBand.bandSet_band]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.2 hx.1
    · intro hz
      exact ⟨(z, 0), ⟨mem_sphere_zero_iff_norm.1 hz, by norm_num⟩, rfl⟩
  rw [hfst] at hD
  exact not_isSimpleDiagram_unit_circle hD

/-! ### The arc across the strip -/

section Strip

variable (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))

/-- The arc across the strip `[0, 1] × ℝ` is positively ordered, for every orientation of the
strip, all heights of its ends and all states: its two ends lie on different boundary lines of
the strip, and on each line there is nothing to compare. -/
theorem isPositivelyOrdered_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsPositivelyOrdered o := by
  rintro p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
  have h1 := fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hy
  rw [hpx, hqy] at h1
  have h2 := fst_eq_of_mem_stripTangle hr ε₀ ε₁ hp hq h1
  rw [← hpx, ← hqy] at h2
  rw [hψ.2.2.1 hxD hyD h2] at hyx
  exact absurd hyx (lt_irrefl _)

/-- The segment across the strip is not a trivial arc: its two ends lie on the two different
boundary lines of the strip, so it cuts off no half-disc. -/
theorem not_isTrivialArc_crossSegment :
    ¬ IsTrivialArc ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) crossSegment := by
  rintro ⟨ψ, hψ, hinj, hbd, h⟩
  exact image_cornerCurve_ne_crossSegment hψ hinj hbd h

/-- **A simple diagram.**  The segment across the strip is a simple diagram: a properly embedded
arc that cuts off no half-disc. -/
theorem isSimpleDiagram_crossSegment :
    IsSimpleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) crossSegment :=
  isSimpleDiagram_of_isPreconnected isPreconnected_crossSegment
    exists_isRelMulticurve_crossSegment not_isTrivialArc_crossSegment

/-- The strip has a boundary puncture at its upper end: the map `Skein.StripCorner.chart`, which
sends the point `x ≠ 0` of the half-plane on the curve `4 λ x₀ = λ² - x₁²` to the point
`((x₁ / λ + 1) / 2, - log λ)` of the strip, is a topological chart of the strip at a boundary
puncture. -/
theorem isCornerChart_strip : IsCornerChart ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) StripCorner.chart :=
  ⟨StripCorner.continuousOn_chart,
    StripCorner.isClosedEmbedding_chart PuncturedBoundary.isClosed_standardHalfDisc,
    fun _ hx => StripCorner.chart_mem_boundary_iff hx⟩

/-- The segment across the strip is a corner arc: it cuts off the upper end of the strip, a
neighbourhood of a boundary puncture. -/
theorem isCornerCurveAt_crossSegment :
    IsCornerCurveAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) StripCorner.chart crossSegment := by
  refine ⟨StripCorner.chart, isCornerChart_strip, ?_, StripCorner.chart_image_cornerCurve⟩
  have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc :=
    nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hy0
  exact mem_image_of_mem StripCorner.chart ⟨hy, hy0⟩

/-- **A diagram of Müller's basis.**  The arc across the strip with one and the same state at
both ends, `+` or `-`, is a stated simple diagram of Müller's basis, for every orientation of
the strip: the segment across the strip is a properly embedded arc that does not cut off a
half-disc, and it is a corner arc at the ends of the strip, so it may have the state `-`. -/
theorem isMullerDiagram_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε : ℤˣ) :
    (stripTangle h₀ h₁ r hr ε ε).IsMullerDiagram o := by
  refine ⟨?_, ordConnected_stripTangle hr ε ε,
    isPositivelyOrdered_strip o _ _ _ hr _ _, fun x hx l p hp hpx => ?_,
    fun ψ _ => ⟨ε, fun x _ l p hp _ => eq_of_mem_stripTangle_ends hr ε hp⟩⟩
  · rw [fst_image_stripTangle]
    exact isSimpleDiagram_crossSegment
  · rw [fst_image_stripTangle] at hx hpx
    by_cases hxs : x ∈ crossSegment
    · rw [isPreconnected_crossSegment.connectedComponentIn hxs] at hx
      exact absurd ⟨StripCorner.chart, isCornerCurveAt_crossSegment⟩ hx
    · rw [connectedComponentIn_eq_empty hxs] at hpx
      exact absurd hpx (notMem_empty _)

/-- The arc across the strip with two different states at its ends is not a stated simple
diagram of Müller's basis, for any orientation of the strip. -/
theorem not_isMullerDiagram_strip_of_ne (h₀ h₁ r : ℝ) (hr : 0 < r) {ε₀ ε₁ : ℤˣ} (hne : ε₀ ≠ ε₁) :
    ¬ (stripTangle h₀ h₁ r hr ε₀ ε₁).IsMullerDiagram o := by
  intro h
  have hseg : ∀ p ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1, p.1 ∈ connectedComponentIn
      (Prod.fst '' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1) ((⟨0, left_mem_Icc.2 zero_le_one⟩, 0)) := by
    intro p hp
    rw [fst_image_stripTangle, isPreconnected_crossSegment.connectedComponentIn rfl]
    exact ((mem_stripTangle_bands hr ε₀ ε₁ p).1 hp).1
  have hl := left_mem_stripTangle_ends (h₀ := h₀) (h₁ := h₁) hr ε₀ ε₁
  have hr' := right_mem_stripTangle_ends (h₀ := h₀) (h₁ := h₁) hr ε₀ ε₁
  exact hne (state_eq_of_isMullerDiagram o h hl hr' (hseg _ (left_mem_stripTangle hr ε₀ ε₁))
    (hseg _ (right_mem_stripTangle hr ε₀ ε₁)))

/-- The arc across the strip stacked on itself is not a stated simple diagram of Müller's basis,
although the arc is one: the two copies lie over the same segment. -/
theorem not_isMullerDiagram_stack_strip (h₀ h₁ r : ℝ) (hr : 0 < r) :
    ¬ ((stripTangle h₀ h₁ r hr (1 : ℤˣ) 1).stack
      (stripTangle h₀ h₁ r hr 1 1)).IsMullerDiagram o :=
  not_isMullerDiagram_stack o (left_mem_stripTangle hr 1 1) (left_mem_stripTangle hr 1 1)

/-- The arc across the bigon, the strip with its standard orientation, with one and the same
state at both ends, which both lie at the height `0`, is a stated simple diagram of Müller's
basis. -/
theorem isMullerDiagram_bigon_arc (ε : ℤˣ) :
    (stripTangle 0 0 1 one_pos ε ε).IsMullerDiagram Bigon.orientation :=
  isMullerDiagram_strip _ 0 0 1 one_pos ε

/-- The classes of the arc across the bigon with the states `+ +` and with the states `- -`
are elements of Müller's basis of the reduced stated skein algebra of the bigon. -/
theorem mk_strip_mem_mullerBasis (R : Type*) [CommRing R] (r : Rˣ) (h₀ h₁ w : ℝ) (hw : 0 < w)
    (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein Bigon.orientation R r
        (StatedSkein.mk Bigon.orientation R r (stripTangle h₀ h₁ w hw ε ε)) ∈
      ReducedStatedSkein.mullerBasis Bigon.orientation R r :=
  ⟨_, isMullerDiagram_strip _ h₀ h₁ w hw ε, rfl⟩

end Strip

/-! ### A radial arc of the annulus -/

section Annulus

open Skein.AnnulusArc

variable (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle))

/-- The radial arc of the closed annulus `[0, 1] × Circle` is positively ordered, for every
orientation of the annulus, all heights of its ends and all states: its two ends lie on
different boundary circles. -/
theorem isPositivelyOrdered_radial (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (radialTangle h₀ h₁ r hr ε₀ ε₁).IsPositivelyOrdered o := by
  rintro p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
  have h1 := AnnulusArc.fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hy
  rw [hpx, hqy] at h1
  have h2 := fst_eq_of_mem_radialTangle hr ε₀ ε₁ hp hq h1
  rw [← hpx, ← hqy] at h2
  rw [hψ.2.2.1 hxD hyD h2] at hyx
  exact absurd hyx (lt_irrefl _)

/-- The radial segment of the closed annulus is not a trivial arc: its two ends lie on the two
different boundary circles. -/
theorem not_isTrivialArc_radialSegment :
    ¬ IsTrivialArc ((𝓡∂ 1).prod (𝓡 1)) radialSegment := by
  rintro ⟨ψ, hψ, hinj, hbd, h⟩
  exact image_cornerCurve_ne_radialSegment hψ hinj hbd h

/-- The radial segment of the closed annulus, a compact surface, is a simple diagram. -/
theorem isSimpleDiagram_radialSegment :
    IsSimpleDiagram ((𝓡∂ 1).prod (𝓡 1)) radialSegment :=
  isSimpleDiagram_of_isPreconnected isPreconnected_radialSegment
    exists_isRelMulticurve_radialSegment not_isTrivialArc_radialSegment

/-- **An arc that is not a corner arc.**  The radial arc of the closed annulus with the state
`+` at both ends is a stated simple diagram of Müller's basis, for every orientation of the
annulus: the radial segment is a properly embedded arc that cuts off no half-disc. -/
theorem isMullerDiagram_radial (h₀ h₁ r : ℝ) (hr : 0 < r) :
    (radialTangle h₀ h₁ r hr (1 : ℤˣ) 1).IsMullerDiagram o := by
  refine ⟨?_, ordConnected_radialTangle hr 1 1,
    isPositivelyOrdered_radial o _ _ _ hr _ _,
    fun x _ l p hp _ => eq_of_mem_radialTangle_ends hr 1 hp,
    fun ψ _ => ⟨1, fun x _ l p hp _ => eq_of_mem_radialTangle_ends hr 1 hp⟩⟩
  rw [fst_image_radialTangle]
  exact isSimpleDiagram_radialSegment

/-- **The state `-` needs a corner arc.**  The radial arc of the closed annulus whose end on the
circle `{0} × Circle` has the state `-` is not a stated simple diagram of Müller's basis,
whatever the state of its other end and the orientation: the annulus is compact, so it has no
boundary puncture and the arc is not a corner arc.  In particular the states `- -`, which a
corner arc may have, are excluded here. -/
theorem not_isMullerDiagram_radial_neg (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₁ : ℤˣ) :
    ¬ (radialTangle h₀ h₁ r hr (-1 : ℤˣ) ε₁).IsMullerDiagram o := fun h =>
  absurd (state_eq_one_of_compactSpace o h (left_mem_radialTangle_ends hr (-1) ε₁)) (by decide)

/-- The radial arc of the closed annulus, with its product orientation, with the state `+` at
both ends, which both lie at the height `0`, is a stated simple diagram of Müller's basis, and
its class is an element of Müller's basis. -/
theorem mk_radial_mem_mullerBasis (R : Type*) [CommRing R] (r : Rˣ) :
    ReducedStatedSkein.ofStatedSkein
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) R r
        (StatedSkein.mk _ R r (radialTangle 0 0 1 one_pos 1 1)) ∈
      ReducedStatedSkein.mullerBasis
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) R r :=
  ⟨_, isMullerDiagram_radial _ 0 0 1 one_pos, rfl⟩

/-- **A non-member on a surface with boundary.**  Let `3 = 0` in the non-trivial ring `R` and let
`r² = -1`.  In the reduced stated skein algebra of the closed annulus, for every orientation, the
class of the radial arc with the state `-` at one end and `+` at the other is not an element of
Müller's basis: the annulus has no boundary puncture, and a linear form on the algebra is `0` or
`1` on the elements of the basis and `r⁻¹` on this arc.  So the states matter for the set. -/
theorem mk_radial_neg_one_notMem_mullerBasis {R : Type*} [CommRing R] [Nontrivial R] {r : Rˣ}
    (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ReducedStatedSkein.ofStatedSkein o R r
        (StatedSkein.mk o R r (radialTangle 0 0 1 one_pos (-1) 1)) ∉
      ReducedStatedSkein.mullerBasis o R r := by
  rintro ⟨T, hT, h⟩
  rw [ReducedStatedSanity.ofStatedSkein_eq_iff] at h
  have hbot : StatedSkein.badArcIdeal o R r ≤ ⊥ := by
    rw [StatedSkein.badArcIdeal, TwoSidedIdeal.span_le]
    rintro _ ⟨U, ⟨U₀, ⟨ψ, -, hψ, -⟩, -⟩, -⟩
    exact absurd (isCornerChart_of_isOrientedCorner o hψ) (not_isCornerChart_of_compactSpace ψ)
  have h1 := congrArg (StatedSkein.gaugedEndWeightFunctional o gauge
    (PuncturedHalfPlane.signRoot r) (PuncturedHalfPlane.signRoot_sq_mul hr) r h3 hr)
    (sub_eq_zero.1 ((TwoSidedIdeal.mem_bot _).1 (hbot h)))
  rw [StatedSkein.gaugedEndWeightFunctional_mk, StatedSkein.gaugedEndWeightFunctional_mk,
    gaugedEndWeight_radialTangle, PuncturedHalfPlane.signRoot_one] at h1
  rcases gaugedEndWeight_eq_zero_or_one (PuncturedHalfPlane.signRoot r) ((r⁻¹ : Rˣ) : R) T
    fun l p hp => state_eq_one_of_compactSpace o hT hp with e | e <;> rw [e] at h1
  · exact (r⁻¹).ne_zero (by linear_combination h1 + ((r⁻¹ : Rˣ) : R) * h3)
  · have hr1 : (r : R) = 1 := by
      linear_combination (-(r : R)) * h1 - 2 * Units.mul_inv r - h3
    rw [hr1] at hr
    exact one_ne_zero (by linear_combination h3 - hr : (1 : R) = 0)

/-- On the closed annulus over the field with nine elements, for its unit `i`, the radial arc with
the states `+ +` gives an element of Müller's basis and the one with the states `- +` does not. -/
theorem mullerBasis_annulus_F9 :
    ReducedStatedSkein.ofStatedSkein o F9 F9.i
        (StatedSkein.mk o F9 F9.i (radialTangle 0 0 1 one_pos 1 1)) ∈
      ReducedStatedSkein.mullerBasis o F9 F9.i ∧
    ReducedStatedSkein.ofStatedSkein o F9 F9.i
        (StatedSkein.mk o F9 F9.i (radialTangle 0 0 1 one_pos (-1) 1)) ∉
      ReducedStatedSkein.mullerBasis o F9 F9.i :=
  ⟨⟨_, isMullerDiagram_radial o 0 0 1 one_pos, rfl⟩,
    mk_radial_neg_one_notMem_mullerBasis o F9.three_eq_zero F9.i_sq⟩

end Annulus

/-! ### A closed boundary curve -/

section ClosedBoundary

open Skein.AnnulusArc

/-- **A closed boundary curve.**  On the boundary circle `{0} × Circle` of the closed annulus,
with the product of the orientation of the segment and of the counterclockwise orientation of
the circle, every point comes before every other point in the direction of the boundary: an
orientation-preserving chart at the boundary covers any arc of the circle that is shorter than
the whole circle, and one can go around the circle from either point to the other one. -/
theorem boundaryPrecedes_annulus_of_ne {v w : Circle} (h : v ≠ w) :
    BoundaryPrecedes ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
      ((⊥ : Icc (0 : ℝ) 1), v) ((⊥ : Icc (0 : ℝ) 1), w) := by
  obtain ⟨s, t, h1, h2, rfl, rfl⟩ := exists_angles_of_ne h
  obtain ⟨ψ, hψ, h3, h4⟩ := exists_isOrientedHalfDisc_of_lt h1 h2
  refine ⟨ψ, hψ, bpt 3, bpt_mem_standardHalfDisc (by norm_num), bpt (-3),
    bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 3, bpt_val_zero (-3), ?_, h3, h4⟩
  rw [bpt_val_one, bpt_val_one]
  norm_num

/-- A stated tangle of the closed annulus that has points over two different points of the
boundary circle `{0} × Circle` is not positively ordered, whatever the heights of these points:
each of the two would have to be lower than the other one.  So a positively ordered tangle
meets this circle over at most one point. -/
theorem not_isPositivelyOrdered_annulus
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle)} {v w : Circle}
    {a b : ℝ} (hv : (((⊥ : Icc (0 : ℝ) 1), v), a) ∈ T.1.1)
    (hw : (((⊥ : Icc (0 : ℝ) 1), w), b) ∈ T.1.1) (hne : v ≠ w) :
    ¬ T.IsPositivelyOrdered ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) :=
  fun h => lt_asymm (h _ hv _ hw (boundaryPrecedes_annulus_of_ne hne))
    (h _ hw _ hv (boundaryPrecedes_annulus_of_ne hne.symm))

/-- The arc of the closed annulus from the point `(0, 1)` to the point `(0, exp i)` has both
ends on the boundary circle `{0} × Circle`.  The stated tangle over it is positively ordered
for no heights `h₀` and `h₁` of its ends and no states, in neither of the two orders of the
heights; for the U-turn of the half-plane, whose ends lie on a boundary line, exactly one of
the two orders is positive. -/
theorem not_isPositivelyOrdered_turnTangle (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ¬ (turnTangle h₀ h₁ hh ε₀ ε₁).IsPositivelyOrdered
      ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) :=
  not_isPositivelyOrdered_annulus (left_mem_turnTangle hh ε₀ ε₁)
    (right_mem_turnTangle hh ε₀ ε₁) one_ne_exp_one

end ClosedBoundary

/-! ### Closed curves on the torus -/

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- **Loops.**  For coprime `p` and `q` the curve of slope `(p, q)` of the torus is a simple
diagram: a simple closed curve that bounds no disc. -/
theorem isSimpleDiagram_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    IsSimpleDiagram ((𝓡 1).prod (𝓡 1)) (torusCurve p q) :=
  isSimpleDiagram_iff_isMulticurve.2 (TorusSanity.isMulticurve_torusCurve h)

/-- The point `-1` of the circle is not the point `1`. -/
theorem neg_one_ne_one_circle : (-1 : Circle) ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at this

/-- **A double point.**  The union of the curves of slopes `(1, 0)` and `(0, 1)` of the torus,
which cross at one point, is not a simple diagram: it is connected, so it would be a single
simple closed curve, but a simple closed curve stays connected when a point is removed, and this
union without its double point falls into two pieces. -/
theorem not_isSimpleDiagram_torus_cross :
    ¬ IsSimpleDiagram ((𝓡 1).prod (𝓡 1)) (torusCurve 1 0 ∪ torusCurve 0 1) := by
  rw [isSimpleDiagram_iff_isMulticurve, TorusSanity.torusCurve_one_zero,
    TorusSanity.torusCurve_zero_one]
  rintro ⟨n, c, hc, hdis, hD⟩
  have hconn : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hA : IsPreconnected {x : Circle × Circle | x.2 = 1} := by
    have e : {x : Circle × Circle | x.2 = 1} = range fun z : Circle => (z, (1 : Circle)) := by
      ext x
      constructor
      · intro hx
        exact ⟨x.1, Prod.ext rfl hx.symm⟩
      · rintro ⟨z, rfl⟩
        rfl
    rw [e]
    exact isPreconnected_range (by fun_prop)
  have hB : IsPreconnected {x : Circle × Circle | x.1 = 1} := by
    have e : {x : Circle × Circle | x.1 = 1} = range fun z : Circle => ((1 : Circle), z) := by
      ext x
      constructor
      · intro hx
        exact ⟨x.2, Prod.ext hx.symm rfl⟩
      · rintro ⟨z, rfl⟩
        rfl
    rw [e]
    exact isPreconnected_range (by fun_prop)
  have hpre : IsPreconnected ({x : Circle × Circle | x.2 = 1} ∪ {x | x.1 = 1}) :=
    IsPreconnected.union (1, 1) rfl rfl hA hB
  have hpt : ((1 : Circle), (1 : Circle)) ∈ ⋃ i, c i := hD ▸ Or.inl rfl
  obtain ⟨i, hi⟩ := mem_iUnion.1 hpt
  have hci : c i = {x : Circle × Circle | x.2 = 1} ∪ {x | x.1 = 1} := by
    have h1 := Surface.connectedComponentIn_iUnion_of_mem
      (fun j => (hc j).1.isConnected.isPreconnected) (fun j => (hc j).1.isCompact.isClosed)
      hdis hi
    rw [← hD, hpre.connectedComponentIn (Or.inl rfl)] at h1
    exact h1.symm
  have hcut := ((hc i).1.isConnected_diff_singleton hi).isPreconnected
  rw [hci] at hcut
  have hcov : ({x : Circle × Circle | x.2 = 1} ∪ {x | x.1 = 1}) \ {((1 : Circle), (1 : Circle))} ⊆
      {x | x.1 ≠ 1} ∪ {x | x.2 ≠ 1} := by
    intro x hx
    by_contra hcon
    rw [mem_union, not_or] at hcon
    exact hx.2 (Prod.ext (not_not.1 hcon.1) (not_not.1 hcon.2))
  have hm1 : ((-1 : Circle), (1 : Circle)) ≠ (1, 1) := fun h =>
    neg_one_ne_one_circle (congrArg Prod.fst h)
  have hm2 : ((1 : Circle), (-1 : Circle)) ≠ (1, 1) := fun h =>
    neg_one_ne_one_circle (congrArg Prod.snd h)
  obtain ⟨x, ⟨hx, -⟩, hx1, hx2⟩ := hcut {x | x.1 ≠ 1} {x | x.2 ≠ 1}
    (isOpen_ne_fun continuous_fst continuous_const)
    (isOpen_ne_fun continuous_snd continuous_const) hcov
    ⟨(-1, 1), ⟨Or.inl rfl, hm1⟩, neg_one_ne_one_circle⟩
    ⟨(1, -1), ⟨Or.inr rfl, hm2⟩, neg_one_ne_one_circle⟩
  rcases hx with h | h
  · exact hx2 h
  · exact hx1 h

/-- **A closed curve.**  A framed link of the thickened torus that stands vertically over the
curve of a coprime slope `(p, q)`, its points being those over the curve at the heights between
`a` and `b`, is a stated simple diagram of Müller's basis, for every orientation of the torus:
the curve is a simple closed curve that bounds no disc, and there are no ends and no states. -/
theorem isMullerDiagram_torusCurve {p q : ℤ} (h : IsCoprime p q) {a b : ℝ} (hab : a ≤ b)
    {T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hT : T.1.1 = torusCurve p q ×ˢ Icc a b) (hends : ∀ l, T.1.2 l = ∅) :
    T.IsMullerDiagram o := by
  have hbd : ((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  have hfst : Prod.fst '' T.1.1 = torusCurve p q := by
    rw [hT]
    exact fst_image_prod _ (nonempty_Icc.2 hab)
  refine ⟨?_, fun z => ?_, ?_,
    fun x _ l p hp _ => ?_, fun ψ _ => ⟨1, fun x _ l p hp _ => ?_⟩⟩
  · rw [hfst]
    exact isSimpleDiagram_torusCurve h
  · rw [hT]
    by_cases hz : z ∈ torusCurve p q
    · have hI : {t : ℝ | (z, t) ∈ torusCurve p q ×ˢ Icc a b} = Icc a b := by
        ext t
        simp [hz]
      rw [hI]
      exact ordConnected_Icc
    · have hI : {t : ℝ | (z, t) ∈ torusCurve p q ×ˢ Icc a b} = ∅ := by
        ext t
        simp [hz]
      rw [hI]
      exact ordConnected_empty
  · rintro p - q - ⟨ψ, hψ, x, -, y, -, hx, -, -, -, -⟩
    have h0 := (hψ.2.2.2 x).2 hx
    rw [hbd] at h0
    exact absurd h0 (notMem_empty _)
  · rw [hends l] at hp
    exact absurd hp (notMem_empty _)
  · rw [hends l] at hp
    exact absurd hp (notMem_empty _)

/-- For all coprime integers `p` and `q` and all heights `a < b` there is a framed link of the
thickened torus whose points are those over the curve of slope `(p, q)` at the heights between
`a` and `b`; it is a stated simple diagram of Müller's basis, and its class is an element of
Müller's basis of the skein algebra of the torus. -/
theorem exists_mem_mullerBasis_torusCurve (R : Type*) [CommRing R] (r : Rˣ) {p q : ℤ}
    (h : IsCoprime p q) {a b : ℝ} (hab : a < b) :
    ∃ T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      T.1.1 = torusCurve p q ×ˢ Icc a b ∧ T.IsMullerDiagram o ∧
        ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) ∈
          ReducedStatedSkein.mullerBasis o R r := by
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_torusCurve_prod_Icc h hab
  have hM := isMullerDiagram_torusCurve o h hab.le
    (T := linkTangle (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) ℤˣ hβ) hset.symm
    (fun _ => rfl)
  exact ⟨_, hset.symm, hM, _, hM, rfl⟩

/-- **A crossing.**  A stated tangle of the thickened torus whose points are those over the
curve of slope `(1, 0)` at the heights between `0` and `1` and those over the curve of slope
`(0, 1)` at the heights between `2` and `3` is not a stated simple diagram of Müller's basis:
the two curves cross at the point `(1, 1)`, over which the tangle has points at the heights
`1` and `2` and none between them, so the projection has a double point. -/
theorem not_isMullerDiagram_torus_crossing
    {T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hT : T.1.1 = torusCurve 1 0 ×ˢ Icc (0 : ℝ) 1 ∪ torusCurve 0 1 ×ˢ Icc (2 : ℝ) 3) :
    ¬ T.IsMullerDiagram o := by
  rintro ⟨-, hv, -⟩
  have h1 : ((1 : Circle), (1 : Circle)) ∈ torusCurve 1 0 := ⟨1, by simp⟩
  have h2 : ((1 : Circle), (1 : Circle)) ∈ torusCurve 0 1 := ⟨1, by simp⟩
  have hmem := (hv (1, 1)).out (x := 1) (y := 2)
    (show (((1 : Circle), (1 : Circle)), (1 : ℝ)) ∈ T.1.1 by
      rw [hT]
      exact Or.inl ⟨h1, by norm_num⟩)
    (show (((1 : Circle), (1 : Circle)), (2 : ℝ)) ∈ T.1.1 by
      rw [hT]
      exact Or.inr ⟨h2, by norm_num⟩)
    (show (3 / 2 : ℝ) ∈ Icc (1 : ℝ) 2 by norm_num)
  have hmem' : (((1 : Circle), (1 : Circle)), (3 / 2 : ℝ)) ∈ T.1.1 := hmem
  rw [hT] at hmem'
  rcases hmem' with hm | hm
  · have := hm.2.2
    norm_num at this
  · have := hm.2.1
    norm_num at this

/-- Such a tangle with a crossing exists: the curve of slope `(1, 0)` at the heights between
`0` and `1` below the curve of slope `(0, 1)` at the heights between `2` and `3` is a framed
link of the thickened torus, and it is not a stated simple diagram of Müller's basis. -/
theorem exists_not_isMullerDiagram_torus_crossing :
    ∃ T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      T.1.1 = torusCurve 1 0 ×ˢ Icc (0 : ℝ) 1 ∪ torusCurve 0 1 ×ˢ Icc (2 : ℝ) 3 ∧
        ¬ T.IsMullerDiagram o := by
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_torusCurve_prod_Icc
    (n := 2) ![((1 : ℤ), (0 : ℤ)), (0, 1)] (a := ![0, 2]) (b := ![1, 3])
    (by
      intro i
      fin_cases i
      · exact isCoprime_one_left
      · exact isCoprime_one_right)
    (by
      intro i
      fin_cases i <;> norm_num)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hT : (linkTangle (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) ℤˣ hβ).1.1 =
      torusCurve 1 0 ×ˢ Icc (0 : ℝ) 1 ∪ torusCurve 0 1 ×ˢ Icc (2 : ℝ) 3 := by
    change bandSet β = _
    rw [← hset]
    ext x
    simp [Fin.exists_fin_two]
  exact ⟨_, hT, not_isMullerDiagram_torus_crossing o hT⟩

end Torus

/-! ### The arc around a boundary puncture -/

section Puncture

/-- The arc around the origin of the half-plane without the origin is positively ordered, for
all states: its two ends lie on the two different boundary edges. -/
theorem isPositivelyOrdered_cornerTangle (μ ν : ℤˣ) :
    (cornerTangle μ ν).IsPositivelyOrdered
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  rintro p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
  have hxb : x = bd (x.val 1) := ext_val (by simp [bd, hx]) (by simp [bd])
  have hyb : y = bd (y.val 1) := ext_val (by simp [bd, hy]) (by simp [bd])
  have hpos := val_one_mul_pos hψ.1.continuous hψ.2.2.2 (x.val 1) (y.val 1)
  rw [← hxb, ← hyb, hpx, hqy] at hpos
  have hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0 := by
    rw [← hpx]
    exact (PuncturedHalfPlane.mem_boundary_iff _).1 ((hψ.2.2.2 x).2 hx)
  have hq0 : (q.1 : EuclideanHalfSpace 2).val 0 = 0 := by
    rw [← hqy]
    exact (PuncturedHalfPlane.mem_boundary_iff _).1 ((hψ.2.2.2 y).2 hy)
  have h2 := fst_eq_of_mem_cornerTangle μ ν hp hq hp0 hq0 hpos
  rw [← hpx, ← hqy] at h2
  rw [hψ.2.2.1 hxD hyD h2] at hyx
  exact absurd hyx (lt_irrefl _)

/-- The arc of parabola around the origin is a corner arc at the puncture of the half-plane
without the origin. -/
theorem isCornerCurveAt_incl :
    IsCornerCurveAt (𝓡∂ 2) incl (incl '' cornerCurve) := by
  refine ⟨incl, isCornerChart_of_isOrientedCorner _ ReducedStatedSanity.isOrientedCorner_incl,
    ?_, rfl⟩
  have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc :=
    nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hy0
  exact mem_image_of_mem incl ⟨hy, hy0⟩

/-- **Trivial arcs and corner arcs depend on the surface.**  In the half-plane the arc of
parabola `4 x₀ = 1 - x₁²` around the origin is a trivial arc.  In the half-plane without the
origin the same arc is not a trivial arc: its two ends lie on the two different half-lines of
the boundary, and it cuts off a neighbourhood of the puncture. -/
theorem isTrivialArc_cornerCurve_and_not :
    IsTrivialArc (𝓡∂ 2) cornerCurve ∧ ¬ IsTrivialArc (𝓡∂ 2) (incl '' cornerCurve) := by
  constructor
  · have hid : stretch 1 0 = id := by
      funext x
      apply Subtype.ext
      ext i
      fin_cases i
      · exact stretch_val_zero 1 0 x
      · have h := stretch_val_one 1 0 x
        simpa using h
    have h := isTrivialArc_of_isOrientedHalfDisc halfPlaneOrientation
      (isOrientedHalfDisc_stretch one_pos 0)
    rwa [hid, image_id] at h
  · rintro ⟨ψ, hψ, -, hbd, h⟩
    exact image_ne_image_of_boundary_iff hψ hbd h

/-- **Simple diagrams depend on the surface.**  In the half-plane the arc of parabola
`4 x₀ = 1 - x₁²` around the origin is not a simple diagram, because it cuts off a half-disc; in
the half-plane without the origin the same arc is a simple diagram. -/
theorem isSimpleDiagram_image_cornerCurve :
    ¬ IsSimpleDiagram (𝓡∂ 2) cornerCurve ∧ IsSimpleDiagram (𝓡∂ 2) (incl '' cornerCurve) :=
  ⟨not_isSimpleDiagram_of_isTrivialArc CornerProjection.isPreconnected_cornerCurve
      isTrivialArc_cornerCurve_and_not.1,
    isSimpleDiagram_of_isPreconnected isPreconnected_image_cornerCurve
      exists_isRelMulticurve_image_cornerCurve isTrivialArc_cornerCurve_and_not.2⟩

/-- **A corner arc with the state `-`.**  The arc around the puncture of the half-plane without
the origin, with one and the same state at its two ends, is a stated simple diagram of Müller's
basis, also when this state is `-`: it is a corner arc, and a corner arc need not have the state
`+`. -/
theorem isMullerDiagram_cornerTangle (ε : ℤˣ) :
    (cornerTangle ε ε).IsMullerDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  refine ⟨?_, ordConnected_cornerTangle ε ε, isPositivelyOrdered_cornerTangle ε ε,
    fun x hx l p hp hpx => ?_,
    fun ψ _ => ⟨ε, fun x _ l p hp _ => eq_of_mem_cornerTangle_ends ε hp⟩⟩
  · rw [fst_image_cornerTangle]
    exact isSimpleDiagram_image_cornerCurve.2
  · rw [fst_image_cornerTangle] at hx hpx
    by_cases hx' : x ∈ incl '' cornerCurve
    · rw [isPreconnected_image_cornerCurve.connectedComponentIn hx'] at hx
      exact absurd ⟨incl, isCornerCurveAt_incl⟩ hx
    · rw [connectedComponentIn_eq_empty hx'] at hpx
      exact absurd hpx (notMem_empty _)

/-- The arc around the puncture with two different states at its ends is not a stated simple
diagram of Müller's basis; in particular the bad arc, with the states `-` and `+`, is not one. -/
theorem not_isMullerDiagram_cornerTangle_of_ne {μ ν : ℤˣ} (hne : μ ≠ ν) :
    ¬ (cornerTangle μ ν).IsMullerDiagram
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  intro h
  have hD : ∀ b : ℝ, b ^ 2 = 1 → incl (bd b) ∈ connectedComponentIn
      (Prod.fst '' (cornerTangle μ ν).1.1) (incl (bd 1)) := by
    intro b hb
    rw [fst_image_cornerTangle, isPreconnected_image_cornerCurve.connectedComponentIn
      (incl_bd_mem_image_cornerCurve (by norm_num))]
    exact incl_bd_mem_image_cornerCurve hb
  exact hne (state_eq_of_isMullerDiagram _ h (low_mem_cornerTangle_ends μ ν)
    (high_mem_cornerTangle_ends μ ν) (hD (-1) (by norm_num)) (hD 1 (by norm_num)))

/-- The classes of the corner arc around the puncture of the half-plane without the origin,
with the state `+` at both ends and with the state `-` at both ends, are elements of Müller's
basis. -/
theorem mk_cornerTangle_mem_mullerBasis (R : Type*) [CommRing R] (r : Rˣ) (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle ε ε)) ∈
      ReducedStatedSkein.mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R
        r :=
  ⟨_, isMullerDiagram_cornerTangle ε, rfl⟩

/-- **The sign at a boundary puncture tells elements of the basis apart.**  Let `3 = 0` in the
non-trivial ring `R` and let `r² = -1`.  In the reduced stated skein algebra of the half-plane
without the origin, the two elements of Müller's basis given by the corner arc around the
puncture, with the state `+` at both ends and with the state `-` at both ends, are different:
a linear form that vanishes on the ideal of bad arcs has the values `2` and `-2` on them. -/
theorem mk_cornerTangle_one_ne_mk_cornerTangle_neg_one {R : Type*} [CommRing R] [Nontrivial R]
    {r : Rˣ} (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle 1 1)) ≠
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R
        r (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle (-1) (-1))) := by
  intro h
  rw [ReducedStatedSanity.ofStatedSkein_eq_iff] at h
  have h1 := edgeWeight_eq_zero_of_mem_badArcIdeal h3 hr h
  rw [map_sub, edgeWeight_neg_one_mk_cornerTangle, edgeWeight_neg_one_mk_cornerTangle] at h1
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1
  exact one_ne_zero (by linear_combination h1 - h3 : (1 : R) = 0)

/-- Under the same hypotheses, the element of Müller's basis given by the corner arc around the
puncture with the state `+` at both ends is not the unit, the class of the empty diagram: the
linear form has the value `2` on it and the value `1` on the unit. -/
theorem mk_cornerTangle_one_ne_one {R : Type*} [CommRing R] [Nontrivial R] {r : Rˣ}
    (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle 1 1)) ≠ 1 := by
  intro h
  rw [← map_one (ReducedStatedSkein.ofStatedSkein
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r),
    ReducedStatedSanity.ofStatedSkein_eq_iff] at h
  have h1 := edgeWeight_eq_zero_of_mem_badArcIdeal h3 hr h
  rw [map_sub, edgeWeight_neg_one_mk_cornerTangle, edgeWeight_one] at h1
  simp only [Units.val_one, Int.cast_one] at h1
  exact one_ne_zero (by linear_combination h1 : (1 : R) = 0)

/-- **Müller's basis of a surface with a boundary puncture, over the field with nine
elements** `𝔽₃[i]`, for its unit `i`.  On the half-plane without the origin, the corner arc
around the puncture with the state `+` at both ends and with the state `-` at both ends gives
two elements of Müller's basis; neither is zero, they are different, and the first is not the
unit.  So the sign `ε_p` at a boundary puncture, which may be `-`, is part of the element. -/
theorem mullerBasis_puncturedHalfPlane_F9 :
    (∀ ε : ℤˣ,
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle ε ε)) ∈
        ReducedStatedSkein.mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle ε ε)) ≠ 0) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle 1 1)) ≠
        ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle (-1) (-1))) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle 1 1)) ≠ 1 :=
  ⟨fun ε => ⟨mk_cornerTangle_mem_mullerBasis F9 F9.i ε,
      ReducedStatedSanity.ofStatedSkein_mk_cornerTangle_same_ne_zero F9.three_eq_zero F9.i_sq
        ε⟩,
    mk_cornerTangle_one_ne_mk_cornerTangle_neg_one F9.three_eq_zero F9.i_sq,
    mk_cornerTangle_one_ne_one F9.three_eq_zero F9.i_sq⟩

/-! ### Two parallel arcs around a boundary puncture -/

/-- In the half-plane without the origin a boundary point comes before another one only if
both lie on the same half-line of the boundary and the first lies above the second: both
boundary edges run in the direction of decreasing `x₁`, one towards the puncture and the other
away from it. -/
theorem boundaryPrecedes_punctured {v w : puncturedHalfPlane}
    (h : BoundaryPrecedes (halfPlaneOrientation.restrictOpens puncturedHalfPlane) v w) :
    (v : EuclideanHalfSpace 2).val 0 = 0 ∧ (w : EuclideanHalfSpace 2).val 0 = 0 ∧
      0 < (v : EuclideanHalfSpace 2).val 1 * (w : EuclideanHalfSpace 2).val 1 ∧
      (w : EuclideanHalfSpace 2).val 1 < (v : EuclideanHalfSpace 2).val 1 := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, hyx, rfl, rfl⟩ := h
  have hxb : x = bd (x.val 1) := ext_val (by simp [bd, hx]) (by simp [bd])
  have hyb : y = bd (y.val 1) := ext_val (by simp [bd, hy]) (by simp [bd])
  have hpos := val_one_mul_pos hψ.1.continuous hψ.2.2.2 (x.val 1) (y.val 1)
  rw [← hxb, ← hyb] at hpos
  exact ⟨(PuncturedHalfPlane.mem_boundary_iff _).1 ((hψ.2.2.2 x).2 hx),
    (PuncturedHalfPlane.mem_boundary_iff _).1 ((hψ.2.2.2 y).2 hy), hpos,
    val_one_lt_of_isOrientedHalfDisc hψ hx hy hyx⟩

/-- The two parallel arcs around the puncture are positively ordered, for all states: on the
boundary edge that arrives at the puncture the end of the outer arc comes first and is the
lower one, and on the edge that leaves the puncture the end of the inner arc comes first and is
the lower one. -/
theorem isPositivelyOrdered_cornerPair (μ ν : ℤˣ) :
    (cornerPair μ ν).IsPositivelyOrdered
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  intro p hp q hq hpq
  obtain ⟨hp0, hq0, hpos, hlt⟩ := boundaryPrecedes_punctured hpq
  exact snd_lt_snd_of_mem_cornerPair μ ν hp hq hp0 hq0 hpos hlt

/-- The inner arc, the arc of parabola `4 x₀ = 1 - x₁²`, is a corner arc at the puncture. -/
theorem isCornerCurveAt_incl_inner :
    IsCornerCurveAt (𝓡∂ 2) incl (curve '' Icc (0 : ℝ) 1) := by
  rw [← image_cornerCurve_eq]
  exact isCornerCurveAt_incl

/-- The outer arc, the arc of parabola `8 x₀ = 4 - x₁²`, is a corner arc at the same puncture:
it is the image of the standard curve under the chart `x ↦ 2 x` at the puncture. -/
theorem isCornerCurveAt_incl_outer :
    IsCornerCurveAt (𝓡∂ 2) incl (outerCurve '' Icc (0 : ℝ) 1) := by
  refine ⟨incl ∘ dil, isCornerChart_of_isOrientedCorner _ isOrientedCorner_incl_comp_dil, ?_,
    image_cornerCurve_dil⟩
  have h0 : dil ⁻¹' standardHalfDisc ∈ 𝓝 (0 : EuclideanHalfSpace 2) :=
    dil.continuous.continuousAt.preimage_mem_nhds (by
      rw [dil_zero]
      exact standardHalfDisc_mem_nhds_zero)
  have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), dil y ∈ standardHalfDisc :=
    nhdsWithin_le_nhds h0
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hy0
  exact mem_image_of_mem incl ⟨hy, dil_ne_zero hy0⟩

/-- A component of the projection of the two parallel arcs is the inner arc, the outer arc or
empty. -/
theorem connectedComponentIn_cornerPair {L : Type*} (μ ν : L) (x : puncturedHalfPlane) :
    connectedComponentIn (Prod.fst '' (cornerPair μ ν).1.1) x = curve '' Icc (0 : ℝ) 1 ∨
      connectedComponentIn (Prod.fst '' (cornerPair μ ν).1.1) x = outerCurve '' Icc (0 : ℝ) 1 ∨
      connectedComponentIn (Prod.fst '' (cornerPair μ ν).1.1) x = ∅ := by
  rw [fst_image_cornerPair]
  by_cases hx : x ∈ curve '' Icc (0 : ℝ) 1
  · exact Or.inl (connectedComponentIn_pair_inner hx)
  · by_cases hx' : x ∈ outerCurve '' Icc (0 : ℝ) 1
    · exact Or.inr (Or.inl (connectedComponentIn_pair_outer hx'))
    · exact Or.inr (Or.inr (connectedComponentIn_eq_empty fun h => h.elim hx hx'))

/-- **Parallel components.**  The projection of the two parallel arcs around the puncture of
the half-plane without the origin is a simple diagram with two components, whatever the
states. -/
theorem isSimpleDiagram_cornerPair {L : Type*} (μ ν : L) :
    IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' (cornerPair μ ν).1.1) := by
  refine isSimpleDiagram_iff_exists.2 ⟨?_, fun x => ?_⟩
  · rw [fst_image_cornerPair]
    exact exists_isRelMulticurve_pair
  · rintro ⟨ψ, hψ, hinj, hbd, h⟩
    rcases connectedComponentIn_cornerPair μ ν x with hc | hc | hc <;> rw [hc] at h
    · exact image_ne_innerArc hψ hbd _ h
    · exact image_ne_outerArc hψ hbd _ h
    · exact not_isTrivialArc_empty ⟨ψ, hψ, hinj, hbd, h⟩

/-- **Two parallel corner arcs with one state.**  The two parallel arcs around the puncture of
the half-plane without the origin, all four ends having one and the same state, `+` or `-`,
form a stated simple diagram of Müller's basis. -/
theorem isMullerDiagram_cornerPair (ε : ℤˣ) :
    (cornerPair ε ε).IsMullerDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  refine ⟨isSimpleDiagram_cornerPair ε ε, ordConnected_cornerPair ε ε,
    isPositivelyOrdered_cornerPair ε ε, fun x hx l p hp hpx => ?_,
    fun ψ _ => ⟨ε, fun x _ l p hp _ => eq_of_mem_cornerPair_ends ε hp⟩⟩
  · rcases connectedComponentIn_cornerPair ε ε x with hc | hc | hc <;> rw [hc] at hx hpx
    · exact absurd ⟨incl, isCornerCurveAt_incl_inner⟩ hx
    · exact absurd ⟨incl, isCornerCurveAt_incl_outer⟩ hx
    · exact absurd hpx (notMem_empty _)

/-- **One sign for each puncture.**  The two parallel arcs around the puncture, the inner one
with the state `μ` at both ends and the outer one with the state `ν` at both ends, do not form
a stated simple diagram of Müller's basis when `μ ≠ ν`: both are corner arcs at the same
puncture, so they must have the same state.  In particular the states `+ +` on one arc and
`- -` on the other are excluded, although each arc alone, with either of these states, is a
diagram of the basis. -/
theorem not_isMullerDiagram_cornerPair_of_ne {μ ν : ℤˣ} (hne : μ ≠ ν) :
    ¬ (cornerPair μ ν).IsMullerDiagram
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  intro h
  have hin : curve 0 ∈ curve '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  have hout : outerCurve 0 ∈ outerCurve '' Icc (0 : ℝ) 1 :=
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  have hci : connectedComponentIn (Prod.fst '' (cornerPair μ ν).1.1) (curve 0) =
      curve '' Icc (0 : ℝ) 1 := by
    rw [fst_image_cornerPair, connectedComponentIn_pair_inner hin]
  have hco : connectedComponentIn (Prod.fst '' (cornerPair μ ν).1.1) (outerCurve 0) =
      outerCurve '' Icc (0 : ℝ) 1 := by
    rw [fst_image_cornerPair, connectedComponentIn_pair_outer hout]
  refine hne (state_eq_of_isCornerCurveAt _ h
    (isCornerChart_of_isOrientedCorner _ ReducedStatedSanity.isOrientedCorner_incl)
    (x := curve 0) (x' := outerCurve 0) ?_ ?_ (inner_mem_cornerPair_ends μ ν)
    (outer_mem_cornerPair_ends μ ν) ?_ ?_)
  · rw [hci]
    exact isCornerCurveAt_incl_inner
  · rw [hco]
    exact isCornerCurveAt_incl_outer
  · rw [hci]
    exact hin
  · rw [hco]
    exact hout

/-- The two parallel arcs with the states `+ +` on the inner arc and `- -` on the outer arc,
and with the states `- -` on the inner arc and `+ +` on the outer arc, are not stated simple
diagrams of Müller's basis. -/
theorem not_isMullerDiagram_cornerPair_one_neg :
    ¬ (cornerPair (1 : ℤˣ) (-1)).IsMullerDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ∧
      ¬ (cornerPair (-1 : ℤˣ) 1).IsMullerDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  ⟨not_isMullerDiagram_cornerPair_of_ne (by decide),
    not_isMullerDiagram_cornerPair_of_ne (by decide)⟩

/-- The classes of the two parallel corner arcs around the puncture, with the state `+` at all
four ends and with the state `-` at all four ends, are elements of Müller's basis. -/
theorem mk_cornerPair_mem_mullerBasis (R : Type*) [CommRing R] (r : Rˣ) (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerPair ε ε)) ∈
      ReducedStatedSkein.mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R
        r :=
  ⟨_, isMullerDiagram_cornerPair ε, rfl⟩

end Puncture

/-! ### Corner arcs at two different punctures -/

section TwoPunctures

open Skein.TwoPunctures Skein.HalfPlaneOpens

/-- In the half-plane without the line `x₁ = 0` and the points `(0, 2)`, `(0, -2)`, the image
of the standard curve under the chart at the puncture `(0, a)` is a corner arc at this
puncture. -/
theorem isCornerCurveAt_chart {a : ℝ} (ha : a = 2 ∨ a = -2) :
    IsCornerCurveAt (𝓡∂ 2) (chart a) (arcCurve a '' Icc (0 : ℝ) 1) := by
  refine ⟨chart a, isCornerChart_of_isOrientedCorner _ (isOrientedCorner_chart ha), ?_,
    image_cornerCurve_chart a⟩
  have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc :=
    nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hy0
  exact mem_image_of_mem (chart a) ⟨hy, hy0⟩

/-- In the surface with the two boundary punctures `(0, 2)` and `(0, -2)` the corner arc at a
puncture is not a trivial arc: it joins the two boundary edges that end at the puncture. -/
theorem not_isTrivialArc_arc {a : ℝ} (ha : a = 2 ∨ a = -2) :
    ¬ IsTrivialArc (𝓡∂ 2) (arcCurve a '' Icc (0 : ℝ) 1) := by
  rintro ⟨ψ, hψ, -, hbd, h⟩
  exact image_ne_arc ha hψ hbd _ h

/-- **The puncture of a corner arc.**  The corner arc at the puncture `(0, 2)` is not a corner
arc at the puncture `(0, -2)`, and the corner arc at `(0, -2)` is not a corner arc at
`(0, 2)`. -/
theorem not_isCornerCurveAt_chart_of_ne :
    ¬ IsCornerCurveAt (𝓡∂ 2) (chart (-2)) (arcCurve 2 '' Icc (0 : ℝ) 1) ∧
      ¬ IsCornerCurveAt (𝓡∂ 2) (chart 2) (arcCurve (-2) '' Icc (0 : ℝ) 1) := by
  have h2 : (2 : ℝ) = 2 ∨ (2 : ℝ) = -2 := Or.inl rfl
  have hm2 : (-2 : ℝ) = 2 ∨ (-2 : ℝ) = -2 := Or.inr rfl
  have h10 : pt 1 0 zero_le_one ≠ 0 := ne_zero_of_val (Or.inl (by simp))
  constructor
  · rintro ⟨ψ', hψ', hev, himg⟩
    have hc := (isCornerChart_of_isOrientedCorner _ (isOrientedCorner_chart hm2)).1
    have h := mul_val_one_pos_of_eventually hc hψ'.1 hev h2 himg _ h10
    have h' := mul_chart_val_one_pos hm2 h10
    linarith
  · rintro ⟨ψ', hψ', hev, himg⟩
    have hc := (isCornerChart_of_isOrientedCorner _ (isOrientedCorner_chart h2)).1
    have h := mul_val_one_pos_of_eventually hc hψ'.1 hev hm2 himg _ h10
    have h' := mul_chart_val_one_pos h2 h10
    linarith

/-- The corner arcs at the two punctures are positively ordered, for all states: their four
ends lie on four different boundary edges, and on each edge there is nothing to compare. -/
theorem isPositivelyOrdered_twoCorners (μ ν : ℤˣ) :
    (twoCorners μ ν).IsPositivelyOrdered (halfPlaneOrientation.restrictOpens surface) := by
  rintro p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
  have hxb : x = bd (x.val 1) := ext_val (by simp [bd, hx]) (by simp [bd])
  have hyb : y = bd (y.val 1) := ext_val (by simp [bd, hy]) (by simp [bd])
  have hside : ∀ c : ℝ, c = 0 ∨ c = 2 ∨ c = -2 →
      0 < ((p.1 : EuclideanHalfSpace 2).val 1 - c) *
        ((q.1 : EuclideanHalfSpace 2).val 1 - c) := by
    intro c hc
    have h := sub_mul_sub_pos hψ.1.continuous hψ.2.2.2 hc (x.val 1) (y.val 1)
    rwa [← hxb, ← hyb, hpx, hqy] at h
  have hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0 := by
    rw [← hpx]
    exact (mem_boundary_opens_iff _).1 ((hψ.2.2.2 x).2 hx)
  have hq0 : (q.1 : EuclideanHalfSpace 2).val 0 = 0 := by
    rw [← hqy]
    exact (mem_boundary_opens_iff _).1 ((hψ.2.2.2 y).2 hy)
  have h2 := fst_eq_of_mem_twoCorners μ ν hp hq hp0 hq0 hside
  rw [← hpx, ← hqy] at h2
  rw [hψ.2.2.1 hxD hyD h2] at hyx
  exact absurd hyx (lt_irrefl _)

/-- A component of the projection of the two corner arcs is the arc at `(0, 2)`, the arc at
`(0, -2)` or empty. -/
theorem connectedComponentIn_twoCorners {L : Type*} (μ ν : L) (x : surface) :
    connectedComponentIn (Prod.fst '' (twoCorners μ ν).1.1) x = arcCurve 2 '' Icc (0 : ℝ) 1 ∨
      connectedComponentIn (Prod.fst '' (twoCorners μ ν).1.1) x =
        arcCurve (-2) '' Icc (0 : ℝ) 1 ∨
      connectedComponentIn (Prod.fst '' (twoCorners μ ν).1.1) x = ∅ := by
  rw [fst_image_twoCorners]
  by_cases hx : x ∈ arcCurve 2 '' Icc (0 : ℝ) 1
  · exact Or.inl (connectedComponentIn_first hx)
  · by_cases hx' : x ∈ arcCurve (-2) '' Icc (0 : ℝ) 1
    · exact Or.inr (Or.inl (connectedComponentIn_second hx'))
    · exact Or.inr (Or.inr (connectedComponentIn_eq_empty fun h => h.elim hx hx'))

/-- The projection of the corner arcs at the two punctures `(0, 2)` and `(0, -2)` is a simple
diagram with two components, whatever the states. -/
theorem isSimpleDiagram_twoCorners {L : Type*} (μ ν : L) :
    IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' (twoCorners μ ν).1.1) := by
  refine isSimpleDiagram_iff_exists.2 ⟨?_, fun x => ?_⟩
  · rw [fst_image_twoCorners]
    exact exists_isRelMulticurve_arcs
  · rintro ⟨ψ', hψ', hinj, hbd, h⟩
    rcases connectedComponentIn_twoCorners μ ν x with hc | hc | hc <;> rw [hc] at h
    · exact image_ne_arc (Or.inl rfl) hψ' hbd _ h
    · exact image_ne_arc (Or.inr rfl) hψ' hbd _ h
    · exact not_isTrivialArc_empty ⟨ψ', hψ', hinj, hbd, h⟩

/-- **A sign for each puncture.**  On the surface with two boundary punctures `(0, 2)` and
`(0, -2)`, the corner arc at the first puncture with the state `μ` at both ends, together with
the corner arc at the second puncture with the state `ν` at both ends, is a stated simple
diagram of Müller's basis for all states `μ` and `ν`: the two punctures may have different
signs, for instance `+ +` at one and `- -` at the other. -/
theorem isMullerDiagram_twoCorners (μ ν : ℤˣ) :
    (twoCorners μ ν).IsMullerDiagram (halfPlaneOrientation.restrictOpens surface) := by
  have h2 : (2 : ℝ) = 2 ∨ (2 : ℝ) = -2 := Or.inl rfl
  have hm2 : (-2 : ℝ) = 2 ∨ (-2 : ℝ) = -2 := Or.inr rfl
  have h10 : pt 1 0 zero_le_one ≠ 0 := ne_zero_of_val (Or.inl (by simp))
  refine ⟨isSimpleDiagram_twoCorners μ ν, ordConnected_twoCorners μ ν,
    isPositivelyOrdered_twoCorners μ ν, fun x hx l p hp hpx => ?_, fun ψ hψ => ?_⟩
  · rcases connectedComponentIn_twoCorners μ ν x with hc | hc | hc <;> rw [hc] at hx hpx
    · exact absurd ⟨chart 2, isCornerCurveAt_chart h2⟩ hx
    · exact absurd ⟨chart (-2), isCornerCurveAt_chart hm2⟩ hx
    · exact absurd hpx (notMem_empty _)
  · have hcψ : ContinuousOn ψ {0}ᶜ := hψ.1
    by_cases hside : ∀ x ≠ 0, 0 < (ψ x : EuclideanHalfSpace 2).val 1
    · refine ⟨μ, fun x hx l p hp hpx => ?_⟩
      obtain ⟨ψ', hψ', hev, himg⟩ := hx
      rcases connectedComponentIn_twoCorners μ ν x with hc | hc | hc <;> rw [hc] at himg hpx
      · rcases cases_of_mem_twoCorners_ends μ ν hp with ⟨h, -⟩ | ⟨-, h⟩
        · exact h.symm
        · exact absurd h (disjoint_left.1 TwoPunctures.disjoint_arcs hpx)
      · have h := mul_val_one_pos_of_eventually hcψ hψ'.1 hev hm2 himg _ h10
        have h' := hside _ h10
        linarith
      · exact absurd hpx (notMem_empty _)
    · refine ⟨ν, fun x hx l p hp hpx => ?_⟩
      obtain ⟨ψ', hψ', hev, himg⟩ := hx
      rcases connectedComponentIn_twoCorners μ ν x with hc | hc | hc <;> rw [hc] at himg hpx
      · exfalso
        refine hside fun z hz => ?_
        have h := mul_val_one_pos_of_eventually hcψ hψ'.1 hev h2 himg z hz
        linarith
      · rcases cases_of_mem_twoCorners_ends μ ν hp with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd hpx (disjoint_left.1 TwoPunctures.disjoint_arcs h)
        · exact h.symm
      · exact absurd hpx (notMem_empty _)

/-- The corner arcs at the two punctures with the states `+ +` at one puncture and `- -` at
the other form a stated simple diagram of Müller's basis, and their class is an element of the
basis. -/
theorem mk_twoCorners_mem_mullerBasis (R : Type*) [CommRing R] (r : Rˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens surface) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens surface) R r
          (twoCorners (1 : ℤˣ) (-1))) ∈
      ReducedStatedSkein.mullerBasis (halfPlaneOrientation.restrictOpens surface) R r :=
  ⟨_, isMullerDiagram_twoCorners 1 (-1), rfl⟩

end TwoPunctures

/-! ### Surfaces without boundary -/

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (r : Rˣ)

/-- On a surface without boundary a stated tangle has no ends. -/
theorem ends_eq_empty_of_boundaryless (T : StatedSurfaceTangle I S) (l : ℤˣ) : T.1.2 l = ∅ :=
  T.ends_eq_empty_of_isInteriorPoint (fun _ _ => BoundarylessManifold.isInteriorPoint) l

/-- **Surfaces without boundary.**  On a surface without boundary a stated tangle is a stated
simple diagram of Müller's basis exactly when its projection is a multicurve, a union of
finitely many pairwise disjoint simple closed curves none of which bounds a disc, over which it
stands vertically: there are no arcs, no ends and no states, and nothing to order. -/
theorem isMullerDiagram_iff_of_boundaryless {T : StatedSurfaceTangle I S} :
    T.IsMullerDiagram o ↔ Surface.IsMulticurve (Prod.fst '' T.1.1) ∧
      ∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected := by
  have hbd : I.boundary S = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · rintro ⟨hD, hv, -⟩
    exact ⟨isSimpleDiagram_iff_isMulticurve.1 hD, hv⟩
  · rintro ⟨hC, hv⟩
    refine ⟨isSimpleDiagram_iff_isMulticurve.2 hC,
      hv, ?_, fun x _ l p hp _ => ?_, fun ψ _ => ⟨1, fun x _ l p hp _ => ?_⟩⟩
    · rintro p - q - ⟨ψ, hψ, x, -, y, -, hx, -, -, -, -⟩
      have h0 := (hψ.2.2.2 x).2 hx
      rw [hbd] at h0
      exact absurd h0 (notMem_empty _)
    · rw [ends_eq_empty_of_boundaryless T l] at hp
      exact absurd hp (notMem_empty _)
    · rw [ends_eq_empty_of_boundaryless T l] at hp
      exact absurd hp (notMem_empty _)

/-- On a surface without boundary Müller's basis is the set of the classes of the stated tangles
that stand vertically over a multicurve: the classes of the simple closed diagrams without
trivial loops, the usual basis of the skein algebra of a surface without boundary. -/
theorem mem_mullerBasis_iff_of_boundaryless [FiniteDimensional ℝ E]
    {x : ReducedStatedSkein o R r} :
    x ∈ ReducedStatedSkein.mullerBasis o R r ↔
      ∃ T : StatedSurfaceTangle I S, Surface.IsMulticurve (Prod.fst '' T.1.1) ∧
        (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
        x = ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    have h := (isMullerDiagram_iff_of_boundaryless o).1 hT
    exact ⟨T, h.1, h.2, rfl⟩
  · rintro ⟨T, hC, hv, rfl⟩
    exact ⟨T, (isMullerDiagram_iff_of_boundaryless o).2 ⟨hC, hv⟩, rfl⟩

end Boundaryless

/-! ### Corner arcs and bad arcs of the reduced stated skein algebra -/

section CornerArc

open Skein.CornerProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **Corner arcs of the reduced stated skein algebra are corner arcs here.**  The projection
of a stated corner arc (`Skein.StatedTangle.IsCornerArc`), which is given by a smooth
orientation-preserving chart at a boundary puncture, is a corner arc at the puncture of a
topological chart. -/
theorem exists_isCornerCurveAt_of_isCornerArc [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} {μ ν : ℤˣ} (h : T.IsCornerArc o μ ν) :
    ∃ ψ, IsCornerChart I ψ ∧ IsCornerCurveAt I ψ (Prod.fst '' T.1.1) := by
  obtain ⟨ψ, f, hψ, -, hB, -⟩ := h
  have hc := isCornerChart_of_isOrientedCorner o hψ
  refine ⟨ψ, hc, ψ, hc, ?_, ?_⟩
  · have h1 : ∀ᶠ y in 𝓝[≠] (0 : EuclideanHalfSpace 2), y ∈ standardHalfDisc :=
      nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hy0
    exact mem_image_of_mem ψ ⟨hy, hy0⟩
  · rw [hB, fst_image_map_cornerArc]

/-- **A corner arc with two different states is excluded.**  A stated corner arc
(`Skein.StatedTangle.IsCornerArc`) whose two ends have different states is not a stated simple
diagram of Müller's basis, on any oriented surface. -/
theorem not_isMullerDiagram_of_isCornerArc {T : StatedSurfaceTangle I S} {μ ν : ℤˣ}
    (hne : μ ≠ ν) (h : T.IsCornerArc o μ ν) : ¬ T.IsMullerDiagram o := by
  intro hM
  obtain ⟨ψ, f, hψ, -, hB, hE⟩ := h
  have hp : (ψ (bd (-1)), f 0) ∈ T.1.2 μ := by
    rw [hE]
    exact Or.inl (Or.inr ⟨map_mem_image_cornerStart ψ f, rfl⟩)
  have hp' : (ψ (bd 1), f 1) ∈ T.1.2 ν := by
    rw [hE]
    exact Or.inr ⟨map_mem_image_cornerEnd ψ f, rfl⟩
  have hcomp : ∀ {b : ℝ}, b ^ 2 = 1 →
      ψ (bd b) ∈ connectedComponentIn (Prod.fst '' T.1.1) (ψ (bd (-1))) := by
    intro b hb
    rw [hB, fst_image_map_cornerArc,
      (isPreconnected_image_cornerCurve hψ.1.continuousOn).connectedComponentIn
        (mem_image_of_mem ψ (bd_mem_cornerCurve (by norm_num)))]
    exact mem_image_of_mem ψ (bd_mem_cornerCurve hb)
  exact hne (state_eq_of_isMullerDiagram o hM hp hp' (hcomp (by norm_num)) (hcomp (by norm_num)))

/-- **A bad arc is not a diagram of the basis.**  The stated corner arc with the states `-` and
`+` of an oriented surface, the standard picture of a bad arc (`Skein.StatedTangle.IsBadArc`),
is not a stated simple diagram of Müller's basis. -/
theorem not_isMullerDiagram_of_isBadArc {T : StatedSurfaceTangle I S}
    (h : T.IsCornerArc o (-1) 1) :
    ¬ T.IsMullerDiagram o :=
  not_isMullerDiagram_of_isCornerArc o (by decide) h

end CornerArc

/-! ### The end points of a stated simple diagram -/

section EndPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **The end points are determined by the diagram.**  The set of end points in the first
condition of a stated simple diagram is the set of the points of the diagram on the boundary of
the surface, so this condition rests on no choice: the diagram is a relative multicurve with
these end points. -/
theorem isRelMulticurve_inter_boundary_of_isMullerDiagram {T : StatedSurfaceTangle I S}
    (h : T.IsMullerDiagram o) :
    Surface.IsRelMulticurve I (Prod.fst '' T.1.1 ∩ I.boundary S) (Prod.fst '' T.1.1) :=
  h.1.1

end EndPoints

/-! ### Elements outside Müller's basis -/

section Augmentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (r : Rˣ)

/-- On a surface without boundary, when `r² + r⁻² = 1`, some homomorphism of algebras from the
reduced stated skein algebra to the ground ring is `1` on every element of Müller's basis. -/
theorem exists_algHom_eq_one_of_mem_mullerBasis
    (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) :
    ∃ f : ReducedStatedSkein o R r →ₐ[R] R,
      ∀ x ∈ ReducedStatedSkein.mullerBasis o R r, f x = 1 := by
  obtain ⟨f, hf⟩ := ReducedStatedSkein.exists_algHom_mk_eq_one o
    ModelWithCorners.Boundaryless.boundary_eq_empty r hr
  refine ⟨f, ?_⟩
  rintro x ⟨T, -, rfl⟩
  exact hf T

/-- On a surface without boundary, when `r² + r⁻² = 1`, a multiple `c • x` with `c ≠ 1` of an
element `x` of Müller's basis is not an element of the basis. -/
theorem smul_notMem_mullerBasis (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) {c : R}
    (hc : c ≠ 1) {x : ReducedStatedSkein o R r}
    (hx : x ∈ ReducedStatedSkein.mullerBasis o R r) :
    c • x ∉ ReducedStatedSkein.mullerBasis o R r := by
  obtain ⟨f, hf⟩ := exists_algHom_eq_one_of_mem_mullerBasis o r hr
  intro hcx
  have h1 := hf _ hcx
  rw [map_smul, hf x hx, smul_eq_mul, mul_one] at h1
  exact hc h1

/-- On a surface without boundary, when `r² + r⁻² = 1` and the ground ring is not zero, the sum
of two elements of Müller's basis is not an element of the basis. -/
theorem add_notMem_mullerBasis [Nontrivial R]
    (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) {x y : ReducedStatedSkein o R r}
    (hx : x ∈ ReducedStatedSkein.mullerBasis o R r)
    (hy : y ∈ ReducedStatedSkein.mullerBasis o R r) :
    x + y ∉ ReducedStatedSkein.mullerBasis o R r := by
  obtain ⟨f, hf⟩ := exists_algHom_eq_one_of_mem_mullerBasis o r hr
  intro hxy
  have h1 := hf _ hxy
  rw [map_add, hf x hx, hf y hy] at h1
  exact one_ne_zero (add_eq_right.1 h1)

/-- On a surface without boundary, when `r² + r⁻² = 1` and the ground ring is not zero, the zero
element is not an element of Müller's basis. -/
theorem zero_notMem_mullerBasis [Nontrivial R]
    (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) :
    (0 : ReducedStatedSkein o R r) ∉ ReducedStatedSkein.mullerBasis o R r := by
  obtain ⟨f, hf⟩ := exists_algHom_eq_one_of_mem_mullerBasis o r hr
  intro h0
  have h1 := hf _ h0
  rw [map_zero] at h1
  exact zero_ne_one h1

end Augmentation

/-- The reduced stated skein algebra of the complex plane over `ZMod 13`, at `r = 2`, where
`q = r² = 4` and `q + q⁻¹ = 1`, for any of the two orientations of the plane: the unit is an
element of Müller's basis, and the elements `0` and `1 + 1` are not. -/
theorem mullerBasis_plane (b : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    (1 : ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13) twoZMod13) ∈
        ReducedStatedSkein.mullerBasis (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
          twoZMod13 ∧
      (0 : ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13) twoZMod13) ∉
        ReducedStatedSkein.mullerBasis (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
          twoZMod13 ∧
      (1 + 1 : ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13) twoZMod13) ∉
        ReducedStatedSkein.mullerBasis (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
          twoZMod13 := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  exact ⟨one_mem_mullerBasis _ _ _, zero_notMem_mullerBasis _ _ twoZMod13_sq_add_inv,
    add_notMem_mullerBasis _ _ twoZMod13_sq_add_inv (one_mem_mullerBasis _ _ _)
      (one_mem_mullerBasis _ _ _)⟩

end Skein.MullerBasisSanity
