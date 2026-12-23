/-
The skein class of a `P`-link of a marked surface.
-/
import Canon.Skein.GeneralizedMarkedSurfacePLink
import Canon.Skein.Muller.QuantumBracelet

/-!
# The skein class of a `P`-link

Let `(Σ, P)` be a marked surface: the surface `Σ` carries an orientation, and `P` is a finite
set of points of its boundary, the marked points.  The skein module of the marked surface is
spanned by the classes of the tangles of the thickened surface `Σ × ℝ` whose ends lie over the
marked points.  A `P`-link `α : C → Σ` is lifted to such a tangle: a height is chosen at every
point of `C`, and the lifted curve is framed vertically.  Where several strands of `α` arrive at
one marked point, they are taken in clockwise order and their heights decrease.  The class of
this tangle, multiplied by the power of `q ^ (1 / 4)` whose exponent is the sum of the numbers
`k_p (k_p - 1)` over the marked points `p`, with `k_p` the number of ends of `α` at `p`, is the
skein class `[α]` of the `P`-link (Lê).

The tangles of the skein module meet the boundary of the thickened surface in their ends only.
A `P`-link that runs along the boundary of the surface, such as a boundary edge of a
triangulation, is therefore pushed off the boundary by a `P`-isotopy before it is lifted.

## Main definitions

* `Skein.PointedSurface.IsSkeinClass.endCount J α p`: the number `k_p` of ends of `α`
  at the point `p`.
* `Skein.PointedSurface.IsSkeinClass.IsClockwiseOf S α c c'`: of the strands of `α`
  at two points `c` and `c'` of `C` with one image, the strand at `c` lies clockwise of the
  strand at `c'`.
* `Skein.PointedSurface.IsSkeinClass.IsLift S J α T η r`: the tangle `T` is the lift
  of `α` at the heights `η`, as the vertical band of half-width `r`, and its ends at a marked
  point descend in clockwise order.
* `Skein.PointedSurface.IsSkeinClass.IsPushOff S J α β`: the map `β` is `α` pushed off
  the boundary of the surface: `α` itself if it meets the boundary in its ends only, and the end
  of a `P`-isotopy from `α` that leaves the boundary at once if not.
* `Skein.PointedSurface.IsSkeinClass S R w J α x`: the element `x` of the skein module
  is the skein class of the `P`-link `α`.
-/

open scoped Manifold ContDiff Topology

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {C : Type*} [TopologicalSpace C] [ChartedSpace H C]

/-- The *number of ends* `k_p` of the map `α : C → Σ` at the point `p` of the surface: the number
of boundary points of the one-dimensional manifold `C` that `α` sends to `p`.  Near each of them
a strand of `α` runs into `p`.  The boundary of a compact one-dimensional manifold is finite;
were infinitely many boundary points sent to `p`, the number would be `0`. -/
noncomputable def IsSkeinClass.endCount (J : ModelWithCorners ℝ E H) (α : C → F) (p : F) : ℕ :=
  {c | c ∈ J.boundary C ∧ α c = p}.ncard

/-- Of the strands of the map `α : C → Σ` at two points `c` and `c'` of `C` that are sent to one
point `p` of the oriented surface, the strand at `c` lies *clockwise* of the strand at `c'`: for
all points `d` near `c` and `d'` near `c'`, with `α d ≠ p`, such that `α d` and `α d'` are at
the same distance from `p` in the chart at `p`, the vectors from `p` to `α d` and from `p` to
`α d'` form, in this order, a positively oriented basis of the tangent plane at `p`.  So on
every small circle around `p` the turn from the strand at `c` to the strand at `c'` is
counterclockwise. -/
def IsSkeinClass.IsClockwiseOf (S : PointedSurface F) (α : C → F) (c c' : C) : Prop :=
  ∃ U ∈ 𝓝 c, ∃ U' ∈ 𝓝 c', ∀ d ∈ U, ∀ d' ∈ U', α d ≠ α c →
    ‖extChartAt (𝓡∂ 2) (α c) (α d) - extChartAt (𝓡∂ 2) (α c) (α c)‖ =
        ‖extChartAt (𝓡∂ 2) (α c) (α d') - extChartAt (𝓡∂ 2) (α c) (α c)‖ →
      MullerSkein.IsQuantumBracelet.IsPositivePair (S.orientation.toFun (α c))
        (extChartAt (𝓡∂ 2) (α c) (α d) - extChartAt (𝓡∂ 2) (α c) (α c))
        (extChartAt (𝓡∂ 2) (α c) (α d') - extChartAt (𝓡∂ 2) (α c) (α c))

/-- The tangle `T` of the marked surface `(Σ, P)` is the *lift* of the map `α : C → Σ` *at the
heights* `η`, *with the half-width* `r`:

* `r > 0`, and the height `η` is a smooth function on `C`;
* `T` is the vertical band over the lifted curve: its points are the points `(α c, h)` with
  `|h - η c| ≤ r`.  So the vertical projection of the lifted curve `c ↦ (α c, η c)` is `α`, and
  its framing is vertical at every point;
* the ends descend in clockwise order: if two boundary points `c` and `c'` of `C` are sent to
  one point and the strand at `c'` lies clockwise of the strand at `c`, then the end of the band
  at `c'` lies below the end of the band at `c`, that is, `η c' + r < η c - r`. -/
def IsSkeinClass.IsLift (S : PointedSurface F) (J : ModelWithCorners ℝ E H)
    (α : C → F) (T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η : C → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ContMDiff J 𝓘(ℝ, ℝ) ∞ η ∧
    T.1.1 = {p : F × ℝ | ∃ c, p.1 = α c ∧ |p.2 - η c| ≤ r} ∧
    ∀ c ∈ J.boundary C, ∀ c' ∈ J.boundary C, α c = α c' →
      IsSkeinClass.IsClockwiseOf S α c' c → η c' + r < η c - r

/-- The map `β : C → Σ` is the map `α : C → Σ` *pushed off the boundary* of the surface.

* If `α` sends the interior points of `C` to interior points of the surface, then `β` is `α`:
  nothing is moved.
* If `α` sends an interior point of `C` to the boundary of the surface, then `β` is the end of a
  `P`-isotopy that starts at `α` and leaves the boundary at once: there is a smooth map
  `h : [0, 1] × C → Σ` such that `c ↦ h (s, c)` is a `P`-link for every `s`, with
  `h (0, c) = α c` and `h (1, c) = β c` for all `c`, and such that for every `s` other than
  `0` the interior points of `C` are sent by `c ↦ h (s, c)` to interior points of the surface.

The ends stay in place: the boundary points of `C` are sent to marked points at every time. -/
def IsSkeinClass.IsPushOff (S : PointedSurface F) (J : ModelWithCorners ℝ E H)
    [T2Space C] [CompactSpace C] [IsManifold J ∞ C] (α β : C → F) : Prop :=
  ((∀ c ∈ J.interior C, α c ∈ (𝓡∂ 2).interior F) ∧ β = α) ∨
    ((∃ c ∈ J.interior C, α c ∈ (𝓡∂ 2).boundary F) ∧
      ∃ h : Set.Icc (0 : ℝ) 1 × C → F, ContMDiff ((𝓡∂ 1).prod J) (𝓡∂ 2) ∞ h ∧
        (∀ s, S.IsPLink J fun c => h (s, c)) ∧ (∀ c, h (0, c) = α c) ∧
        (∀ c, h (1, c) = β c) ∧
        ∀ s, s ≠ 0 → ∀ c ∈ J.interior C, h (s, c) ∈ (𝓡∂ 2).interior F)

/-- The element `x` of the skein module of the marked surface `(Σ, P)`, over the commutative
ring `R` at the parameter `q = w ^ 4`, is the *skein class* `[α]` of the `P`-link `α : C → Σ`:

* all the marked points lie on the boundary of the surface, and `α` is a `P`-link;
* `α` has a lift `α'`: a tangle with its ends over the marked points which is the vertical band
  over a curve `c ↦ (β c, η c)` of the thickened surface, and in which the ends at one marked
  point descend in clockwise order (`Skein.PointedSurface.IsSkeinClass.IsLift`).
  Here `β` is `α` itself when `α` meets the boundary of the surface in its ends only, so that
  the vertical projection of `α'` is `α`; when `α` runs along the boundary, `β` is `α` pushed
  off the boundary by a `P`-isotopy
  (`Skein.PointedSurface.IsSkeinClass.IsPushOff`);
* for every such lift `α'`,

  `x = w ^ (∑ p ∈ P, k_p * (k_p - 1)) • α'`,

  where `k_p` is the number of ends of `α` at the marked point `p`.

The unit `w` is in the part of `q ^ (1 / 4)`, so that the factor is
`q ^ ((1 / 4) ∑ k_p (k_p - 1))`.  The skein module is `Skein.MullerSkein`, the skein module of
the tangles of the thickened surface `Σ × ℝ` with ends over the marked points, divided by the
skein relation `T₊ = q T₀ + q⁻¹ T∞`, the trivial loop relation and the trivial arc relation.

Nothing is chosen: the class is the common value over all the lifts, and over all the ways of
pushing `α` off the boundary, so a `P`-link has at most one skein class.  The class of the empty
`P`-link is the class of the empty tangle.

The tangles of `Skein.MarkedTangle` meet the boundary of the thickened surface in their ends
only, while in the source the band over a `P`-link that runs along the boundary of the surface,
such as a boundary edge of a triangulation, lies in the boundary.  Pushing the `P`-link off the
boundary, with its ends in place, moves this band by an isotopy of the source.

See more: le-quantum-teichmuller-trace-map p.10
See more: le-quantum-teichmuller-trace-map p.11
Convention: `w` is `q ^ (1/4)`; the skein module is `Skein.MullerSkein` at `q = w ^ 4` over any commutative ring, in `Σ × ℝ`; the surface need not be compact or connected; a framed link is its vertical band; tangles meet the boundary in their ends only, so a `P`-link along the boundary is first pushed off it. -/
def IsSkeinClass (S : PointedSurface F) (R : Type*) [CommRing R] (w : Rˣ)
    (J : ModelWithCorners ℝ E H) [T2Space C] [CompactSpace C] [IsManifold J ∞ C] (α : C → F)
    (x : MullerSkein S.orientation (S.marked : Set F) R (w ^ 4)) : Prop :=
  S.IsMarkedOnBoundary ∧ S.IsPLink J α ∧
    (∃ (β : C → F) (T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η : C → ℝ) (r : ℝ),
      IsSkeinClass.IsPushOff S J α β ∧ IsSkeinClass.IsLift S J β T η r) ∧
    ∀ (β : C → F) (T : MarkedTangle (𝓡∂ 2) (S.marked : Set F)) (η : C → ℝ) (r : ℝ),
      IsSkeinClass.IsPushOff S J α β → IsSkeinClass.IsLift S J β T η r →
        x = ((w ^ (∑ p ∈ S.marked, IsSkeinClass.endCount J α p *
            (IsSkeinClass.endCount J α p - 1)) : Rˣ) : R) •
          MullerSkein.mk S.orientation (S.marked : Set F) R (w ^ 4) T

end Skein.PointedSurface
