/-
Ribbon graphs whose edges end at marked points of the boundary.
-/
import Canon.RibbonGraph.Boundary
import Canon.RibbonGraph.Surface.Boundary
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Ends of ribbon graphs at marked points

The edges of a ribbon graph in a 3-manifold may end on the boundary.  When the boundary carries
marked points, that is signed, coloured points with a tangent vector, the graph is asked to end
exactly there, with the colours, directions and framings of the marked points.

An edge is given here by its core, a curve on `[0, 1]`, with its framing, together with a colour and
a direction.

## Main definitions

* `Published2.GraphEnds.IsMarkedEnd f a b e`: the edge `b` ends, by its end `e`, at the marked point
  `a` of the surface `f`.
* `Published2.GraphEnds.EndsAtMarks f P b free K`: a ribbon graph ends exactly at the marked points
  `P` of the surface `f`.
-/

open scoped Manifold
open RibbonGraphB Set

namespace Published2.GraphEnds

universe u

variable {C : Type u}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ D G} {F : Type*} [TopologicalSpace F] [ChartedSpace G F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The edge `b` of a ribbon graph in the 3-manifold `M` **ends**, by its end `e`, **at the marked
point** `a` of the surface `F`, which is mapped to the boundary of `M` by `f`.

The marked point `a = (ξ, X, ε)` is a point of `F` with a tangent vector `ξ`, a colour `X` and a
sign `ε`.  The edge `b = (ν, Y, d)` has the core `s ↦ (ν s).proj`, for `s` in `[0, 1]`, the framing
`ν`, the colour `Y` and a direction, from `0` to `1` if `d` is `true` and from `1` to `0` otherwise.

The edge has the colour of the marked point, it leaves the point if the sign is `+` and arrives
there if the sign is `-`, its framing at the end is a positive multiple of the image of `ξ`, and its
core is transverse to the surface.

See more: bcgp-non-semisimple-tqft p.10
Convention: `e` is `false` for the end at `0`; `ε` is `true` for the sign `+`; a framing vector matters up to positive multiples. -/
def IsMarkedEnd (f : F → M) (a : TangentBundle J F × C × Bool)
    (b : (ℝ → TangentBundle I M) × C × Bool) (e : Bool) : Prop :=
  b.2.1 = a.2.1 ∧ (a.2.2 = true ↔ e ≠ b.2.2) ∧
    (∃ c > (0 : ℝ), b.1 (level e) = ⟨f a.1.proj, c • mfderiv J I f a.1.proj a.1.2⟩) ∧
    ∀ w : TangentSpace J a.1.proj, (mfderiv J I f a.1.proj w : E) ≠
      mfderivWithin 𝓘(ℝ, ℝ) I (fun s => (b.1 s).proj) (Icc 0 1) (level e) (1 : ℝ)

/-- A ribbon graph in the 3-manifold `M` **ends at the marked points** `P` of the surface `F`, which
is mapped to the boundary of `M` by `f`: its free ends lie on the boundary of `M`, it meets the
image of `F` only in free ends, and these are the marked points, with their colours, signs and
framings.

The graph has the edges `b i`; the ends in `free` are those which are not attached to a coupon; the
coupons and the closed components without coupons form the set `K`.

See more: bcgp-non-semisimple-tqft p.10
See more: turaev-virelizier-3-dimensional-homotopy p.10
Convention: edges and marked points are as in `IsMarkedEnd`; in the sources `f` is a diffeomorphism of `F` onto the whole boundary, here it may also be one of its parts. -/
def EndsAtMarks (f : F → M) (P : SurfaceBoundary J (M := F) ⊤ C) {ι : Type*}
    (b : ι → (ℝ → TangentBundle I M) × C × Bool) (free : Set (ι × Bool)) (K : Set M) : Prop :=
  (∀ i ∈ free, ((b i.1).1 (level i.2)).proj ∈ I.boundary M) ∧
    (∀ a ∈ P.pts, ∃ i ∈ free, IsMarkedEnd f a (b i.1) i.2) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ((b i).1 s).proj ∈ range f →
      ∃ e, s = level e ∧ (i, e) ∈ free ∧ ∃ a ∈ P.pts, IsMarkedEnd f a (b i) e) ∧
    Disjoint K (range f)

end Published2.GraphEnds
