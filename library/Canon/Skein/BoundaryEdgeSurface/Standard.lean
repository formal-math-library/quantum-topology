/-
The standard marked surfaces of genus `g`: one boundary edge in all, or one boundary edge on
each boundary circle.
-/
import Canon.Skein.BoundaryEdgeSurface
import Canon.Surface.Basic

/-!
# The standard marked surfaces `Σ⁰_{g,n}` and `Σ_{g,n}`

Write `Σ_{g,n}` for a compact connected oriented surface of genus `g` with `n` boundary circles.
Two families of marked surfaces on these surfaces have names.  The marked surface `Σ⁰_{g,n}` is
the surface `Σ_{g,n+1}` with a single boundary edge, which lies on one of the boundary circles.
The marked surface written `Σ_{g,n}` as well, in underlined bold letters, is the surface
`Σ_{g,n}` with exactly one boundary edge on each of its `n` boundary circles.

## Main definitions

* `Skein.BoundaryEdgeSurface.IsSigmaZero M g n`: the marked surface `M` is a `Σ⁰_{g,n}`.
* `Skein.BoundaryEdgeSurface.IsSigma M g n`: the marked surface `M` is a surface `Σ_{g,n}` with
  one boundary edge on each boundary circle.

Both are properties of a marked surface `M : Skein.BoundaryEdgeSurface S A`.  They say which
surface `S` is, through `Surface.IsOfType`, and how the boundary edges in `A` are spread over
the boundary circles.
-/

open scoped Manifold ContDiff

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The marked surface `M = (S, A)` is a **`Σ⁰_{g,n}`**: the surface `S` is a compact connected
orientable surface of genus `g` with `n + 1` boundary circles, and `A` consists of exactly one
boundary edge.  The edge is an arc in the boundary of `S`, so it lies on one of the `n + 1`
boundary circles, and the other `n` circles carry no boundary edge.  The orientation of the
surface and the direction of the edge are those of the marked surface `M`.

See more: korinman-stated-skein-survey p.3
See more: korinman-stated-skein-survey p.3
Convention: the boundary arcs of a marked surface are pairwise disjoint closed intervals embedded in the boundary and parametrised in its direction, as in `Skein.BoundaryEdgeSurface`; the surface of genus `g` with `k` boundary components is the closed orientable surface of genus `g` minus `k` open discs with pairwise disjoint closures. -/
def IsSigmaZero (_M : BoundaryEdgeSurface S A) (g n : ℕ) : Prop :=
  Surface.IsOfType S g (n + 1) 0 ∧ ∃ a, A = {a}

/-- The marked surface `M = (S, A)` is a **surface `Σ_{g,n}` with one boundary edge on each
boundary circle**: the surface `S` is a compact connected orientable surface of genus `g` with
`n` boundary circles, and each component of the boundary of `S` contains exactly one of the
boundary edges in `A`.  For `n = 0` the surface is closed and there is no boundary edge.  The
orientation of the surface and the directions of the edges are those of the marked surface `M`.

See more: korinman-stated-skein-survey p.3
See more: korinman-stated-skein-survey p.3
Convention: the boundary arcs of a marked surface are pairwise disjoint closed intervals embedded in the boundary and parametrised in its direction, as in `Skein.BoundaryEdgeSurface`; the surface of genus `g` with `k` boundary components is the closed orientable surface of genus `g` minus `k` open discs with pairwise disjoint closures. -/
def IsSigma (_M : BoundaryEdgeSurface S A) (g n : ℕ) : Prop :=
  Surface.IsOfType S g n 0 ∧
    ∀ x ∈ (𝓡∂ 2).boundary S, ∃! a, a ∈ A ∧ a ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) x

end Skein.BoundaryEdgeSurface
