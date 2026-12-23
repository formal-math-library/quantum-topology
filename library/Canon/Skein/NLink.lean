/-
N-links: framed links of a marked 3-manifold whose end points lie on the marking.
-/
import Canon.Skein.MarkedThreeManifold
import Canon.Skein.BoundaryTangle

/-!
# N-links in a marked 3-manifold

Let `(M, N)` be a marked 3-manifold.  An `N`-link, in the sense of Lê, is a compact framed
unoriented one-dimensional submanifold of `M` whose end points are its points on the marking `N`,
and whose framing at each end point is tangent to `N` and points in the positive direction of
`N`.

Framed curves are presented by bands, as for framed links and for tangles in thickened surfaces
(`Skein.FramedLink`, `Skein.IsBandSystem`): a closed component is an embedded annulus, a
component with end points is an embedded rectangle `[0, 1] × [-1, 1]`, the curve being its core
`s = 0` and the framing the direction across the band.  An `N`-link is recorded by the set of
points of its bands.

## Main definitions

* `Skein.IsNLinkParam S c a`: the maps `c i` and `a j` parametrise the bands of an `N`-link.
* `Skein.NLink S`: the type of `N`-links of the marked 3-manifold `S`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-- The maps `c i` (`i < n`) and `a j` (`j < m`) from the plane to `M` parametrise the bands of
an `N`-link of the marked 3-manifold `(M, N)`.

* They parametrise a system of pairwise disjoint bands, as in `Skein.IsBandSystem`: the `c i`
  give embedded closed annuli in the interior of `M`, the `a j` give embedded rectangles
  `[0, 1] × [-1, 1]` which meet the boundary of `M` exactly in their two ends `t = 0` and
  `t = 1`.
* Each end is a segment of the marking `N`, run through in the positive direction of `N` as the
  variable `s` across the band increases: at every point of an end the velocity across the band
  spans the positive ray of `N`. -/
def IsNLinkParam (S : MarkedThreeManifold M N) {n m : ℕ} (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) : Prop :=
  IsBandSystem (𝓡∂ 3) c a ∧
  ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ∃ h : a j (t, s) ∈ N,
    ∃ hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (a j) bandRect (t, s) ((0, 1) : ℝ × ℝ) ≠ 0,
      S.direction ⟨a j (t, s), h⟩ = rayOfNeZero ℝ _ hv

/-- An **`N`-link** of the marked 3-manifold `(M, N)`: a compact framed unoriented
one-dimensional submanifold `L` of `M` such that the points of `L` on the marking `N` are
exactly its end points, and such that at each end point the framing is tangent to `N` and points
in the positive direction of `N`.  It is presented by bands, and an element is the set of points
of the bands: finitely many pairwise disjoint embedded annuli, for the closed components, and
embedded rectangles, for the components with end points, whose ends are segments of `N` run
through in the positive direction (`Skein.IsNLinkParam`).  The empty set is an `N`-link.

See more: le-quantum-teichmuller-trace-map p.6
See more: le-quantum-teichmuller-trace-map p.6
Convention: a framed curve is given by a band, with the curve as core and the framing across it, and an N-link by the set of points of its bands; closed components lie in the interior of M, and the others meet the boundary of M at their end points only. -/
structure NLink (S : MarkedThreeManifold M N) where
  /-- The set of points of the bands. -/
  carrier : Set M
  /-- The carrier is swept out by the bands of an `N`-link. -/
  exists_bands : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M),
    IsNLinkParam S c a ∧ carrier = bandSystemSet c a

end Skein
