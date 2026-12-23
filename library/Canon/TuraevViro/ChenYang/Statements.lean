/-
Statement of the Chen–Yang volume conjecture for the Turaev–Viro invariants.
-/
import Canon.Hyperbolic.Volume
import Canon.FurtherNotions.GeodesicBoundaryVolume
import Canon.TopManifold.Orientation
import Canon.TuraevViro.Invariant
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The Chen–Yang volume conjecture: statement

For a compact orientable hyperbolic 3-manifold of one of three kinds — closed, cusped, or with
totally geodesic boundary — the Turaev–Viro invariants at `q = exp (2πi/r)`, `r` odd, are
conjectured to grow exponentially at a rate given by the volume.  The invariant is the state sum
`TuraevViro.GluedTetrahedra.invariant T r A` over all the colours at `A = exp (πi/r)`, on any
triangulation `T` by glued tetrahedra, ideal or partially ideal when the boundary is not empty.

* `TuraevViro.chenYangVolumeConjecture`: the conjecture.
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Chen–Yang volume conjecture, Turaev–Viro version.** Let `M` be a compact orientable 3-manifold
with a triangulation `T` and let `V` be its hyperbolic volume in one of three cases: `M` has no
boundary and a complete hyperbolic structure; the boundary is a non-empty union of tori and the
interior has a complete hyperbolic structure of finite volume; or `M` is connected and has a
hyperbolic structure with non-empty totally geodesic boundary, given by charts in closed half-spaces
of hyperbolic 3-space, where `V` is the total mass of the measure that each chart carries to the
hyperbolic volume.  Then, as `r` runs to infinity through the odd integers,
`TV_r(M, exp (2πi/r))` is eventually not `0` and `(2π/r) log |TV_r(M, exp (2πi/r))|` tends to `V`.

The manifolds of the third case are the orbit spaces of convex regions of hyperbolic 3-space bounded
by totally geodesic planes, with the same volumes: see
`ComparisonTheorems.GeodesicBoundary.nonempty_atlas_iff_nonempty_geodesicBoundaryStructure`.

Catalogue: qt-thm-w-chenyang-volume-conjecture-turaevviro-version
Convention: orientable means that an orientation of the interior exists; a compact 3-manifold is a compact Hausdorff space charted on the half-space; the state sum is in the form of Kauffman and Lins at A = exp(πi/r), A² = q, with η_r² = (A² - A⁻²)²/(-2r).
First proved or stated (we believe): Chen, Yang (2018), Volume conjectures for the Reshetikhin-Turaev and the Turaev-Viro invariants. -/
theorem chenYangVolumeConjecture
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (hM : Nonempty (TopManifold.Orientation 3 M))
    (T : GluedTetrahedra M) (V : ℝ)
    (hV :
      ((𝓡∂ 3).boundary M = ∅ ∧
          Nonempty (Hyperbolic.CompleteStructure M) ∧
          V = (Hyperbolic.volume M).toReal) ∨
        ((𝓡∂ 3).boundary M).Nonempty ∧
          (∀ x ∈ (𝓡∂ 3).boundary M,
            Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) ∧
          (∃ S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M), S.volume < ⊤) ∧
          V = (Hyperbolic.volume ↥((𝓡∂ 3).interior M)).toReal ∨
        ∃ (S : ComparisonTheorems.GeodesicBoundary.HyperbolicManifold M)
          (μ : @MeasureTheory.Measure M (borel M)),
            S.IsVolume μ ∧ V = (μ Set.univ).toReal) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := sorry

end TuraevViro
