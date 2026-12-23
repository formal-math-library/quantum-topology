/-
Punctured surfaces with boundary in the sense of Bonahon and Wong: the oriented surfaces that
have ideal triangulations.
-/
import Canon.Surface.Basic
import Canon.Surface.BoundaryComponents
import Canon.Surface.PuncturedBordered

/-!
# Punctured surfaces with boundary

Bonahon and Wong build their quantum traces on an oriented *punctured surface with boundary*:
a compact connected oriented surface, with or without boundary, from which finitely many points
are removed, at least one in all and at least one on each boundary circle, and whose Euler
characteristic is less than half the number of its boundary components.  These are exactly the
surfaces that have an ideal triangulation: the ideal triangle is one, the once-punctured torus
and the sphere minus three points are, and the ideal monogon, the ideal bigon, the plane and the
open annulus are not.

The compact surface and the punctures are those of `Surface.IsPuncturedBordered`.  The Euler
characteristic is read off the interior of the surface, which has the same homotopy type: the
interior is a closed orientable surface of some genus `g` minus some number `p` of points
(`Surface.IsOfType`), and the Euler characteristic is `2 - 2 g - p`.  A puncture on the boundary
does not change it, and a boundary circle counts like a puncture in the interior.

## Main definition

* `Surface.IsPuncturedWithBoundary o`: the oriented surface `(S, o)` is a punctured surface with
  boundary in the sense of Bonahon and Wong.
-/

open scoped Manifold ContDiff

universe u

namespace Surface

/-- The smooth surface `S` with the orientation `o` is a *punctured surface with boundary* in
the sense of Bonahon and Wong.  Three conditions are imposed.

* It is a compact oriented surface minus punctures (`Surface.IsPuncturedBordered`): there are a
  compact Hausdorff smooth oriented surface `K`, with or without boundary, and a finite
  non-empty set `P` of points of `K`, the punctures, at least one of them on every connected
  component of the boundary of `K`, such that `S` is `K ∖ P` with the orientation of `K`.
* It is connected.
* Its Euler characteristic is less than half the number of connected components of its
  boundary.  The Euler characteristic is that of the interior of `S`: the interior is a closed
  orientable surface of genus `g` minus `p` points, for some `g` and `p`, and the condition
  reads `2 - 2 g - p < d / 2`, where `d = Surface.numBoundaryComponents S` is the number of
  boundary components of `S`.

The numbers `g` and `p` are determined by `S`.  If `K` has genus `g` and `k` boundary circles
and `q` of the punctures lie in its interior, then `p = k + q`: a boundary circle of `K`, from
which the punctures on it are removed, leaves a puncture of the interior, and the Euler
characteristic of `S` is `2 - 2 g - k - q`.  The number `d` is the number of punctures on the
boundary of `K`.

See more: bonahon-wong-quantum-traces p.4
See more: bonahon-wong-representations-I p.15
See more: bonahon-wong-quantum-traces p.4
See more: bonahon-wong-representations-I p.15
Convention: the Euler characteristic `χ(S)` is written `2 - 2g - p`, where the interior of `S` is a closed orientable surface of genus `g` minus `p` points; connectedness is asked of `S`, which is connected exactly when the compact surface is. -/
def IsPuncturedWithBoundary {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) : Prop :=
  IsPuncturedBordered o ∧ ConnectedSpace S ∧
    ∃ g p : ℕ, IsOfType ↥((𝓡∂ 2).interior S) g 0 p ∧
      2 - 2 * (g : ℚ) - p < numBoundaryComponents S / 2

end Surface
