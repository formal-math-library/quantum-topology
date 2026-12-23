import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Push-offs of surfaces in space

An oriented surface in space is pushed off itself by a deformation of space that moves its points to
the positive side of the surface.  In this way a curve on a Seifert surface is pushed into the
complement of the surface, and a ribbon graph, a surface made of squares and bands, is pushed along
its framing.

## Main definitions

* `Published2.IsSurfacePushOff F K Ψ`: the deformation `Ψ` pushes the surface with the pieces
  `F i '' K i` to its positive side.
-/

open scoped ContDiff
open RibbonGraphB

namespace Published2

/-- The deformation `Ψ` of `ℝ³` is a **positive push-off** of an oriented surface.  The surface
consists of pieces: the piece `i` is the image of the set `K i` of the plane under the map `F i`,
and it is oriented by the two coordinates of the plane.  The deformation starts at the identity, and
at every point of the surface its initial velocity points to the positive side of the surface: the
two partial derivatives of `F i` and this velocity are a right-handed basis.  So for a short time
the deformation moves a compact embedded surface off itself.

A ribbon graph has squares and bands as its pieces.  It is enough to take the core of each band,
which is done by the choice of `K i`.

See more: turaev-virelizier-3-dimensional-homotopy p.11
See more: kindred-simple-proof-crowell p.3
Convention: the push-off is given by a once continuously differentiable deformation of all of space, here oriented as usual; the framing of a ribbon graph is normal to the ribbons and coupons, on their positive side. -/
def IsSurfacePushOff {ι : Type*} (F : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (K : ι → Set (ℝ × ℝ))
    (Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ × ℝ => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧
    ∀ i, ∀ q ∈ K i, 0 < det3 (fderiv ℝ (F i) q (1, 0)) (fderiv ℝ (F i) q (0, 1))
      (deriv (fun u => Ψ u (F i q)) 0)

end Published2
