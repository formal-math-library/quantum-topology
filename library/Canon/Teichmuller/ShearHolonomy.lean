/-
The holonomy representation attached to shear parameters along an ideal triangulation.
-/
import Canon.Teichmuller.Shear
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Covering.Quotient

/-!
# The holonomy representation of shear parameters

Bonahon and Wong attach to positive numbers on the edges of an ideal triangulation of a
punctured surface `S` a homomorphism from the fundamental group of `S` to `PSL(2, ℝ)`.  The
numbers are the shear parameters of a hyperbolic structure, which is developed on the universal
covering space of `S`: the developing map sends the lifted faces onto ideal triangles of the
hyperbolic plane, in the relative positions prescribed by the numbers
(`Teichmuller.IsShearCoordinates`).  A covering transformation permutes the lifted faces, and
the developed triangles are permuted by an isometry of the hyperbolic plane that preserves the
orientation; these isometries form the homomorphism.  Another developing map with the same
shear parameters changes it by a conjugation.

Here the universal covering space is any simply connected space `X` with an action of a group
`G` whose quotient map is the projection `π : X → S`; the group `G` is then the group of the
covering transformations, a copy of the fundamental group of `S`.

## Main definitions

* `Teichmuller.IsShearHolonomy T π x r`: the homomorphism `r : G →* PSL(2, ℝ)` is a holonomy
  representation of the shear parameters `x` along the ideal triangulation `T`.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E G : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G] [MulAction G X]

/-- The homomorphism `r : G →* PSL(2, ℝ)` is a *holonomy representation* of the shear parameters
`x` along the ideal triangulation `T` of the surface `S`.  Here `π : X → S` is the universal
covering of `S` and `G` is the fundamental group of `S`, acting on `X` by covering
transformations: `X` is simply connected and `π` is the quotient map of a free and properly
discontinuous action of `G` on `X`.

The condition is that some developing map `dev : X → ℍ` on the universal covering space has the
shear parameters `x` (`Teichmuller.IsShearCoordinates`: every lifted face is developed onto an
ideal triangle, and two lifted faces that meet along a lift of the edge `e` onto two ideal
triangles in the relative position given by `x e`) and is carried to itself by `r`:
`dev (γ • c) = r γ • dev c` for every `γ` in `G` and every point `c` of `X`, where the class
`r γ` acts on the hyperbolic plane through either of its two matrices in `SL(2, ℝ)`.  So the
triangle developed from the face `γ • J` is the image under `r γ` of the triangle developed
from the lifted face `J`.

A developing map determines `r`, and the families of the triangles developed by two developing
maps with the shear parameters `x` differ by an isometry of the hyperbolic plane, so `r` is
determined by `x` up to a conjugation in `PSL(2, ℝ)`; every conjugate of a holonomy
representation of `x` is one.

See more: bonahon-wong-quantum-traces p.4
See more: bonahon-wong-quantum-traces p.5
Convention: the universal covering and the fundamental group are given as a simply connected space with an action of a group `G` whose quotient map is the covering `π`; the parameters are given on all the edges, with the value `1` on the boundary edges; the developing map is equivariant at every point, as in `Teichmuller.IsDevelopment`, not only on the lifted faces. -/
def IsShearHolonomy (T : Surface.IdealTriangulation S F E) (π : X → S) (x : E → ℝ)
    (r : G →* PSL(2, ℝ)) : Prop :=
  SimplyConnectedSpace X ∧ IsQuotientCoveringMap π G ∧
    ∃ dev : X → ℍ, IsShearCoordinates T π dev x ∧
      ∀ γ : G, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r γ ∧ ∀ c : X, dev (γ • c) = A • dev c

end Teichmuller
