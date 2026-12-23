/-
Seifert surfaces with orientation for links in the 3-sphere, recorded as an embedding of an
abstract surface together with a field of unit normals.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Seifert surfaces with an orientation

We consider a link `C` in the unit sphere `S³ ⊆ ℝ⁴`: finitely many smoothly embedded circles, no
two of which meet, where each parametrisation determines the direction of its circle.  A compact
smooth surface that is smoothly embedded in `S³` and has no closed component is an oriented
Seifert surface of `C` once it carries an orientation inducing the given directions on its
boundary.

Since `S³` is itself oriented, orienting a surface inside it amounts to choosing a field `ν` of
unit normals tangent to `S³`.  The rule is that a frame `(v, w)` of the tangent plane at `p` counts
as positive if `(p, ν, v, w)` is a positive basis of `ℝ⁴`.  We keep the field `ν` as data, because
it is what one needs to push curves off the surface to its positive side.

## Main definition

* `OrientedSeifertSurface C smoothC disjC`: the type of oriented Seifert surfaces of the link `C`.

For the corresponding unparametrised notion, about subsets of `ℝ³`, see
`Knot.IsSeifertMatrix.IsOrientedSurface`.
-/

open Set
open scoped Manifold ContDiff

/-- Let `C` be an oriented link in the 3-sphere, that is, finitely many smoothly embedded circles
with disjoint images.  An **oriented Seifert surface** of `C` is given by the following data.

* A compact smooth surface with boundary, `carrier`, in which every connected component meets the
  boundary.
* A smooth embedding `embed` into `S³` under which the image of the boundary is exactly the union
  of the circles of `C`.
* An orientation, in the form of a smooth `ℝ⁴`-valued map `normal`.  Its value at `z` is a unit
  vector perpendicular both to the position vector `embed z` and to the tangent plane of the
  embedded surface at that position, so it is a unit normal within `S³`.

The orientation has to restrict to that of `C`.  Explicitly, if a boundary point `z` is sent to the
point of the `m`-th circle with parameter `τ`, then the position vector, the normal, a tangent
vector pointing out of the surface and the velocity of the circle, taken in that order, are a
positive basis of `ℝ⁴`.

See more: livingston-survey-knot-concordance p.4
See more: lackenby-certification-knottedness p.1
Convention: no component is closed, as in Lackenby; a link is a finite family of parametrised circles in S³ = ∂B⁴ ⊆ ℝ⁴; the normal ν orients the surface, (v, w) positive when (p, ν, v, w) is a positive basis of ℝ⁴; outward first on the boundary. -/
structure OrientedSeifertSurface
    {ι : Type} [Fintype ι]
    (C : ι → Circle → (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin 4))))
    (smoothC : ∀ m, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (C m))
    (disjC : Pairwise (Function.onFun Disjoint fun m => range (C m))) where
  /-- The underlying abstract surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier] [chartedSpace :
    ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier] [compactSpace : CompactSpace carrier]
  /-- Every connected component contains a boundary point. -/
  noClosedComponents : ∀ z, ∃ y ∈ connectedComponent z, y ∈ (𝓡∂ 2).boundary carrier
  /-- The map placing the surface in the 3-sphere. -/
  embed : carrier → (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin 4)))
  /-- The surface is smoothly embedded by this map. -/
  embed_smooth :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ embed
  /-- The boundary is mapped onto the union of the circles of the link. -/
  boundary_eq : embed '' (𝓡∂ 2).boundary carrier = ⋃ m, range (C m)
  /-- The normal field that orients the surface. -/
  normal (z : carrier) : EuclideanSpace ℝ (Fin 4)
  /-- The normal field is smooth. -/
  normal_smooth :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ normal
  /-- The normal field consists of unit vectors. -/
  normal_norm : ∀ z, ‖normal z‖ = 1
  /-- Each normal is perpendicular to the position vector, hence tangent to the sphere, and
  perpendicular to the tangent plane of the surface. -/
  normal_orth : ∀ z,
    inner ℝ (normal z) (embed z : EuclideanSpace ℝ (Fin 4)) = 0 ∧
      ∀ ξ, inner ℝ (normal z) (mfderiv (𝓡∂ 2)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y => (embed y : EuclideanSpace ℝ (Fin 4))) z ξ) = 0
  /-- The orientation induced on the boundary agrees with that of the link. -/
  boundary_pos : ∀ z ∈ (𝓡∂ 2).boundary carrier, ∀ (m : ι) (τ : ℝ),
    embed z = C m (Circle.exp τ) → 0 <
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![
        (embed z : EuclideanSpace ℝ (Fin 4)), normal z,
        mfderiv (𝓡∂ 2)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun y => (embed y : EuclideanSpace ℝ (Fin 4))) z (-EuclideanSpace.single
            (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        deriv (fun s : ℝ => (C m (Circle.exp s) : EuclideanSpace ℝ (Fin 4))) τ]

namespace OrientedSeifertSurface

variable {κ : Type} [Fintype κ]
  {C : κ → Circle → (Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin 4)))}
  {smoothC : ∀ m, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (C m)}
  {disjC : Pairwise (Function.onFun Disjoint fun m => range (C m))}

variable (F : OrientedSeifertSurface C smoothC disjC)

instance : TopologicalSpace F.carrier := F.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) F.carrier := F.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ F.carrier := F.isManifold

instance : CompactSpace F.carrier := F.compactSpace

end OrientedSeifertSurface
