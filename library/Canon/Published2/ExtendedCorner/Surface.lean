/-
Extended surfaces with boundary.
-/
import Canon.LinearAlgebra.Lagrangian
import Canon.Published2.Bordism.InteriorCupForm

/-!
# Extended surfaces with boundary

In a three-dimensional field theory that is extended down to circles, the surfaces between two
closed oriented 1-manifolds carry the structure which resolves the framing anomaly: a Lagrangian
subspace of their first cohomology.

## Main definitions

* `Published2.ExtendedSurfaceBordism M N`: the extended surfaces with boundary from `M` to `N`.
* `Published2.ExtendedSurfaceBordism.IsComponentwise S`: the Lagrangian subspace of the extended
  surface `S` is given component by component.
-/

noncomputable section

namespace Published2

open AlgebraicTopology BordismB

variable {M N : ClosedOrientedManifold 1}

/-- An **extended surface with boundary** from the closed oriented 1-manifold `M` to `N`: a compact
oriented surface, a bordism from `M` to `N`, with a Lagrangian subspace of its first real
cohomology.  This subspace consists of classes that vanish on the boundary, the cup product form of
the surface is zero on it, and it is maximal among the subspaces with these two properties.  If the
surface is not connected, the classes may be spread over several components.

See more: schommer-pries-invertible-tft p.61
See more: standard textbooks
See more: bdsv-modular-categories-bordism p.2
Convention: homology classes are replaced by their Poincaré dual cohomology classes; a maximal isotropic subspace of `H₁` contains the classes of the boundary, and the classes modulo these are dual to cohomology classes that vanish on the boundary. The surface is smooth and a bordism, which carries collars of its two ends. -/
structure ExtendedSurfaceBordism (M N : ClosedOrientedManifold 1) where
  /-- The surface, with collars of its two ends. -/
  surface : BordismB M N
  /-- The Lagrangian subspace, in the first real cohomology. -/
  lagrangian : Submodule ℝ (singularCohomologyB ℝ surface.carrier ℝ 1)
  /-- Its classes vanish on the boundary, and among all such classes it is Lagrangian. -/
  isLagrangian : lagrangian ≤ Bordism.interiorCohomology surface 1 ∧
    (Bordism.interiorCupForm surface).IsLagrangianB
      (lagrangian.submoduleOf (Bordism.interiorCohomology surface 1))

/-- The extended surface `S` is **componentwise**: every connected component of the surface has a
Lagrangian subspace of its own, and that of `S` is their direct sum.  So it is the sum of its parts
for the single components, where the part of a component consists of the classes that vanish on all
other components.

See more: bdsv-modular-categories-bordism p.2
Convention: the source gives every component a bounding manifold of its own; here it has a Lagrangian subspace of its own. -/
def ExtendedSurfaceBordism.IsComponentwise (S : ExtendedSurfaceBordism M N) : Prop :=
  S.lagrangian = ⨆ c : ConnectedComponents S.surface.carrier,
    S.lagrangian ⊓ Bordism.supportedClasses S.surface 1 (ConnectedComponents.mk ⁻¹' {c})

end Published2
