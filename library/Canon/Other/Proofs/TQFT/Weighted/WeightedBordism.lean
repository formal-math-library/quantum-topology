import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Canon.Other.Proofs.TQFT.BordismReversal
import Canon.Other.Proofs.TQFT.Weighted.ExtendedSurface

/-!
# Weighted bordisms

A bordism between surfaces with Lagrangians carries an integer weight. When two are glued along a
surface, the weights add up with a correction by the Maslov index of the Lagrangian of the surface
and the two Lagrangians pushed to it from the far ends; this is the signature defect of gluing
four-manifolds, and it removes the framing anomaly of three-dimensional topological field theories.

## Main definitions

* `Canon.Bordism.pushLagrangian`, `Canon.Bordism.pullLagrangian`;
* `Canon.WeightedBordism S T`, with `comp`, `sum`, `cylinder` and `reverse`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The restriction of first real cohomology to the incoming boundary. -/
def restrictIn : RealFirstCohomology W.carrier →ₗ[ℝ] RealFirstCohomology X.carrier :=
  RealFirstCohomology.map ⟨fun x => W.inCollar (x, 0),
    W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The restriction of first real cohomology to the outgoing boundary. -/
def restrictOut : RealFirstCohomology W.carrier →ₗ[ℝ] RealFirstCohomology Y.carrier :=
  RealFirstCohomology.map ⟨fun y => W.outCollar (y, 0),
    W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The image `W_*(L)` of a subspace of the cohomology of the incoming boundary: the classes of
the outgoing boundary that extend over `W` to a class restricting into `L`.

-/
def pushLagrangian (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    Submodule ℝ (RealFirstCohomology Y.carrier) :=
  (L.comap W.restrictIn).map W.restrictOut

/-- The preimage `W^*(L)` of a subspace of the cohomology of the outgoing boundary: the classes of
the incoming boundary that extend over `W` to a class restricting into `L`.

-/
def pullLagrangian (L : Submodule ℝ (RealFirstCohomology Y.carrier)) :
    Submodule ℝ (RealFirstCohomology X.carrier) :=
  (L.comap W.restrictOut).map W.restrictIn

end Bordism

/-- A weighted bordism between surfaces with Lagrangians: an oriented bordism of the surfaces and
an integer, its weight.

-/
structure WeightedBordism (S T : ExtendedSurface) : Type 1 where
  /-- The underlying bordism. -/
  bordism : Bordism S.surface T.surface
  /-- The weight. -/
  weight : ℤ

namespace WeightedBordism

variable {S T U S' T' : ExtendedSurface}

/-- The composite of two weighted bordisms: the bordisms are glued and the weight is
`n + n' - μ(M_*(L₋), L, M'^*(L₊))`, where `μ` is the Maslov index on the cohomology of the middle
surface, `L` its Lagrangian and `L₋`, `L₊` those of the two ends.

-/
def comp (M : WeightedBordism S T) (N : WeightedBordism T U) : WeightedBordism S U where
  bordism := M.bordism.comp N.bordism
  weight := M.weight + N.weight - maslovIndex T.surface.cupForm
    (M.bordism.pushLagrangian S.lagrangian) T.lagrangian
    (N.bordism.pullLagrangian U.lagrangian)

/-- The disjoint union of two weighted bordisms, whose weight is the sum of theirs.

-/
def sum (M : WeightedBordism S T) (N : WeightedBordism S' T') :
    WeightedBordism (S.disjointUnion S') (T.disjointUnion T') where
  bordism := M.bordism.sum N.bordism
  weight := M.weight + N.weight

/-- The cylinder of a diffeomorphism of surfaces, of weight zero.

-/
def cylinder (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    WeightedBordism S T where
  bordism := Bordism.cylinder φ hφ
  weight := 0

/-- The reversed weighted bordism: the reversed bordism with the opposite weight.

-/
def reverse (M : WeightedBordism S T) : WeightedBordism T S where
  bordism := M.bordism.reverse
  weight := -M.weight

end WeightedBordism

end Canon

end
