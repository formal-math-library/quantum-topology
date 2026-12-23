import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.AddCircle.Real

open Set Topology
open scoped Manifold OnePoint

noncomputable section

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A map `f : F → M` from a surface `F` to a 3-manifold `M`, both possibly with boundary, is an
*incompressible surface* if `F` is connected, `f` is a proper two-sided embedding, and the
homomorphism `f_* : π₁(F, x) → π₁(M, f x)` that it induces is injective.

In detail: `f` is a closed embedding that meets the boundary of `M` exactly in the boundary of
`F`, that is `f ⁻¹' ∂M = ∂F`; every point of `F` has an open neighbourhood `U` over which `f`
extends to an embedding of `U × [-1, 1]` that restricts to `f` on `U × {0}` and sends
`(U ∩ ∂F) × [-1, 1]` into `∂M`; the induced homomorphism is injective at every base point `x`
of `F`; and `f` is two-sided: it extends to an embedding `C : F × [-1, 1] → M` that restricts to
`f` on `F × {0}` and sends `∂F × {t}` into `∂M` for every `t`.

As `F` is connected, injectivity at one base point gives it at all of them.

See more: gukov-a-polynomial p.20
Convention: two-sidedness stands in place of orientability of `F`; a sphere that bounds a ball is not excluded; `F` and `M` are spaces with atlases of half-space charts, with Mathlib's boundary, neither Hausdorff nor second countable by assumption. -/
structure IsIncompressibleSurface (f : C(F, M)) : Prop where
  connectedSpace : ConnectedSpace F
  isClosedEmbedding : IsClosedEmbedding f
  preimage_boundary : f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F
  locallyBicollared : ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧
    ∃ C : C(U × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
      (∀ y, C (y, ⟨0, by norm_num, by norm_num⟩) = f y) ∧
      ∀ y : U, (y : F) ∈ (𝓡∂ 2).boundary F → ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M
  injective_map : ∀ x : F, Function.Injective (FundamentalGroup.map f x)
  twoSided : ∃ C : C(F × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
    (∀ y, C (y, ⟨0, by norm_num, by norm_num⟩) = f y) ∧
    ∀ y ∈ (𝓡∂ 2).boundary F, ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M

end
