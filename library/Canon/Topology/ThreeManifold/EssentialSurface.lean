import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Basic

open Set Topology
open scoped Manifold

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A map `f : F → M` of a surface into a compact 3-manifold with boundary is an essential
properly embedded surface when:
* `f` is a closed embedding;
* `f` is proper: it meets `∂M` exactly in `∂F`;
* `f` is locally bicollared;
* `f` is injective on `π₁(F, x) → π₁(M, f x)` at every point `x`;
* `f` is `∂`-incompressible in path form: every path of `F` with ends on `∂F` that is homotopic
  relative ends in `M` to a path in `∂M` is homotopic relative ends in `F` to a path in `∂F`.

The ambient manifold is compact, as every manifold of the source is, so the surface is compact
(a lemma, not a field). One-sided surfaces are admitted. They are tested through the path
clause of Lemma 2.4 in place of the double `∂(S × I)`. Injectivity at every point is the test on
each component; `F` may be disconnected. The empty surface and spheres bounding balls are not
excluded. The locally bicollared clause is a
topological rendering of the source's smooth or PL surfaces.

Not claimed: the equivalence with ⸢incompressible and `∂`-incompressible⸣ printed on the same
page (through the double when `S` is one-sided).

See more: kalfagianni-tran-knot-cabling, §2, p. 5, prose before Lemma 2.4, and Lemma 2.4.
Catalogue: qt-def-essential-properly-embedded-surface. -/
structure IsEssentialSurface [CompactSpace M] (f : C(F, M)) : Prop where
  /-- The map is a closed embedding. -/
  isClosedEmbedding : IsClosedEmbedding f
  /-- The embedding is proper: it meets the boundary of `M` exactly in the boundary of `F`. -/
  preimage_boundary : f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F
  /-- The embedding is tame: locally bicollared, the collar of a boundary point lying in `∂M`. -/
  locallyBicollared : ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧
    ∃ C : C(U × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
      (∀ y, C (y, ⟨0, by norm_num, by norm_num⟩) = f y) ∧
      ∀ y : U, (y : F) ∈ (𝓡∂ 2).boundary F → ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M
  /-- The map is injective on fundamental groups at every point, so on each component. -/
  injective_map : ∀ x : F, Function.Injective (FundamentalGroup.map f x)
  /-- `∂`-incompressibility in the path form of Lemma 2.4: a path of `F` with ends on `∂F`
  that is homotopic relative ends in `M` to a path in `∂M` is homotopic relative ends in `F`
  to a path in `∂F`. -/
  boundaryIncompressible : ∀ α : C(unitInterval, F), α 0 ∈ (𝓡∂ 2).boundary F →
    α 1 ∈ (𝓡∂ 2).boundary F →
    (∃ β : C(unitInterval, M), range β ⊆ (𝓡∂ 3).boundary M ∧ (f.comp α).HomotopicRel β {0, 1}) →
    ∃ γ : C(unitInterval, F), range γ ⊆ (𝓡∂ 2).boundary F ∧ α.HomotopicRel γ {0, 1}
