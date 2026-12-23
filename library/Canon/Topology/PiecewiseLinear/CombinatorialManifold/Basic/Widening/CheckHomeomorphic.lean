import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity

noncomputable section

namespace Geometry.SimplicialComplex

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- The topology on `Fin k →₀ ℝ` induced from the product topology of `Fin k → ℝ` by the
coercion is a Hausdorff real vector topology: it makes `Fin k →₀ ℝ` a topological additive group
with continuous scalar multiplication, and it is `T2`. -/
theorem finsupp_induced_isHausdorffVectorTopology (k : ℕ) :
    (letI : TopologicalSpace (Fin k →₀ ℝ) :=
      TopologicalSpace.induced (fun f : Fin k →₀ ℝ => (f : Fin k → ℝ)) inferInstance
    IsTopologicalAddGroup (Fin k →₀ ℝ) ∧ ContinuousSMul ℝ (Fin k →₀ ℝ) ∧
      T2Space (Fin k →₀ ℝ)) := by
  let _ : TopologicalSpace (Fin k →₀ ℝ) :=
    TopologicalSpace.induced (fun f : Fin k →₀ ℝ => (f : Fin k → ℝ)) inferInstance
  have hi : Topology.IsInducing (Finsupp.lcoeFun : (Fin k →₀ ℝ) →ₗ[ℝ] Fin k → ℝ) := ⟨rfl⟩
  refine ⟨hi.topologicalAddGroup _, hi.continuousSMul continuous_id fun {_ _} => rfl, ?_⟩
  exact (Topology.IsEmbedding.mk hi DFunLike.coe_injective).t2Space

/-- A combinatorial `n`-sphere `K` (`IsCombinatorialSphere K n`) has a homeomorphism
`|K| ≃ₜ |∂Δⁿ⁺¹|` whose map is the forward map of a PL homeomorphism
`PLEquiv K (stdSimplexBoundary (n + 1))` and whose inverse is that PL homeomorphism's inverse
map. The topology on `Fin (n + 2) →₀ ℝ` is any Hausdorff real vector topology. -/
theorem IsCombinatorialSphere.exists_homeomorph {K : SimplicialComplex ℝ E} {n : ℕ}
    [TopologicalSpace (Fin (n + 1 + 1) →₀ ℝ)] [IsTopologicalAddGroup (Fin (n + 1 + 1) →₀ ℝ)]
    [ContinuousSMul ℝ (Fin (n + 1 + 1) →₀ ℝ)] [T2Space (Fin (n + 1 + 1) →₀ ℝ)]
    (hK : K.IsCombinatorialSphere n) :
    ∃ (e : PLEquiv K (stdSimplexBoundary (n + 1)))
      (h : K.space ≃ₜ (stdSimplexBoundary (n + 1)).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun := by
  obtain ⟨e⟩ := hK
  exact ⟨e, e.toHomeomorph, rfl, rfl⟩

/-- A combinatorial `n`-ball `K` (`IsCombinatorialBall K n`) has a homeomorphism `|K| ≃ₜ |Δⁿ|`
whose map is the forward map of a PL homeomorphism `PLEquiv K (stdSimplex n)` and whose inverse
is that PL homeomorphism's inverse map. The topology on `Fin (n + 1) →₀ ℝ` is any Hausdorff real
vector topology. -/
theorem IsCombinatorialBall.exists_homeomorph {K : SimplicialComplex ℝ E} {n : ℕ}
    [TopologicalSpace (Fin (n + 1) →₀ ℝ)] [IsTopologicalAddGroup (Fin (n + 1) →₀ ℝ)]
    [ContinuousSMul ℝ (Fin (n + 1) →₀ ℝ)] [T2Space (Fin (n + 1) →₀ ℝ)]
    (hK : K.IsCombinatorialBall n) :
    ∃ (e : PLEquiv K (stdSimplex n)) (h : K.space ≃ₜ (stdSimplex n).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun := by
  obtain ⟨e⟩ := hK
  exact ⟨e, e.toHomeomorph, rfl, rfl⟩

/-- In a combinatorial `(m + 1)`-manifold `K` (`IsCombinatorialManifold K (m + 1)`) the link of
each vertex `v` has a homeomorphism `|lk {v}| ≃ₜ |∂Δᵐ⁺¹|` whose map is the forward map of a PL
homeomorphism `PLEquiv (K.link {v}) (stdSimplexBoundary (m + 1))` and whose inverse is that PL
homeomorphism's inverse map. The topology on `Fin (m + 2) →₀ ℝ` is any Hausdorff real vector
topology. -/
theorem IsCombinatorialManifold.exists_homeomorph_link [DecidableEq E]
    {K : SimplicialComplex ℝ E} {m : ℕ}
    [TopologicalSpace (Fin (m + 1 + 1) →₀ ℝ)] [IsTopologicalAddGroup (Fin (m + 1 + 1) →₀ ℝ)]
    [ContinuousSMul ℝ (Fin (m + 1 + 1) →₀ ℝ)] [T2Space (Fin (m + 1 + 1) →₀ ℝ)]
    (hK : K.IsCombinatorialManifold (m + 1)) {v : E} (hv : v ∈ K.vertices) :
    ∃ (e : PLEquiv (K.link {v}) (stdSimplexBoundary (m + 1)))
      (h : (K.link {v}).space ≃ₜ (stdSimplexBoundary (m + 1)).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun :=
  IsCombinatorialSphere.exists_homeomorph (hK.2 v hv)

/-- In a combinatorial `(m + 1)`-manifold with boundary `K`
(`IsCombinatorialManifoldWithBoundary K (m + 1)`) the link of each vertex `v` has a homeomorphism
onto `|∂Δᵐ⁺¹|` whose map is the forward map of a PL homeomorphism
`PLEquiv (K.link {v}) (stdSimplexBoundary (m + 1))`, or one onto `|Δᵐ|` whose map is the forward
map of a PL homeomorphism `PLEquiv (K.link {v}) (stdSimplex m)`; in each case the inverse is the
PL homeomorphism's inverse map. The topologies on `Fin (m + 2) →₀ ℝ` and `Fin (m + 1) →₀ ℝ` are
any Hausdorff real vector topologies. -/
theorem IsCombinatorialManifoldWithBoundary.exists_homeomorph_link [DecidableEq E]
    {K : SimplicialComplex ℝ E} {m : ℕ}
    [TopologicalSpace (Fin (m + 1 + 1) →₀ ℝ)] [IsTopologicalAddGroup (Fin (m + 1 + 1) →₀ ℝ)]
    [ContinuousSMul ℝ (Fin (m + 1 + 1) →₀ ℝ)] [T2Space (Fin (m + 1 + 1) →₀ ℝ)]
    [TopologicalSpace (Fin (m + 1) →₀ ℝ)] [IsTopologicalAddGroup (Fin (m + 1) →₀ ℝ)]
    [ContinuousSMul ℝ (Fin (m + 1) →₀ ℝ)] [T2Space (Fin (m + 1) →₀ ℝ)]
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) {v : E} (hv : v ∈ K.vertices) :
    (∃ (e : PLEquiv (K.link {v}) (stdSimplexBoundary (m + 1)))
      (h : (K.link {v}).space ≃ₜ (stdSimplexBoundary (m + 1)).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun) ∨
    ∃ (e : PLEquiv (K.link {v}) (stdSimplex m))
      (h : (K.link {v}).space ≃ₜ (stdSimplex m).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun :=
  (hK.2 v hv).imp IsCombinatorialSphere.exists_homeomorph IsCombinatorialBall.exists_homeomorph

/-- `IsCombinatorialSphere.exists_homeomorph` with the topology on `Fin (n + 2) →₀ ℝ` induced from
the product topology of `Fin (n + 2) → ℝ` by the coercion. -/
theorem IsCombinatorialSphere.exists_homeomorph_induced {K : SimplicialComplex ℝ E} {n : ℕ}
    (hK : K.IsCombinatorialSphere n) :
    (letI : TopologicalSpace (Fin (n + 1 + 1) →₀ ℝ) :=
      TopologicalSpace.induced (fun f : Fin (n + 1 + 1) →₀ ℝ => (f : Fin (n + 1 + 1) → ℝ))
        inferInstance
    ∃ (e : PLEquiv K (stdSimplexBoundary (n + 1)))
      (h : K.space ≃ₜ (stdSimplexBoundary (n + 1)).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun) := by
  let _ : TopologicalSpace (Fin (n + 1 + 1) →₀ ℝ) :=
    TopologicalSpace.induced (fun f : Fin (n + 1 + 1) →₀ ℝ => (f : Fin (n + 1 + 1) → ℝ))
      inferInstance
  obtain ⟨h₁, h₂, h₃⟩ := finsupp_induced_isHausdorffVectorTopology (n + 1 + 1)
  exact hK.exists_homeomorph

/-- `IsCombinatorialBall.exists_homeomorph` with the topology on `Fin (n + 1) →₀ ℝ` induced from
the product topology of `Fin (n + 1) → ℝ` by the coercion. -/
theorem IsCombinatorialBall.exists_homeomorph_induced {K : SimplicialComplex ℝ E} {n : ℕ}
    (hK : K.IsCombinatorialBall n) :
    (letI : TopologicalSpace (Fin (n + 1) →₀ ℝ) :=
      TopologicalSpace.induced (fun f : Fin (n + 1) →₀ ℝ => (f : Fin (n + 1) → ℝ)) inferInstance
    ∃ (e : PLEquiv K (stdSimplex n)) (h : K.space ≃ₜ (stdSimplex n).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun) := by
  let _ : TopologicalSpace (Fin (n + 1) →₀ ℝ) :=
    TopologicalSpace.induced (fun f : Fin (n + 1) →₀ ℝ => (f : Fin (n + 1) → ℝ)) inferInstance
  obtain ⟨h₁, h₂, h₃⟩ := finsupp_induced_isHausdorffVectorTopology (n + 1)
  exact hK.exists_homeomorph

/-- `IsCombinatorialManifold.exists_homeomorph_link` with the topology on `Fin (m + 2) →₀ ℝ`
induced from the product topology of `Fin (m + 2) → ℝ` by the coercion. -/
theorem IsCombinatorialManifold.exists_homeomorph_link_induced [DecidableEq E]
    {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialManifold (m + 1)) {v : E} (hv : v ∈ K.vertices) :
    (letI : TopologicalSpace (Fin (m + 1 + 1) →₀ ℝ) :=
      TopologicalSpace.induced (fun f : Fin (m + 1 + 1) →₀ ℝ => (f : Fin (m + 1 + 1) → ℝ))
        inferInstance
    ∃ (e : PLEquiv (K.link {v}) (stdSimplexBoundary (m + 1)))
      (h : (K.link {v}).space ≃ₜ (stdSimplexBoundary (m + 1)).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun) :=
  IsCombinatorialSphere.exists_homeomorph_induced (hK.2 v hv)

/-- `IsCombinatorialManifoldWithBoundary.exists_homeomorph_link` with the topologies on
`Fin (m + 2) →₀ ℝ` and `Fin (m + 1) →₀ ℝ` induced from the product topologies of
`Fin (m + 2) → ℝ` and `Fin (m + 1) → ℝ` by the coercions. -/
theorem IsCombinatorialManifoldWithBoundary.exists_homeomorph_link_induced [DecidableEq E]
    {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) {v : E} (hv : v ∈ K.vertices) :
    (letI : TopologicalSpace (Fin (m + 1 + 1) →₀ ℝ) :=
      TopologicalSpace.induced (fun f : Fin (m + 1 + 1) →₀ ℝ => (f : Fin (m + 1 + 1) → ℝ))
        inferInstance
    letI : TopologicalSpace (Fin (m + 1) →₀ ℝ) :=
      TopologicalSpace.induced (fun f : Fin (m + 1) →₀ ℝ => (f : Fin (m + 1) → ℝ)) inferInstance
    (∃ (e : PLEquiv (K.link {v}) (stdSimplexBoundary (m + 1)))
      (h : (K.link {v}).space ≃ₜ (stdSimplexBoundary (m + 1)).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun) ∨
    ∃ (e : PLEquiv (K.link {v}) (stdSimplex m))
      (h : (K.link {v}).space ≃ₜ (stdSimplex m).space),
      ⇑h = e.toFun ∧ ⇑h.symm = e.invFun) :=
  (hK.2 v hv).imp IsCombinatorialSphere.exists_homeomorph_induced
    IsCombinatorialBall.exists_homeomorph_induced

end Geometry.SimplicialComplex
