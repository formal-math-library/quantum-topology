/-
The smooth part of the propagator of perturbative Chern-Simons theory on the diagonal.
-/
import Canon.Gauge.AdjointForm
import Canon.Manifold.DiagonalBlowup

/-!
# The smooth part of the propagator on the diagonal

The propagator `L` of an acyclic flat connection is a two-form on the pairs of distinct points of
`M` with values in `ad P ⊠ ad P`.  It is singular at the diagonal, but it extends smoothly to the
blow-up of the diagonal, whose boundary is the bundle of the directions at the points of `M`.
There it is a real form times the identity of `ad P` plus a form `ρ` on `M` with values in
`ad P ⊗ ad P`.  With `ρ` a copy of `L` can be put on an edge from a vertex of a graph to itself.

## Main definitions

* `StatementNotions.HasSmoothPartOnDiagonal`: the form `ρ` is the smooth part of the propagator `L`.
* `Gauge.IsSelfLoopContraction`: the form `J` is what an edge from a vertex to itself carries.
-/

open Gauge MulOpposite
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]

namespace StatementNotions

/-- The polar coordinates `(z, r, u)`, in the chart at `x₀`, of the pairs of points of `U` and of
the directions at its points, where `r = 0`. -/
def pairDomain (x₀ : M) (U : Set M) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ Manifold.polarDomain x₀ ∧ (extChartAt (𝓡 3) x₀).symm (Manifold.polarMap q).1 ∈ U ∧
    (extChartAt (𝓡 3) x₀).symm (Manifold.polarMap q).2 ∈ U}

/-- Let `L` be the propagator of the flat connection `Θ` for the invariant inner product `B` and
some metric of the closed manifold `M`: a two-form on the pairs of distinct points of `M` with
values in `ad P ⊠ ad P`.  The two-form `ρ` on `M` with values in `ad P ⊗ ad P` is the **smooth part
of `L` on the diagonal**: it is smooth, the propagator extends smoothly to the blow-up of the
diagonal, and the restriction of the extension to the boundary, the bundle of the directions at the
points of `M`, is a smooth real form `μ` times the identity of `ad P` plus the pull-back of `ρ`.
The form `μ` is read at the nonzero tangent vectors `u`.

See more: axelrod-singer-chern-simons-perturbation p.8
Convention: `ad P ⊗ ad P` is paired by `B`, so the identity is `B`; its forms are equivariant families over `P`, read in parallel sections, the blow-up as `(z, z + r u)`, `r ≥ 0`; as in the source `ρ` is determined up to a real form times `B`; outside the source, other `B` have none and `Θ` may be non-acyclic. -/
def HasSmoothPartOnDiagonal {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
    (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  (∃ (_ : T2Space M) (_ : CompactSpace M), ∃ g o, IsPropagatorKernel Θ g o B L) ∧
  (∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
    ρ (op a • p) v ξ ζ = ρ p v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ)) ∧
  ∀ x₀ : M, ∃ μ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ μ {q | q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ q.2 ≠ 0} ∧
    ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s →
      let σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ) := Manifold.formInChartB (𝓡 3) x₀ fun x => ρ (s x)
      ContDiffOn ℝ ∞ σ ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U) ∧
      ∃ F : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
          (EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
            (E →L[ℝ] E →L[ℝ] ℝ),
        ContDiffOn ℝ ∞ F (pairDomain x₀ U) ∧
        (∀ q ∈ pairDomain x₀ U, 0 < q.2.1 →
          F q = Manifold.polarPullback x₀ (kernelSectionForm L s s) q) ∧
        ∀ z u, (z, 0, u) ∈ pairDomain x₀ U →
          ∀ (v w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
            F (z, 0, u) ![(v.1, 0, v.2), (w.1, 0, w.2)] ξ ζ =
              μ (z, u) ![v, w] * B ξ ζ + σ z ![v.1, w.1] ξ ζ

end StatementNotions

namespace Gauge

/-- The **self-loop contraction** of the propagator `L` of the flat connection `Θ` is the two-form
`J` on `M` with values in `Λ²(ad P)` that an edge from a vertex of a graph to itself carries: the
contraction `L_ab(x, x) j^a ∧ j^b = ρ_ab(x, x) j^a ∧ j^b` of the smooth part `ρ` of `L` on the
diagonal with an orthonormal basis `j^a` of `ad P`.  The singular part of `L` is symmetric in the
indices `a` and `b` and makes no contribution.

See more: axelrod-singer-chern-simons-perturbation p.10 ; axelrod-singer-chern-simons-perturbation p.9
Convention: `J` lives on `M`, before its pull-back to the copy of `M` in `M^V` that belongs to the vertex; by the invariant inner product `B` an element of `Λ²(ad P)` is an alternating form on the fibre, `j^a ∧ j^b` being `(ξ, ζ) ↦ ξ_a ζ_b - ξ_b ζ_a`; a form with values in `Λ²(ad P)` is an equivariant family over the points of `P`; diagonal values of `L` play no part. -/
def IsSelfLoopContraction {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
    (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) : Prop :=
  ∃ ρ, StatementNotions.HasSmoothPartOnDiagonal Θ B L ρ ∧
    ∀ p v ξ ζ, J p v ![ξ, ζ] = ρ p v ξ ζ - ρ p v ζ ξ

end Gauge

end
