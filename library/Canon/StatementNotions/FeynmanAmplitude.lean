/-
The Feynman amplitude of a graph in perturbative Chern-Simons theory.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.StatementNotions.FeynmanRules
import Canon.StatementNotions.SmoothPartOnDiagonal

/-!
# The Feynman amplitude of a graph

Let `L` be the propagator of an acyclic flat connection and `ρ` its smooth part on the diagonal.
The Feynman amplitude of a trivalent graph is the integral over the configurations of its vertices
of the form made of a copy of `L` on each edge, an edge from a vertex to itself carrying `ρ`, and
contracted with the structure constants at the vertices.

A graph with named and directed edges `e` and named vertices is given by the map `Γ` from the ends
of the edges to the vertices: the edge `e` goes from `Γ (e, 0)` to `Γ (e, 1)`.

## Main definitions

* `StatementNotions.feynmanIntegrand`: the integrand.
* `StatementNotions.IsFeynmanAmplitude`: the number `I(Γ)`.
-/

open Gauge Module
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

section Integrand

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {N : ℕ}

/-- The value on the frame `u` of `M^V` at the configuration `x` of the form of top degree that the
contractions at the vertices make of the product over the edges `e` of the forms
`L_ab(x_i, x_j) j^a_(i) j^b_(j)`, where `e` goes from `i` to `j`. -/
def feynmanIntegrand (B : LinearMap.BilinForm ℝ E) (T : Basis (Fin N) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) {n : ℕ} (Γ : Fin (3 * n) × Fin 2 → Fin (2 * n)) (x : Fin (2 * n) → M)
    (u : Fin (2 * n) × Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (3 * n) × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    totalTrace I G B T (List.ofFn fun e : Fin (3 * n) => edgeForm T L ρ q x (Γ (e, 0)) (Γ (e, 1))
      (frameVector u (σ (e, 0))) (frameVector u (σ (e, 1)))).prod

end Integrand

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) (B : LinearMap.BilinForm ℝ E)

/-- The number `r` is the **Feynman amplitude** `I(Γ)` of the graph `Γ` with `2n` named vertices
and `3n` named and directed edges, around the acyclic flat connection `Θ` for the metric `g` and the
invariant inner product `B`: the integral over `M^(2n)` of the form made of a copy of the propagator
on each edge, with its smooth part on the diagonal on an edge from a vertex to itself, contracted
with the structure constants at one vertex after the other.

See more: axelrod-singer-chern-simons-perturbation p.11
See more: axelrod-singer-chern-simons-perturbation p.10
See more: axelrod-singer-chern-simons-perturbation p.9
Convention: written out in any orthonormal basis and at any points of the fibres, which do not matter; `M^(2n)` is oriented as a product; the integral converges absolutely over the configurations of distinct points. -/
def IsFeynmanAmplitude [FiniteDimensional ℝ E] {n : ℕ} (Γ : Fin (3 * n) × Fin 2 → Fin (2 * n))
    (r : ℝ) : Prop :=
  (B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) ∧ IsAcyclic Θ ∧
    (∃ L ρ, IsPropagatorKernel Θ g o B L ∧ HasSmoothPartOnDiagonal Θ B L ρ) ∧
    ∀ L ρ, IsPropagatorKernel Θ g o B L → HasSmoothPartOnDiagonal Θ B L ρ →
      ∀ T : Basis (Fin (finrank ℝ E)) ℝ E, (∀ a b, B (T a) (T b) = if a = b then 1 else 0) →
        ∀ q : M → P.E, (∀ x, P.proj (q x) = x) →
          Jacobi.Diagram.IsIntegralOverConfigurations o (feynmanIntegrand I B T L ρ q Γ) r

end StatementNotions

end
