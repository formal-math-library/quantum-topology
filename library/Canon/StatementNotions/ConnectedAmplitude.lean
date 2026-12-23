/-
The amplitude of all connected trivalent graphs in perturbative Chern-Simons theory.
-/
import Canon.StatementNotions.FeynmanAmplitude
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The amplitude of the connected graphs

The amplitude of perturbative Chern–Simons theory with `l` loops is the weighted sum of the Feynman
amplitudes of the connected trivalent graphs with `l` loops.

## Main definitions

* `StatementNotions.IsConnectedAmplitude`: the sum over the connected trivalent graphs.
-/

open scoped Manifold ContDiff Nat

noncomputable section

namespace StatementNotions

/-- The graph `Γ` with `V` named vertices and `N` named and directed edges is connected, and every
vertex is the end of three edges, an edge from the vertex to itself counted twice. -/
def IsConnectedTrivalent {V N : ℕ} (Γ : Fin N × Fin 2 → Fin V) : Prop :=
  (SimpleGraph.fromRel fun v w => ∃ e, Γ (e, 0) = v ∧ Γ (e, 1) = w).Connected ∧
    ∀ v, Nat.card {h // Γ h = v} = 3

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

/-- The number `r` is the **amplitude of the connected graphs** with `l` loops, `I_l^conn`, of
perturbative Chern–Simons theory around the acyclic flat connection `Θ` for the metric `g`: with
`V = 2(l-1)` and `N = 3(l-1)` it is the sum of the Feynman amplitudes `I(Γ)` of all connected
trivalent graphs `Γ` with `V` named vertices and `N` named and directed edges, edges from a vertex to
itself included, divided by `2^N 6^V V! N!`.

See more: axelrod-singer-chern-simons-perturbation p.11
Convention: for `l < 2`, outside the source's range, there is no such graph and the amplitude is zero. -/
def IsConnectedAmplitude [FiniteDimensional ℝ E] (l : ℕ) (r : ℝ) : Prop :=
  ∃ J : (Fin (3 * (l - 1)) × Fin 2 → Fin (2 * (l - 1))) → ℝ,
    (∀ Γ, IsConnectedTrivalent Γ → IsFeynmanAmplitude Θ g o B Γ (J Γ)) ∧
    r = (2 ^ (3 * (l - 1)) * 6 ^ (2 * (l - 1)) * (2 * (l - 1))! * (3 * (l - 1))! : ℝ)⁻¹ *
      ∑ᶠ (Γ) (_ : IsConnectedTrivalent Γ), J Γ

end StatementNotions

end
