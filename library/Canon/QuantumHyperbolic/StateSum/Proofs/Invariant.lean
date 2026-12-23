/-
The quantum hyperbolic invariant.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Invariance

/-!
# The quantum hyperbolic invariant

Triples have charged D-triangulations, and the state sums of these are equal up to `2N`-th roots of
unity.  So they define an invariant of the triple.

## Main result

* `QuantumHyperbolic.exists_quantumHyperbolicInvariant_proved`
-/

noncomputable section

open scoped Manifold unitInterval

namespace QuantumHyperbolic

universe u

open SpineCalculus

/-- The quantum hyperbolic invariant `H_N (W, L, ρ)`: triangulations exist, and their state sums
are equal up to `2N`-th roots of unity, also across orientation-preserving homeomorphisms of
triples.

Route: existence is `QuantumHyperbolic.exists_dTriangulation_proved`; the state sums of one triple
agree up to a phase by `SpineCalculus.phaseEq_stateSum_of_isClosedManifold`, over the transit lemmas
for 2-3, bubble and lune moves (`SpineCalculus.TwoThreeHMove.passes`,
`SpineCalculus.BubbleHMove.passes`, `SpineCalculus.LuneHMove.passes`), which rest on the pentagon,
bubble and orthogonality identities (`SpineCalculus.Dilogarithm.reducedEntry_pentagon`,
`SpineCalculus.Dilogarithm.reducedEntry_bubble`,
`SpineCalculus.Dilogarithm.reducedEntry_orthogonal`), the tetrahedral symmetry, which gives the
independence of the branching (`SpineCalculus.TetComplex.phaseEq_cyclicSum_listing`), the
independence of the charge (`SpineCalculus.TetComplex.exists_cyclicSum_eq_of_charge`), and the
connectedness of triangulations with Hamiltonian links
(`SpineCalculus.hTriangulations_connected_by_hMoves_proved`); a homeomorphism carries a
triangulation to one with the same state sum (`SpineCalculus.stateSum_imageDTriangulation`).
Departures: charges are taken modulo `N`, their scalars split off
(`SpineCalculus.TetComplex.phaseEq_prod_chargeScalar`), and Neumann's lattice gives way to a count
of edges and duality (`SpineCalculus.card_edge_toTetComplex`,
`SpineCalculus.TetComplex.exists_edgeVector_eq`); cocycles are replaced by one path holonomy of the
class (`SpineCalculus.exists_pathHolonomy`) with vectors in general position at the points
(`SpineCalculus.exists_isFullOn`), and a change of the vector at one vertex is shown by a sweep of
its star by 2-3 and bubble moves (`SpineCalculus.passes_setPoint_toTetComplex`); the work is done in
a `C¹` model in `Type` (`SpineCalculus.exists_smoothModel`). -/
theorem exists_quantumHyperbolicInvariant_proved {W W' : Type u} [TopologicalSpace W]
    [TopologicalSpace W'] [ConnectedSpace W] [ConnectedSpace W']
    (hW : TopManifold.IsClosedManifold 3 W) (hW' : TopManifold.IsClosedManifold 3 W')
    (μ : TopManifold.ROrientation ℤ 3 W) (μ' : TopManifold.ROrientation ℤ 3 W')
    {L : Set W} {L' : Set W'} (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (N : ℕ) [NeZero N] (hN : Odd N) (_hN3 : 3 ≤ N) :
    Nonempty (DTriangulation W L ρ) ∧
      (∀ T₁ T₂ : DTriangulation W L ρ,
        (∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T₂ N μ = ξ * stateSum T₁ N μ) ∧
          stateSum T₂ N μ ^ (2 * N) = stateSum T₁ N μ ^ (2 * N)) ∧
      ∀ f : W ≃ₜ W', IsOrientationPreserving μ μ' f →
        f '' L = L' →
        ∀ ρ' : FundamentalGroup W' (f x₀) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
          (∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ a,
            ρ a = g * ρ' (FundamentalGroup.map ⟨f, f.continuous⟩ x₀ a) * g⁻¹) →
          ∀ (T : DTriangulation W L ρ) (T' : DTriangulation W' L' ρ'),
            (∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T' N μ' = ξ * stateSum T N μ) ∧
              stateSum T' N μ' ^ (2 * N) = stateSum T N μ ^ (2 * N) :=
  exists_invariant_of_phaseEq hW hW' μ μ' N
    (fun hK hne' _ _ S S' => phaseEq_stateSum_of_isClosedManifold hW μ hK hne' S S' N hN)
    (fun hK hne' _ _ S S' => phaseEq_stateSum_of_isClosedManifold hW' μ' hK hne' S S' N hN)
    hL hne ρ

end QuantumHyperbolic

end
