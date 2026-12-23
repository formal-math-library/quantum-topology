/-
The invariance of the quantum hyperbolic state sum.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.OneTriple
import Canon.QuantumHyperbolic.StateSum.Proofs.Transport.Reduction
import Canon.SpineCalculus.HMoves.Proofs

/-!
# Invariance of the quantum hyperbolic state sum

For odd `N ≥ 3` the state sums of two charged D-triangulations of one triple, of isotopic links
with conjugate characters or of homeomorphic triples differ by a `2N`-th root of unity, and those
of one triple with trivial character by an `N`-th root of unity.

## Main results

* `SpineCalculus.pow_stateSum_eq_of_trivial`
* `QuantumHyperbolic.stateSum_invariant_proved`
-/

noncomputable section

open scoped Manifold unitInterval

namespace SpineCalculus

open Dilogarithm QuantumHyperbolic

/-- Two D-triangulations of one triple have state sums equal up to a phase. -/
theorem phaseEq_stateSum_of_isClosedManifold {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W) {L : Set W}
    (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2}
    (T T' : DTriangulation W L ρ) (N : ℕ) [NeZero N] (hN : Odd N) :
    PhaseEq N (stateSum T' N μ) (stateSum T N μ) :=
  phaseEq_stateSum
    (fun hM ν L hL hne H H' =>
      (hTriangulations_connected_by_hMoves_proved hM ν hL hne).2 L L H H'
        (Knot.AmbientIsotopic.refl L) (Knot.AmbientIsotopic.refl L))
    hW μ hL hne T T' N hN

/-- For odd `N` two D-triangulations of one triple with trivial character have state sums with
equal `N`-th powers. -/
theorem pow_stateSum_eq_of_trivial {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W) {L : Set W}
    (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (T T' : DTriangulation W L (1 : FundamentalGroup W x₀ →* PSL2)) (N : ℕ) [NeZero N]
    (hN : Odd N) : stateSum T' N μ ^ N = stateSum T N μ ^ N :=
  (rootEq_stateSum_of_trivial
    (fun hM ν L hL hne H H' =>
      (hTriangulations_connected_by_hMoves_proved hM ν hL hne).2 L L H H'
        (Knot.AmbientIsotopic.refl L) (Knot.AmbientIsotopic.refl L))
    hW μ hL hne T T' N hN).pow_eq

end SpineCalculus

namespace QuantumHyperbolic

universe u

open SpineCalculus

/-- For odd `N ≥ 3` two charged D-triangulations of one triple, their links in one ambient
isotopy class, have state sums that differ by a sign and an `N`-th root of unity.

Route: the transit lemmas for 2-3, bubble and lune moves of D-triangulations are
`SpineCalculus.TwoThreeHMove.passes`, `SpineCalculus.BubbleHMove.passes` and
`SpineCalculus.LuneHMove.passes`, over the pentagon, orthogonality and bubble identities
`SpineCalculus.Dilogarithm.reducedEntry_pentagon`, `reducedEntry_orthogonal` and
`reducedEntry_bubble`; the tetrahedral symmetry, which gives the independence of the branching, is
`SpineCalculus.TetComplex.phaseEq_cyclicSum_listing`; the independence of the charge is
`SpineCalculus.TetComplex.exists_cyclicSum_eq_of_charge`; the connectedness of triangulations with
Hamiltonian links is `SpineCalculus.hTriangulations_connected_by_hMoves_proved`.
Departures: charges are taken modulo `N`, their scalars split off
(`SpineCalculus.TetComplex.phaseEq_prod_chargeScalar`) and the residues passed along the moves
(`SpineCalculus.passes_of_isHMoveConnected`), and Neumann's lattice gives way to a count of edges
and duality (`SpineCalculus.card_edge_toTetComplex`,
`SpineCalculus.TetComplex.exists_edgeVector_eq`); cocycles are replaced by one path holonomy of
the class (`SpineCalculus.exists_pathHolonomy`) with vectors in general position at the points
(`SpineCalculus.exists_isFullOn`), the moduli being their squared brackets, so neither a cocycle
transit nor continuity is used; a change of the vector at one vertex is shown by a sweep of its
star by 2-3 and bubble moves (`SpineCalculus.passes_setPoint_toTetComplex`), in place of a chain of
quasi-regular moves of its link; the work is done in a `C¹` model in `Type`
(`SpineCalculus.exists_smoothModel`), where a step by isotopy is
`SpineCalculus.IsIsotopic.exists_passes_holonomy`; isotopic links are compared by transporting the
triangulation along the isotopy (`SpineCalculus.exists_sign_root_stateSum_of_isotopy`). -/
theorem stateSum_invariant_proved {W : Type u} [TopologicalSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W) {L L' : Set W}
    (hL : IsTameLink L) (hne : L.Nonempty) (Φ : C(W × I, W))
    (hΦ : ∀ s, IsHomeomorph fun w => Φ (w, s)) (hΦ₀ : ∀ w, Φ (w, 0) = w)
    (hΦ₁ : (fun w => Φ (w, 1)) '' L = L') {x₀ : W}
    (ρ ρ' : FundamentalGroup W x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ a, ρ' a = g * ρ a * g⁻¹)
    (T : DTriangulation W L ρ) (T' : DTriangulation W L' ρ') (N : ℕ) [NeZero N] (hN : Odd N)
    (_hN3 : 3 ≤ N) :
    ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧
      stateSum T' N μ = ε * ξ * stateSum T N μ :=
  exists_sign_root_stateSum_of_isotopy hW μ N hN
    (fun hK hne' _ _ S S' => phaseEq_stateSum_of_isClosedManifold hW μ hK hne' S S' N hN)
    hL hne Φ hΦ hΦ₀ hΦ₁ ρ ρ' hρ T T'

end QuantumHyperbolic

end
