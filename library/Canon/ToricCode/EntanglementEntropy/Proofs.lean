import Canon.Lemmas.Quantum.ReducedState
import Canon.Lemmas.ToricCode.Dimensions
import Canon.Lemmas.ToricCode.RectangleEntanglement
import Canon.ToricCode.EntanglementEntropy.Proofs.RectangleBoundary
import Canon.ToricCode.EntanglementEntropy.Proofs.RectangleDisc
import Canon.ToricCode.EntanglementEntropy.Statements

/-!
# Topological entanglement entropy of the toric code: proof

The reduced state of a code vector on a rectangle is the Gram matrix of the rows of its amplitudes.
The rows depend only on the values of a potential on the perimeter, and rows with different values
are orthogonal, so the spectrum is flat with `2 ^ (n - 1)` nonzero eigenvalues.
-/

namespace ToricCode

open CategoryTheory MonoidalCategory CombinatorialMapB

attribute [local instance 10] DivisionSemiring.toSemiring Semifield.toCommSemiring

/-- Topological entanglement entropy of the toric code, proved.

Route: Levin–Wen's argument for the `ℤ/2` string-net state, a decomposition into boundary
configurations of even parity with orthogonal equal-norm parts
(`ToricCode.Rectangle.exists_flat_decomposition`), read in the dual picture: `σᶻ` closed
configurations are coboundaries on the disc (`ToricCode.Rectangle.coboundary_potential`), so the
boundary data are the `2 ^ (n - 1)` perimeter potentials modulo constants. Departures: the sites on
the boundary are not split in two but belong to the region, and every ground vector of the torus is
treated, by invariance under coboundaries; the computation of Hamma, Ionicioiu and Zanardi, to which
the source refers for the same value, is not used. The spectrum of such a Gram matrix is
`Quantum.FlatSpectrum.sum_negMulLog_eigenvalues`; the disc and its boundary path are
`ToricCode.Rectangle.nonempty_homeomorph_closedBall` and `ToricCode.Rectangle.exists_boundary_path`;
the four anyons and `D = 2` are `ToricCode.rank_category_eq_four`,
`ToricCode.quantumDimension_simpleClass` and `ToricCode.totalQuantumDimension_eq_two`. -/
theorem topologicalEntanglementEntropy_proved (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a b : ℕ)
    (ha : 1 ≤ a) (ha' : a ≤ L - 2) (hb : 1 ≤ b) (hb' : b ≤ L - 2) (v : ZMod L × ZMod L) :
    Quantum.groundSpace (hamiltonian L 1 1) = codeSpace L ∧
    codeSpace L ≠ ⊥ ∧
    (∀ e, e ∈ rectangleEdges v a b ↔
      ∀ d, (squareTorus L).edge d = e → ∃ x ≤ a, ∃ y ≤ b,
        (squareTorus L).vert d = (v.1 + (x : ZMod L), v.2 + (y : ZMod L))) ∧
    Nonempty (closedRegion (rectangleFaces v a b) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (∃ γ w, (squareTorus L).IsPath γ w w ∧ (γ.map (squareTorus L).vert).Nodup ∧
      γ.length = 2 * (a + b) ∧
      (squareTorus L).pathChain γ = ∑ p ∈ rectangleFaces v a b, (squareTorus L).dual.star p) ∧
    (∀ ψ ∈ codeSpace L, ‖ψ‖ = 1 →
      Quantum.vonNeumannEntropy (Quantum.reducedState (rectangleEdges v a b) ψ) =
        (2 * (a + b) : ℕ) * Real.log 2 - Real.log 2) ∧
    TensorCat.rank TensorCat.ToricCode.1 = 4 ∧
    (∀ c : TensorCat.SimpleClass TensorCat.ToricCode.1,
      TensorCat.quantumDimension ℂ TensorCat.ToricCode.2.2.2.2.2.2 c.out = 1) ∧
    TensorCat.totalQuantumDimension TensorCat.ToricCode.2.2.2.2.2.2 = 2 := by
  obtain ⟨i, j⟩ := v
  have hA : a + 2 ≤ L := by omega
  have hB : b + 2 ≤ L := by omega
  refine ⟨groundSpace_hamiltonian_one_eq_codeSpace L, fun h => ?_,
    Rectangle.mem_rectangleEdges_iff_forall_dart i j hA hB ha hb,
    Rectangle.nonempty_homeomorph_closedBall i j hA hB ha hb,
    Rectangle.exists_boundary_path i j hA hB ha hb, fun ψ hψ hnorm => ?_, rank_category_eq_four,
    quantumDimension_simpleClass, totalQuantumDimension_eq_two⟩
  · obtain ⟨ψ, hψ, hnorm⟩ := exists_norm_eq_one_mem_codeSpace L
    rw [h, Submodule.mem_bot] at hψ
    simp [hψ] at hnorm
  · rw [Quantum.vonNeumannEntropy_reducedState_eq_sum]
    exact Rectangle.sum_negMulLog_eigenvalues i j (a := a) (b := b) (ha := ha)
      (ha' := hA) (hb := hb) (hb' := hB)
      (Rectangle.mem_rectangleEdges_iff i j hA hB ha hb) hψ hnorm _
      (Quantum.reducedState_eq_sum _ ψ)

end ToricCode
