/-
Unitarity and the pentagon relation of Kashaev's flip operator.
-/
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.QuantumTeichmuller.KashaevFlip

/-!
# Statements on Kashaev's flip operator
-/

noncomputable section

namespace Kashaev

open MeasureTheory Schrodinger
open scoped LinearPMap

/-- For real `b > 0` and `N ≥ 2`: the function `Φ_b` has modulus one on the line, so that `Φ_b(A)`
is unitary for every self-adjoint `A`, the generator of a unitary group; for `i ≠ j` the
operators `p_i` and `q_j` commute strongly, `q_i + p_j - q_j` is essentially self-adjoint on the
Schwartz space with the flip group as the group of its closure, and `T i j` is unitary; for
pairwise distinct `i`, `j`, `k` the pentagon relation holds.

Catalogue: qt-thm-w-unitarity-and-pentagon-relation-for-kashaev-s-fl
First proved or stated (we believe): Kashaev (1998), Quantization of Teichmüller spaces and the quantum dilogarithm [flip operators]; Kashaev (1998), Liouville central charge in quantum Teichmüller theory [additive form and pentagon relation stated]. -/
theorem flip_unitary_and_pentagon {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) :
    (∀ x : ℝ, ‖Complex.faddeevPhi b x‖ = 1) ∧
      (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (U : ℝ → H →L[ℂ] H) (hU : UnitaryGroup U),
        hU.functionalCalculus (Complex.faddeevPhiLine b) ∈ unitary (H →L[ℂ] H)) ∧
      (∀ (i j : Fin N) (hij : i ≠ j),
        (∀ s t : ℝ, Commute (momentumGroup i s) (positionGroup j t)) ∧
          (flipArgument i j).IsEssentiallySelfAdjoint ∧
          UnitaryGroup.generator (flipGroup i j) = (flipArgument i j).closure ∧
          flip b hij ∈ unitary (Lp ℂ 2 (volume : Measure (Fin N → ℝ)) →L[ℂ]
            Lp ℂ 2 (volume : Measure (Fin N → ℝ)))) ∧
      ∀ (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
        flip b hij * flip b hik * flip b hjk = flip b hjk * flip b hij :=
  sorry

end Kashaev
