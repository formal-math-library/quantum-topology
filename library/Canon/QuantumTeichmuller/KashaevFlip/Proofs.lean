/-
Proof of unitarity and the pentagon relation of Kashaev's flip operator.
-/
import Canon.Lemmas.QuantumTeichmuller.KashaevFlip
import Canon.QuantumTeichmuller.KashaevFlip.Statements

/-!
# Proof of the statements on Kashaev's flip operator
-/

noncomputable section

namespace Kashaev

open MeasureTheory Schrodinger Complex
open scoped LinearPMap

/-- Unitarity and the pentagon relation of Kashaev's flip operator.

Route: the page states unitarity without proof and cites Faddeev for the function. The flip is
unitary because the quantum dilogarithm has absolute value one on the real line
(`StateIntegral.norm_faddeevPhi_real`), so that its functional calculus is unitary
(`StateIntegral.calculus_phiReal_mem_unitary`), and the shears are (`Kashaev.shear_mem_unitary`).
The pentagon is reduced, as by Kashaev, to that of the quantum dilogarithm: the shears satisfy the
pentagon by themselves (`Kashaev.shear_pentagon`); moving them to the left conjugates the arguments
of the dilogarithms to `a`, `a + e`, `e` for the Weyl pair of the adjacent flips
(`Kashaev.flipGroup_weyl`), where `StateIntegral.operator_pentagon` applies. That theorem of
Faddeev, Kashaev and Volkov comes from Ramanujan's beta integral (`StateIntegral.betaIntegral_eq`),
which gives the Fourier transform of the quantum dilogarithm
(`StateIntegral.integral_regPhi_mul_exp`) and the pentagon of these transforms
(`StateIntegral.regularised_pentagon`). Essential self-adjointness is the core criterion for the
smooth functions of compact support, which the flip group preserves
(`UnitaryGroup.closure_eq_generator_of_invariant`), with Stone's theorem
(`UnitaryGroup.isSelfAdjoint_generator'`). -/
theorem flip_unitary_and_pentagon_proved {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) :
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
        flip b hij * flip b hik * flip b hjk = flip b hjk * flip b hij := by
  have hphi : faddeevPhiLine b = StateIntegral.phiReal hb := by
    ext x
    simp [faddeevPhiLine, hb.ne', StateIntegral.phiReal_apply]
  refine ⟨StateIntegral.norm_faddeevPhi_real hb,
    fun _ _ _ _ _ hU => by
      rw [hU.functionalCalculus_eq_calculus, hphi]
      exact StateIntegral.calculus_phiReal_mem_unitary hU hb,
    fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · obtain ⟨hcl, hgen⟩ := closure_flipArgument hij
    refine ⟨commute_momentumGroup_positionGroup hij,
      ⟨hcl, hgen ▸ (unitaryGroup_flipGroup hij).isSelfAdjoint_generator'⟩, hgen.symm, ?_⟩
    refine mul_mem (shear_mem_unitary hij) ?_
    rw [map_star, hphi, UnitaryGroup.functionalCalculus_eq_calculus]
    exact Unitary.star_mem
      (StateIntegral.calculus_phiReal_mem_unitary (unitaryGroup_flipGroup hij) hb)
  · exact flip_pentagon hb hij hik hjk

end Kashaev
