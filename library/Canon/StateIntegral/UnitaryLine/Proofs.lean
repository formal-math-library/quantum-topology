import Canon.StateIntegral.UnitaryLine.Statements
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Canon.Lemmas.StateIntegral.OperatorPentagon

/-!
# Proof of the pentagon identity on a Heisenberg pair
-/

noncomputable section

open Complex
open scoped LinearPMap Real

/-- The pentagon identity of Faddeev's quantum dilogarithm on a Heisenberg pair.

Route: through Fourier transforms. The scalar input is the analogue of Ramanujan's summation formula
for Faddeev's function, a beta integral which Andersen and Kashaev quote as a computation by
residues; here it is `StateIntegral.betaIntegral_eq`, proved by a difference equation and
Liouville's theorem, and it gives the identity of the regularised function
(`StateIntegral.regularised_pentagon`). Smeared operators are Bochner integrals along the two
groups, and the regularisation is removed by strong limits (`StateIntegral.operator_pentagon`).
Unitarity is `StateIntegral.norm_faddeevPhi_real` with the functional calculus; essential
self-adjointness of the sum is Stone's theorem (`UnitaryGroup.isSelfAdjoint_generator`) with the
core lemma `UnitaryGroup.exists_approx_weyl_sum`. Departure: the rigorous proof that the sources
refer to is Woronowicz's, through the quantum exponential function of unbounded operators; neither
that nor the Stone–von Neumann theorem is used. -/
theorem faddeevPhi_pentagon_heisenbergPair_proved {b : ℝ} (hb : 0 < b) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {P X : ℝ → H →L[ℂ] H} (h : IsHeisenbergPair P X) :
    (Continuous fun x : ℝ => faddeevPhi b x) ∧ (∀ x : ℝ, ‖faddeevPhi b x‖ = 1) ∧
      (∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (U : ℝ → K →L[ℂ] K) (hU : UnitaryGroup U),
        hU.functionalCalculus (faddeevPhiLine b) ∈ unitary (K →L[ℂ] K)) ∧
      h.fst.functionalCalculus (faddeevPhiLine b) ∈ unitary (H →L[ℂ] H) ∧
      h.snd.functionalCalculus (faddeevPhiLine b) ∈ unitary (H →L[ℂ] H) ∧
      (UnitaryGroup.generator P + UnitaryGroup.generator X).IsEssentiallySelfAdjoint ∧
      (∃ S : ℝ → H →L[ℂ] H, UnitaryGroup S ∧
        UnitaryGroup.generator S =
          (UnitaryGroup.generator P + UnitaryGroup.generator X).closure) ∧
      ∀ (S : ℝ → H →L[ℂ] H) (hS : UnitaryGroup S),
        UnitaryGroup.generator S =
            (UnitaryGroup.generator P + UnitaryGroup.generator X).closure →
          hS.functionalCalculus (faddeevPhiLine b) ∈ unitary (H →L[ℂ] H) ∧
            h.fst.functionalCalculus (faddeevPhiLine b) *
                h.snd.functionalCalculus (faddeevPhiLine b) =
              h.snd.functionalCalculus (faddeevPhiLine b) *
                hS.functionalCalculus (faddeevPhiLine b) *
                h.fst.functionalCalculus (faddeevPhiLine b) := by
  have hphi : faddeevPhiLine b = StateIntegral.phiReal hb := by
    ext x
    simp [faddeevPhiLine, hb.ne', StateIntegral.phiReal_apply]
  have hweyl : ∀ s t v, P s (X t v) = exp (I * s * t / (2 * π)) • X t (P s v) := fun s t v => by
    have h1 := DFunLike.congr_fun (h.weyl s t) v
    simp only [mul_apply_eq_comp, smul_apply] at h1
    rw [h1]
    congr 2
    push_cast
    ring
  have hW := StateIntegral.weylSum_unitaryGroup h.fst h.snd hweyl
  have hcl := h.fst.closure_add_generator h.snd (1 / (2 * π))
    (fun s t v => by
      rw [hweyl]
      congr 2
      push_cast
      ring) hW fun t v => by
        simp only [StateIntegral.weylSum, smul_apply, ContinuousLinearMap.comp_apply, hweyl,
          smul_smul, ← exp_add]
        congr 2
        push_cast
        ring
  simp only [UnitaryGroup.functionalCalculus_eq_calculus]
  refine ⟨StateIntegral.continuous_faddeevPhi_real hb, StateIntegral.norm_faddeevPhi_real hb,
    fun _ _ _ _ _ hU => hphi ▸ StateIntegral.calculus_phiReal_mem_unitary hU hb,
    hphi ▸ StateIntegral.calculus_phiReal_mem_unitary h.fst hb,
    hphi ▸ StateIntegral.calculus_phiReal_mem_unitary h.snd hb, ⟨hcl.1, ?_⟩,
    ⟨_, hW, hcl.2.symm⟩, fun S hS hgen => ?_⟩
  · rw [hcl.2]
    exact hW.isSelfAdjoint_generator'
  · have hSW := hS.eq_of_generator_eq hW (hgen.trans hcl.2)
    subst hSW
    rw [hphi]
    exact ⟨StateIntegral.calculus_phiReal_mem_unitary hS hb,
      StateIntegral.operator_pentagon hb h.fst h.snd hweyl⟩
