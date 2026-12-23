/-
Proof: the spectral flow in infinite volume and its transport of ground states.
-/
import Canon.Lemmas.Quantum.Lattice.FlowConvergence
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Lemmas.Quantum.Lattice.Weights
import Canon.Quantum.Lattice.AutomorphicEquivalence.Statements

/-!
# Automorphic equivalence in infinite volume

The finite-volume flows converge on local elements because the pieces of their generators converge
and are uniformly small far away; the limit cocycle transports the limits of low-energy states.
-/

open Filter Topology Set MeasureTheory LatticeDynamics
open Quantum.SpectralFlow
open scoped CStarAlgebra

namespace Quantum.Lattice

/-- The spectral flow in infinite volume carries the low-energy limit states.

Route: the source's thermodynamic limit of the flows is `Quantum.Lattice.exists_limit_flow`, from
`LatticeDynamics.exists_norm_flow_sub_le` and `LatticeDynamics.exists_limit_automorphisms`; the
Lieb–Robinson bound of the flow on which it rests is
`LatticeDynamics.exists_norm_commutator_flow_le`; its relation between the spectral subspaces in
finite volume is `LatticeDynamics.spectralFlow_conj_gapProjection`; its lemma on states and
converging automorphisms is `LatticeDynamics.tendsto_functional_apply`, used in
`Quantum.Lattice.bijOn_comp_limitStates` and `Quantum.Lattice.bijOn_limit_flow`; its weight function
is `Quantum.SpectralFlow.exists_inverting_weight_decay`; the ground-state property is
`Quantum.Lattice.isGroundState_of_mem_limitStates`; the quasi-local algebra is built on
square-summable functions of configurations. -/
theorem exists_limit_spectralFlow_bijOn_limitStates_proved (ν : ℕ) (hν : 1 ≤ ν) (d : ℕ) (hd : 2 ≤ d)
    (Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => d) X)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hrange : ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
      (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ s X = 0)
    (hdiff : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (hbd : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
      ‖Φ s X‖ ≤ C ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C)
    (Λ : ℕ → Finset (Fin ν → ℤ)) (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n)
    (γ : ℝ) (hγ : 0 < γ) (μ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (hμ : ∀ n, ContinuousOn (μ n) (Icc 0 1)) (hε : ∀ n, 0 ≤ ε n)
    (hε' : Tendsto ε atTop (𝓝 0))
    (hgap : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      sInf (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) ≤ μ n s ∧
      μ n s ≤ sInf (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) + ε n ∧
      Disjoint (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) (Ioo (μ n s) (μ n s + γ))) :
    (∃ W : ℝ → ℝ, (∀ t, W (-t) = -W t) ∧ MeasureTheory.Integrable W ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
      ∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * Real.exp (-c * |t| / Real.log (2 + |t|) ^ 2)) ∧
    (∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => d) X →⋆ₐ[ℂ] A),
        IsQuasiLocalAlgebra (fun _ => d) ι) ∧
    ∀ W : ℝ → ℝ, (∀ t, W (-t) = -W t) → MeasureTheory.Integrable W →
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) →
      (∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * Real.exp (-c * |t| / Real.log (2 + |t|) ^ 2)) →
    ∀ (A : Type) [CStarAlgebra A]
      (ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => d) X →⋆ₐ[ℂ] A)
      (hι : IsQuasiLocalAlgebra (fun _ => d) ι),
    ∀ D : ∀ n, ℝ → VolumeOp (fun _ => d) (Λ n),
      (∀ n s, D n s = generator W (volumeHamiltonian (Φ s) (Λ n))
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) (Λ n))) →
    (∃ U : ∀ n, ℝ → ℝ → VolumeOp (fun _ => d) (Λ n),
      ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) ∧
    (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ U V, IsPropagator (D n) s U → IsPropagator (D n) s V →
      EqOn U V (Icc 0 1)) ∧
    ∀ U : ∀ n, ℝ → ℝ → VolumeOp (fun _ => d) (Λ n),
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) →
    (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      U n s t ∈ unitary (VolumeOp (fun _ => d) (Λ n))) ∧
    ∀ S : ℝ → Set (A →ₗ[ℂ] ℂ),
      (∀ s, S s = limitStates hι (Φ s) Λ fun n => Iic (μ n s)) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ ω ∈ S s, IsGroundState ι (Φ s) ω) ∧
    ∃ α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ a : A, TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) =>
            flow (-W) (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) p.1 p.2 a)
        (fun p => α p.1 p.2 a) atTop (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ a, α s s a = a) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
        α s t a = α s r (α r t a)) ∧
      (∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        BijOn (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ (α 0 s).toAlgEquiv.toLinearMap) (S 0) (S s) := by
  refine ⟨exists_inverting_weight_decay hγ, exists_isQuasiLocalAlgebra _ fun _ =>
      one_le_two.trans hd,
    ?_⟩
  intro W hWo hWi hWF hdec A _ ι hι D hD
  obtain ⟨R, hrange⟩ := hrange
  obtain ⟨C, hbd⟩ := hbd
  have hΦ : IsAdmissibleFamily dist R C Φ :=
    ⟨hsa, hrange, hdiff, fun s hs X => (hbd s hs X).1, fun s hs X => (hbd s hs X).2⟩
  obtain ⟨K, -, η, hη, hWdec⟩ := exists_exp_neg_le_of_log_two_add hdec
  choose V hV1 hVu hV hVm hVc hVprop using fun n => exists_flowPropagator hΦ (Λ n) hWi
  refine ⟨⟨V, fun n s hs => (hVprop n (D n) (hD n)).1 s hs⟩, fun n s hs U₁ U₂ h₁ h₂ t ht => ?_,
    fun U hU => ?_⟩
  · rw [(hVprop n (D n) (hD n)).2 s hs U₁ h₁ t ht, (hVprop n (D n) (hD n)).2 s hs U₂ h₂ t ht]
  obtain ⟨hUu, α, hlim, hid, hcocycle, hcont⟩ :=
    exists_limit_flow hΦ hι hΛ hΛ' hWi hWo hη hWdec hD hU
  have hflow : ∀ n, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ a,
      star (ι (Λ n) (U n p.1 p.2)) * a * ι (Λ n) (U n p.1 p.2) =
        flow (-W) (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) p.1 p.2 a := fun n p hp a => by
    refine (flow_neg_eq_conj ((hU n p.1 hp.1).map (ι (Λ n))) (fun r hr => ?_) hp.2 a).symm
    let L : VolumeOp (fun _ => d) (Λ n) →L[ℝ] A :=
      { (ι (Λ n)).toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous (ι (Λ n)) }
    have hder := L.hasFDerivAt.comp_hasDerivWithinAt r
      (hΦ.hasDerivWithinAt_volumeHamiltonian (Λ n) hr)
    have hder' : derivWithin (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) (Icc 0 1) r =
        ι (Λ n) (volumeHamiltonian (derivInteraction Φ r) (Λ n)) :=
      hder.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
    rw [hder', hD n r, generator_eq_smearedEvolution, generator_eq_smearedEvolution]
    exact map_smearedEvolution (ι (Λ n)) hWi (hΦ.isSelfAdjoint_volumeHamiltonian (Λ n) hr) _
  refine ⟨hUu, fun S hS => ⟨fun s hs ω hω => ?_,
    α, fun a => (hlim a).congr (.of_forall fun n p hp => hflow n p hp a), hid, hcocycle, hcont,
    fun s hs => ?_⟩⟩
  · rw [hS s] at hω
    exact hΦ.isGroundState_of_mem_limitStates hι hs hΛ hΛ' (fun n => (hgap n s hs).1)
      (fun n => (hgap n s hs).2.1) hε' hω
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [hS 0, hS s]
  refine bijOn_limit_flow hι (Φ := Φ) hγ hWi hWF
    (H' := fun n r => volumeHamiltonian (derivInteraction Φ r) (Λ n)) (μ := μ)
    (fun n r hr => hΦ.isSelfAdjoint_volumeHamiltonian (Λ n) hr)
    (fun n r hr => hΦ.isSelfAdjoint_derivHamiltonian (Λ n) hr)
    (fun n r hr => hΦ.hasDerivWithinAt_volumeHamiltonian (Λ n) hr) hμ
    (fun n r hr => (hgap n r hr).2.2) (U := fun n => U n 0) (fun n => ?_)
    (fun n r hr => hUu n 0 h0 r hr) hs (α 0 s)
    fun a => (hlim a).tendsto_at (x := (0, s)) ⟨h0, hs⟩
  have h := hU n 0 h0
  rwa [show D n = fun r => generator W (volumeHamiltonian (Φ r) (Λ n))
    (volumeHamiltonian (derivInteraction Φ r) (Λ n)) from funext (hD n)] at h

end Quantum.Lattice
