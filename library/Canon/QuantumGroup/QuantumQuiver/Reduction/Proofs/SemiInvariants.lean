/-
Quantum Frobenius maps the classical semi-invariants into the quantum ones, without hypotheses.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantImage
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.QuantumGroup.QuantumQuiver.Proofs.GlFrobenius

/-!
# `Fr` maps `S` into `R`

* `ShortProofs.QuiverReduction.frobeniusEmbedding_mem_semiInvariants'`: the inclusion, with the
  two inputs of `frobeniusEmbedding_mem_semiInvariants` supplied.
-/

noncomputable section

open QuantumGroup ReductiveDatum

namespace ShortProofs.QuiverReduction

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] [Fintype Q.I₀] {d : Q.I₀ → ℕ} {ℓ : ℕ}

/-- **Quantum Frobenius maps semi-invariants of weight `θ ^ m` to semi-invariants of weight
`θ ^ m`.** -/
theorem frobeniusEmbedding_mem_semiInvariants' (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ} {m : ℕ}
    {z : FramedCoordinateRing ℂ Q d}
    (hz : z ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m) :
    frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m :=
  frobeniusEmbedding_mem_semiInvariants hℓ hℓ1 hq
    (fun w => isQuantumFrobenius_quantumFrobenius_gl (d w) hℓ hℓ1 hq)
    (fun _ hy => QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hy) hz

end ShortProofs.QuiverReduction
