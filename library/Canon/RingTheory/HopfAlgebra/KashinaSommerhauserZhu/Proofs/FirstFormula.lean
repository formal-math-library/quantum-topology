/-
Proof: the first formula for the indicators of a semisimple Hopf algebra.
-/
import Canon.RingTheory.HopfAlgebra.KashinaSommerhauserZhu.Statements
import Canon.Lemmas.RefHopf.FirstFormula

/-!
# The first formula: proof

* `Hopf.frobeniusSchurIndicator_eq_trace_cyclicShift_proved`
-/

open Coalgebra

namespace Hopf

variable {K H V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
  [IsSemisimpleRing H] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The cyclic shift preserves the invariants of `V^{⊗m}`, and its trace on them is the `m`-th
indicator.

Route: the coproduct of the normalised integral is symmetric, so the projection onto the
invariants given by the integral commutes with the shift, and the trace of their product
contracts the tensor factors in cyclic order
(`Hopf.frobeniusSchurIndicator_eq_trace_restrict`). -/
theorem frobeniusSchurIndicator_eq_trace_cyclicShift_proved
    (ρ : H →ₐ[K] Module.End K V) (m : ℕ) (hm : 1 ≤ m) :
    let α := (PiTensorProduct.reindex K (fun _ : Fin m => V) (finRotate m).symm).toLinearMap
    let W := ⨅ h : H, Module.End.eigenspace (tensorPowerRep ρ m h) (counit (R := K) h)
    (∀ (c : K) (h : H) x, tensorPowerRep ρ m (c • h) x = c • tensorPowerRep ρ m h x) ∧
      ∃ hα : ∀ x ∈ W, α x ∈ W,
        frobeniusSchurIndicator m ρ = LinearMap.trace K W (α.restrict hα) := by
  intro α W
  refine ⟨fun c h x => by rw [map_smul, LinearMap.smul_apply], ?_⟩
  exact frobeniusSchurIndicator_eq_trace_restrict ρ hm α
    (fun f => by simp [α, PiTensorProduct.reindex_tprod]) W
    fun x => by simp [W, Submodule.mem_iInf]

end Hopf
