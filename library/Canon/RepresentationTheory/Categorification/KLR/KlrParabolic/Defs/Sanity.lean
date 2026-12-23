import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic.Defs

noncomputable section

open QuiverHecke TensorProduct

namespace KLR.KlrParabolic.Defs.Sanity

open SimpleGraph

variable {I : Type*}

/-- The empty sequence lies in `Seq(0)`. -/
theorem mem_seq_zero : (fun a : Fin (0 : I →₀ ℕ).degree => (a.elim0 : I)) ∈ KLR.seq _ 0 := by
  have : IsEmpty (Fin (0 : I →₀ ℕ).degree) := ⟨fun a => a.elim0⟩
  change Finset.univ.val.map _ = _
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, map_zero]

/-- `Seq(0)` is the one empty sequence. -/
theorem seq_zero_toFinset :
    (KLR.seq_finite (0 : I →₀ ℕ).degree (0 : I →₀ ℕ)).toFinset = {fun a => a.elim0} := by
  ext i
  rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
  exact ⟨fun _ => funext fun a => a.elim0, fun hi => hi ▸ mem_seq_zero⟩

end KLR.KlrParabolic.Defs.Sanity
