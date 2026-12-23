/-
The trace-preserving conditional expectations of the local observables of a quantum spin system.
-/
import Canon.Lemmas.Links3.SpinSystem.TensorMap

/-!
# Conditional expectations of the local observables

The algebra of local observables of a quantum spin system is the tensor product of the algebra of a
finite set `S` of sites and the algebra of the other sites. The identity of the first factor
tensored with the normalised trace of the second one is the conditional expectation onto the algebra
of `S` that preserves the trace.

## Main definitions

* `Published3.LocalObservables.condExp`: the conditional expectation onto the algebra of a finite
  set of sites.
-/

namespace Published3.LocalObservables

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The **conditional expectation** of the local observables onto the algebra of a finite set `S` of
sites that preserves the trace: `id ⊗ τ`, the identity at the sites in `S` tensored with the
normalised trace `M ↦ (tr M / d x) • 1` at the other sites `x`.

See more: bmns-automorphic-equivalence-within p.24
Convention: the map is defined on the union of the algebras of the finite sets of sites, before the completion, and has its values in this union. -/
noncomputable def condExp [∀ x, NeZero (d x)] (S : Finset V) :
    LocalObservables d →ₗ[ℂ] LocalObservables d :=
  tensorMap (fun x => if x ∈ S then LinearMap.id else
    ((d x : ℂ)⁻¹ • Matrix.traceLinearMap (Fin (d x)) ℂ ℂ).smulRight 1)
    fun x => by split_ifs <;> simp [NeZero.ne]

end Published3.LocalObservables
