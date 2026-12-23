/-
The bar involution of the Drinfeld–Jimbo quantum group over `ℚ(q)`.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.BarField
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.UqBar

/-!
# The bar involution `ψ` of a quantum group

Let `U` be the Drinfeld–Jimbo quantum group over the field `ℚ(q)`, with generators `E_i`, `F_i`
and `K_μ`, the `μ` running over the group `Λ` of the lattice data.  The field `ℚ(q)` has the
involution `f ↦ f̄` with `q̄ = q⁻¹`.  Lusztig's bar involution `ψ` of `U` is the antilinear ring
involution that fixes the `E_i` and `F_i` and exchanges `K_μ` with `K_{-μ}`.

## Main definitions

* `QuantumGroup.Uq.barInvolution`: the bar involution `ψ` of `U`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- Lusztig's bar involution `ψ` of the Drinfeld–Jimbo quantum group `U` over `ℚ(q)` for the
lattice data `R`, whose group `Λ` indexes the generators `K_μ`: the ring endomorphism of `U` with
`ψ (ψ x) = x` for all `x` that is antilinear over `ℚ(q)`, that is `ψ (f • x) = f̄ • ψ x` for the
field involution `f ↦ f̄` with `q̄ = q⁻¹`, that fixes the generators `E_i` and `F_i`, and that
sends `K_μ` to `K_{-μ}`.  Exactly one ring endomorphism of `U` has these properties
(`QuantumGroup.Uq.existsUnique_bar`), since the `E_i`, `F_i` and `K_μ` generate `U`; being its
own inverse, `ψ` is a ring automorphism.

See more: khovanov-lauda-iii p.8
Convention: the field `ℚ(q)` is `RatFunc ℚ` and `q` its indeterminate; the quantum group is `Uq` for any Cartan datum and any lattice data. -/
noncomputable def barInvolution (R : LatticeDatum C Λ) :
    Uq (RatFunc ℚ) Udot.indeterminate R →+* Uq (RatFunc ℚ) Udot.indeterminate R :=
  have h : ∃! ψ : Uq (RatFunc ℚ) Udot.indeterminate R →+* Uq (RatFunc ℚ) Udot.indeterminate R,
      (∀ x, ψ (ψ x) = x) ∧ (∀ (f : RatFunc ℚ) (x), ψ (f • x) = ratFuncBar f • ψ x) ∧
        (∀ i, ψ (E (RatFunc ℚ) Udot.indeterminate R i) = E (RatFunc ℚ) Udot.indeterminate R i) ∧
        (∀ i, ψ (F (RatFunc ℚ) Udot.indeterminate R i) = F (RatFunc ℚ) Udot.indeterminate R i) ∧
        ∀ μ, ψ (K (RatFunc ℚ) Udot.indeterminate R μ) = K (RatFunc ℚ) Udot.indeterminate R (-μ) :=
    existsUnique_bar R
  h.choose

end Uq

end QuantumGroup
