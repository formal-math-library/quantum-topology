/-
Existence of invariant bilinear forms of a realization, for use in proofs.
-/
import Canon.QuantumGroup.InvariantForm.Sanity

/-!
# Existence of invariant forms

Every realization of a symmetrizable generalized Cartan matrix has an invariant bilinear form
(Kac, *Infinite dimensional Lie algebras*, Theorem 2.2).  The form is constructed among the
tests of `QuantumGroup.Realization.InvariantForm`; the result is recorded here for proofs.

## Main results

* `QuantumGroup.Realization.nonempty_invariantForm`: every realization has an invariant form.
-/

namespace QuantumGroup

namespace Realization

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- Every realization has an invariant bilinear form. -/
theorem nonempty_invariantForm (Rz : Realization C h) : Nonempty Rz.InvariantForm :=
  InvariantFormSanity.nonempty_invariantForm Rz

end Realization

end QuantumGroup
