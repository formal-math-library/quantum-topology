/-
Integrals in a finite-dimensional quasi-Hopf algebra: statement.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Integrals in quasi-Hopf algebras

* `StandardForms.QuasiHopfIntegrals.finrank_integrals_eq_one`: the left integrals of a
  finite-dimensional quasi-Hopf algebra over a field form a line, and so do the right integrals.
-/

namespace StandardForms.QuasiHopfIntegrals

/-- In a finite-dimensional quasi-Hopf algebra over a field the left integrals form a line: there
is a non-zero one, and every other non-zero one is a non-zero scalar multiple of it. The same
holds for the right integrals.

Catalogue: qt-thm-w-std-uniqueness-of-left-integrals-in-a-finite-dimensi -/
theorem finrank_integrals_eq_one {k H : Type*} [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] (Q : Hopf.QuasiBialgebra k H) (hQ : Q.IsQuasiHopf) :
    (Module.finrank k Q.counit.leftIntegrals = 1 ∧
      ∃ Λ ∈ Q.counit.leftIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ Q.counit.leftIntegrals, Λ' ≠ 0 → ∃ c : k, c ≠ 0 ∧ Λ' = c • Λ) ∧
    (Module.finrank k Q.counit.rightIntegrals = 1 ∧
      ∃ Λ ∈ Q.counit.rightIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ Q.counit.rightIntegrals, Λ' ≠ 0 → ∃ c : k, c ≠ 0 ∧ Λ' = c • Λ) := sorry

end StandardForms.QuasiHopfIntegrals
