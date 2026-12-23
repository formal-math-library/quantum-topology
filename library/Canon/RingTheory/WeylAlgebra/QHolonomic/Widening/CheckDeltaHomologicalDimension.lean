import Canon.RingTheory.WeylAlgebra.QHolonomic
import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumCyclicDimension

namespace QHolonomicWidening

open QWeylAlgebra

variable {K : Type*} [Field K]

/-- A nonzero q-holonomic function for every unit `p` (a root of unity or not): the delta
function at `0` on `ℕ^1` with values in `K`, with `d(M_δ) = 0 ≤ 1 = r`
(`homologicalDimension_annihilatorIdeal_delta`). It is no instance of the dichotomy
`d(M_f) ∈ {⊥, r}`: `M_δ` has monomial torsion.
Checks: qt-def-q-holonomic-function. -/
theorem isQHolonomic_delta (p : Kˣ) :
    (fun n : Fin 1 → ℕ => if n = 0 then (1 : K) else 0) ≠ 0 ∧
      IsQHolonomic p (fun n : Fin 1 → ℕ => if n = 0 then (1 : K) else 0) := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  unfold IsQHolonomic
  rw [homologicalDimension_annihilatorIdeal_delta]
  simp

end QHolonomicWidening
