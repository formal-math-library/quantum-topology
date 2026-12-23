import Canon.Analysis.CStarAlgebra.Representation
import Canon.Published2.FiniteTower.Trace

/-!
# The finite von Neumann algebra of a tower of finite-dimensional C*-algebras

The union of a tower of finite-dimensional C*-algebras with a coherent trace acts on the Hilbert
space of its trace.  Its completion there is a finite von Neumann algebra.

## Main definition

* `Published2.FiniteTower.vonNeumannAlgebra T`: this von Neumann algebra.
-/

namespace Published2.FiniteTower

/-- The **von Neumann algebra of a tower** of finite-dimensional C*-algebras `A n` with a coherent
trace `τ`: the von Neumann algebra that the left multiplications by the elements of the union
`⋃ n, A n` generate on the Hilbert space `L²(⋃ n, A n, τ)`, in other words the weak closure of the
union in the Gelfand–Naimark–Segal representation of its trace.

See more: jones-morrison-snyder-index-5 p.9 -/
noncomputable def vonNeumannAlgebra (T : FiniteTower) : VonNeumannAlgebra T.unionTrace.L2 :=
  T.unionTrace.leftMul.generatedVonNeumannAlgebra

end Published2.FiniteTower
