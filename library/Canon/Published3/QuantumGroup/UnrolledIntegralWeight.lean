/-
Modules of the unrolled quantum group of `sl(2)` without integral weights.
-/
import Canon.QuantumGroup.Unrolled
import Canon.Hopf.FDRep
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Modules of `U_q^H sl(2)` without integral weights

The weights of a finite-dimensional module over the unrolled quantum group `U_q^H sl(2)` are the
eigenvalues of `H`. The category of weight modules at `q = exp (π i / r)` is graded by `ℂ / 2ℤ`
through the classes of the weights, and the degrees that matter for the invariants of
three-manifolds are those outside `ℤ / 2ℤ`, in which all modules are semisimple: the modules that
are sums of modules of such degrees are those without integral weights.

## Main definitions

* `Published3.UnrolledSl2.HasNoIntegralWeight M`: no eigenvalue of `H` on `M` is an integer.
-/

open QuantumGroup QuantumGroup.UnrolledSl2

namespace Published3

namespace UnrolledSl2

/-- A finite-dimensional module `M` over the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)` has no integral weight: no eigenvalue of `H` on `M` is an integer.  For a weight
module this says that all its weights lie in classes of `ℂ / 2ℤ` outside `ℤ / 2ℤ`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
See more: costantino-geer-patureau-surgery-non-semisimple p.41 -/
def HasNoIntegralWeight {r : ℕ} (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) : Prop :=
  ∀ n : ℤ, ¬ Module.End.HasEigenvalue (M.ρ H) (n : ℂ)

end UnrolledSl2

end Published3
