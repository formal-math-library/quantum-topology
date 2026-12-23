/-
The cotrace of a finite-dimensional Hopf algebra.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The cotrace of a Hopf algebra

The trace of an element of a finite-dimensional algebra is that of the multiplication by it. The
cotrace is the dual notion: the trace of the dual algebra, read as an element of the Hopf algebra.
It feeds the curves of a diagram in Kuperberg's state sums.

## Main definition

* `Published2.Kuperberg.cotrace k H`: the cotrace of the Hopf algebra `H` over `k`.
-/

namespace Published2.Kuperberg

/-- The **cotrace** of a finite-dimensional Hopf algebra `H`: the element `C` at which every linear
form `f` takes the value of its trace in the dual algebra, that is, the trace of the map `g ↦ f * g`
of linear forms for the convolution product. In a tensor diagram it is the coproduct with one of its
two outputs led back to its input.

See more: ccc-4-manifold-invariants p.9
Convention: also for Hopf algebras that are not involutory. -/
noncomputable def cotrace (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] : H :=
  (Module.evalEquiv k H).symm
    (LinearMap.trace k (WithConv (H →ₗ[k] k)) ∘ₗ LinearMap.mul k (WithConv (H →ₗ[k] k)) ∘ₗ
      (WithConv.linearEquiv k (H →ₗ[k] k)).symm.toLinearMap)

end Published2.Kuperberg
