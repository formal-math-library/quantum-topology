/-
Elements of a Cartan subalgebra that choose positive roots.
-/
import Mathlib.Data.Complex.Basic
import Canon.Lie.Root

/-!
# Generic elements of a Cartan subalgebra

Positive roots may be chosen as those that are positive at an element at which no root vanishes.
In a complex Cartan subalgebra the sign is that of the real part.

## Main definition

* `Published3.LieSubalgebra.IsGeneric H x`: no root has real part zero at the element `x` of `H`.
-/

namespace Published3.LieSubalgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The element `x` of the Cartan subalgebra `H` of the complex Lie algebra `L` is *generic*: no
root of `L` with respect to `H` has real part zero at `x`.  It divides the roots into positive and
negative ones, by the sign of their real parts at `x`.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Section 21.4)
Convention: `x` is any element of the complex subalgebra, and real parts are taken; on the real span of the coroots, where the roots are real, the condition is that no root vanishes at `x`. -/
def IsGeneric (H : LieSubalgebra ℂ L) (x : H) : Prop :=
  ∀ α : Module.Dual ℂ H, H.IsRootOf ⊤ α → (α x).re ≠ 0

end Published3.LieSubalgebra
