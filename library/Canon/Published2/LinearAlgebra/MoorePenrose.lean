/-
The Moore–Penrose inverse of a continuous linear map between Hilbert spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Moore–Penrose inverses

A continuous linear map `A : E → F` between Hilbert spaces need not be invertible.  Its
*Moore–Penrose inverse* is the map `F → E` that projects orthogonally onto the range of `A` and then
takes the preimage orthogonal to the kernel of `A`.  Penrose characterised it by four equations.  If
`A` is injective, with closed range, it is the left inverse `(A* A)⁻¹ A*`.

## Main definitions

* `Published2.LinearAlgebra.IsMoorePenroseInverse A B`: the map `B` is the Moore–Penrose inverse
  of `A`.
-/

open ContinuousLinearMap

namespace Published2.LinearAlgebra

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The continuous linear map `B : F → E` is the **Moore–Penrose inverse** of the continuous linear
map `A : E → F` between Hilbert spaces: the four equations of Penrose hold, `A B A = A`,
`B A B = B`, `(A B)* = A B` and `(B A)* = B A`.

See more: standard textbooks -/
def IsMoorePenroseInverse (A : E →L[𝕜] F) (B : F →L[𝕜] E) : Prop :=
  A ∘L B ∘L A = A ∧ B ∘L A ∘L B = B ∧ adjoint (A ∘L B) = A ∘L B ∧ adjoint (B ∘L A) = B ∘L A

end Published2.LinearAlgebra
