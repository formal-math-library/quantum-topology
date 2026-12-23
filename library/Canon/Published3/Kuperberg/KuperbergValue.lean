/-
Kuperberg's involutory invariant of a crossing code.
-/
import Canon.Kuperberg.Invariant
import Canon.Published3.Kuperberg.CrossingCode
import Mathlib.LinearAlgebra.Trace

/-!
# Kuperberg's value of a crossing code

Let `H` be a finite-dimensional involutory Hopf algebra.  Kuperberg puts on every lower circle of a
Heegaard diagram the trace of the left multiplication in the dual of `H`, on every upper circle the
trace of the left multiplication in `H`, and the antipode at the crossings of sign `-1`.  The
contraction of these tensors, divided by a power of the dimension of `H`, is an invariant of the
3-manifold.

## Main definitions

* `Published3.CrossingCode.kuperbergContraction k H C`: the contraction of the tensors.
* `Published3.CrossingCode.kuperbergValue k H g C`: the invariant, for a diagram on a surface of
  genus `g`.
-/

namespace Published3

/-- The trace of the left multiplication by an element of a finite-dimensional algebra. -/
noncomputable def leftTrace (k A : Type*) [Field k] [Ring A] [Algebra k A] : A →ₗ[k] k :=
  LinearMap.trace k A ∘ₗ LinearMap.mul k A

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The trace of the left multiplication in the dual algebra of `H`, as an element of `H`: the value
there of a linear form `φ` is the trace of `ψ ↦ φ * ψ`. -/
noncomputable def dualLeftTrace : H :=
  (Module.evalEquiv k H).symm
    (leftTrace k (WithConv (H →ₗ[k] k)) ∘ₗ (WithConv.linearEquiv k (H →ₗ[k] k)).symm.toLinearMap)

namespace CrossingCode

variable {m n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- **Kuperberg's contraction** of a Heegaard diagram, given by its code, for the finite-dimensional
Hopf algebra `H`.

An upper circle with the crossings `x₁, …, xᵣ` carries the form `a₁ ⊗ ⋯ ⊗ aᵣ ↦ tr (a₁ ⋯ aᵣ)`, where
`tr` is the trace of the left multiplication in `H`.  A lower circle carries the same form of the
dual algebra of `H`.  At every crossing the slots of its two circles are contracted, through the
identity of `H` when the sign is `1` and through the antipode when it is `-1`.  A circle without
crossings contributes the dimension of `H`.

See more: kuperberg-noninvolutory-hopf p.3
See more: kuperberg-noninvolutory-hopf p.7
Convention: lower circles take the place of the links of the edges and upper circles that of the perimeters of the faces. -/
noncomputable def kuperbergContraction (C : CrossingCode m n X) : k :=
  Kuperberg.IsValue.codeValue (Module.finBasis k H) (dualLeftTrace k H) (leftTrace k H)
    (List.ofFn C.lower) (List.ofFn C.upper) C.sign

/-- **Kuperberg's invariant** `#(M, H)` of the closed 3-manifold with a Heegaard diagram on a
surface of genus `g`, computed from the code of the diagram: Kuperberg's contraction divided by
`(dim H) ^ (m + n - g)`, when the diagram has `m` lower and `n` upper circles.

The source divides by `(dim H) ^ (v + f - 1)` for a cell decomposition with `v` vertices and `f`
faces.  Its Heegaard diagram has one lower circle for each edge and one upper circle for each face,
and the genus is `m - (v - 1)`, so that this is the same power.

See more: kuperberg-noninvolutory-hopf p.3
Convention: `H` should be involutory with a dimension that is not zero in `k`, since otherwise the number depends on the diagram; the genus of the surface is given, because a code without it does not determine the surface when some regions are not discs. -/
noncomputable def kuperbergValue (g : ℕ) (C : CrossingCode m n X) : k :=
  (Module.finrank k H : k) ^ ((g : ℤ) - m - n) * C.kuperbergContraction k H

end CrossingCode

end Published3
