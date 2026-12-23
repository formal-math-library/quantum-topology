import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# The Chern character form of idempotents

Let `T` be a trace on an algebra `A`.  On the idempotents of `A` the differential forms
`T(e (de)²ᵏ)` are closed.  A family of idempotents gives a connection on the vector bundle of their
images, with the curvature `e de de`.  So the pullback of `T(e (de)²ᵏ)` along the family is the
trace of the `k`-th power of the curvature, and up to a constant it is the component of degree `2k`
of the Chern character of the bundle.

## Main definitions

* `Published2.ChernCharacter.idempotentForm T k`: the form `T(a (da)²ᵏ)` on `A`.
* `Published2.ChernCharacter.familyForm T k p`: the form `T(p (dp)²ᵏ)` of a family `p : E → A`.
-/

namespace Published2.ChernCharacter

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The differential form `T(a (da)²ᵏ)` of degree `2k` on the normed algebra `A`, for a continuous
linear map `T` on `A`, such as a trace.  At the point `a` its value on the vectors `h₁, …, h₂ₖ` is
the alternating sum of `T(a h₁ ⋯ h₂ₖ)` over all orders of the vectors.  On the idempotents of `A` it
is the trace `T(Ωᵏ)` of the `k`-th power of the curvature `Ω = a da da` of the connection `a d` on
their images.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: standard notion (Ginzburg, Lectures on Noncommutative Geometry, arXiv:math/0506603, §18.4, (18.4.1),
Proposition 18.4.2, trace of a power of the curvature)
See more: standard notion (A. Connes, Non-commutative differential geometry, Chern character of an idempotent)
Convention: the exterior product of one-forms is the alternating sum over all permutations without a factorial; the constant in front of the component of degree `2k` of the Chern character is left out. -/
noncomputable def idempotentForm (T : A →L[𝕜] F) (k : ℕ) (a : A) : A [⋀^Fin (2 * k)]→L[𝕜] F :=
  ContinuousMultilinearMap.alternatization <|
    (T.comp (ContinuousLinearMap.mul 𝕜 A a)).compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 (2 * k) A)

/-- The differential form `T(p (dp)²ᵏ)` of degree `2k` on the normed space `E`, for a family
`p : E → A` of elements of a normed algebra, such as a family of projections: the pullback of
`idempotentForm` along `p`.  Its value on the vectors of a basis of `E` is its density with respect
to the coordinates of this basis.  For a family of idempotents it is the trace of the `k`-th power
of the curvature `p dp dp` of the connection `p d` on their images.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: standard notion (Ginzburg, Lectures on Noncommutative Geometry, arXiv:math/0506603, §18.4, (18.4.1),
Proposition 18.4.2, trace of a power of the curvature)
See more: standard notion (A. Connes, Non-commutative differential geometry, Chern character of an idempotent)
Convention: as for `idempotentForm`; where `p` is not differentiable, its derivative is taken to be zero. -/
noncomputable def familyForm {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : A →L[𝕜] F)
    (k : ℕ) (p : E → A) (x : E) : E [⋀^Fin (2 * k)]→L[𝕜] F :=
  (idempotentForm T k (p x)).compContinuousLinearMap (fderiv 𝕜 p x)

end Published2.ChernCharacter
