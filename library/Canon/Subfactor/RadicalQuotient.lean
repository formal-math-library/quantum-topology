import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-dimensional C*-quotients by the radical of a positive form

For a complex algebra `A` with an involution `*` and a linear form `f`, positive for `*`, the
radical `I = {a | f (a b) = 0 for all b}` is divided out and the quotient `A / I` is asked to be a
finite-dimensional C*-algebra for the induced involution.  The quotient is given by a faithful
representation on a Hilbert space.

## Main definition

* `Subfactor.IsRadicalCStarQuotient f st π`: the representation `π` of the algebra with the
  involution `st` realises the quotient by the radical of the positive form `f` as a
  finite-dimensional C*-algebra of operators.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The linear form `f` on the complex *-algebra `A`, with involution `st`, is positive, that is
`f (st a * a) ≥ 0` for all `a`, and the representation `π` on the Hilbert space `H` realises the
quotient `A / I` by its radical `I = {a | f (a b) = 0 for all b}` as a finite-dimensional
C*-algebra: `π` takes `st` to the adjoint, its kernel is `I`, and its image, a copy of `A / I`,
has finite dimension.  The laws of a *-algebra for `st` are part of the notion.  In the main
theorem `A` is a Birman–Murakami–Wenzl algebra with `g ↦ g⁻¹`, `e ↦ e` and `f` the Markov trace;
here any *-algebra and any linear form are allowed.

See more: Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
Convention: the quotient's norm is that of its operators; the radical has the variable on the left, no choice for a trace; only finite-dimensional quotients are meant, as in the theorem; the *-structure of `A` is a map `st` with its laws as fields; * on the quotient is the adjoint, image of `st`. -/
structure IsRadicalCStarQuotient {A : Type*} [Ring A] [Algebra ℂ A] (f : A →ₗ[ℂ] ℂ)
    (st : A → A) (π : A →ₐ[ℂ] (H →L[ℂ] H)) : Prop where
  /-- The involution is conjugate-linear. -/
  st_add_smul : ∀ (c : ℂ) a b, st (a + c • b) = st a + (starRingEnd ℂ) c • st b
  /-- The involution reverses products. -/
  st_mul : ∀ a b, st (a * b) = st b * st a
  /-- The involution squares to the identity. -/
  st_st : ∀ a, st (st a) = a
  /-- The form is positive for the involution. -/
  nonneg : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0
  /-- The kernel of the representation is the radical of the form. -/
  ker_eq_radical : ∀ a, π a = 0 ↔ ∀ b, f (a * b) = 0
  /-- The representation takes the involution to the adjoint. -/
  map_adjoint : ∀ a, π (st a) = star (π a)
  /-- The quotient has finite dimension. -/
  finiteDimensional_range : FiniteDimensional ℂ π.range

end Subfactor
