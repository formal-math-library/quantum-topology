/-
The Riley polynomial of a group with two meridian generators and one relation.
-/
import Canon.Published2.RileyForm
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The Riley polynomial

The group of a two-bridge knot has two generators `a` and `b`, which are meridians, and one relation
`w a = b w`.  The two matrices of Riley's normal form satisfy this relation exactly when their
parameter `τ` is a root of one polynomial, whose coefficients depend on the eigenvalue `μ` of the
meridians.

## Main definition

* `Published3.rileyPolynomial w μ`: the Riley polynomial of the word `w`.
-/

namespace Published3

open Polynomial Published2.RileyForm

/-- The **Riley polynomial** `W₁₁ + (μ⁻¹ - μ) W₁₂` of the group with two generators `a`, `b` and the
relation `w a = b w`.  Here `W` is the matrix of the word `w` in the two matrices of Riley's normal
form, with a unit `μ` of the ring `R` as the eigenvalue and the variable `τ` of the polynomial as
the parameter.  If `w` is the word of a two-bridge knot, then the two matrices satisfy the relation,
and so define a representation of the group of the knot, exactly when `τ` is a root of the
polynomial.

Original citation: Riley, Nonabelian representations of 2-bridge knot groups.
See more: Tran, Volumes of double twist knot cone-manifolds, arXiv:1512.08165, §2.1 (after Riley, 1984)
See more: standard notion (the Riley polynomial of a two-bridge knot, for matrices of determinant one)
Convention: written for matrices of determinant one, so that the eigenvalues of a meridian are `μ` and `μ⁻¹`; those of Riley's matrices are `t = μ ^ 2` and `1`, and `τ` is minus the variable `u` of his polynomial. -/
noncomputable def rileyPolynomial {R : Type*} [CommRing R] (w : FreeGroup (Fin 2)) (μ : Rˣ) :
    R[X] :=
  let ν : R[X]ˣ := Units.map (C : R →+* R[X]).toMonoidHom μ
  let W := FreeGroup.lift ![firstMeridian ν, secondMeridian ν X] w
  W 0 0 + C (((μ⁻¹ : Rˣ) : R) - μ) * W 0 1

end Published3
