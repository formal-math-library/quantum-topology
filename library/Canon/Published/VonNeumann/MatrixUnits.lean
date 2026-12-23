/-
Systems of matrix units of bounded operators.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Systems of matrix units

A system of matrix units is a family of operators `e i j` that multiply like the matrices with a
single entry `1`: a copy of the matrix algebra with its unit and its adjoint.

## Main definitions

* `Published.VonNeumann.IsMatrixUnits`: a family of bounded operators is a system of matrix units.
-/

namespace Published.VonNeumann

/-- The bounded operators `e i j` on a Hilbert space form a **system of matrix units**: they
multiply as `e i j * e k l = δ j k • e i l`, the adjoint of `e i j` is `e j i`, and the diagonal
units `e i i` sum to the identity.

See more: banica-principles-operator-algebras p.125
See more: banica-principles-operator-algebras p.171
See more: standard notion (Jones, Von Neumann Algebras (2009 notes), Definition 4.3.2)
Convention: the index set may be infinite; the diagonal units then sum to the identity in the strong operator topology, vector by vector. -/
structure IsMatrixUnits {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : ι → ι → H →L[ℂ] H) : Prop where
  /-- The product `e i j * e k l` is `e i l` for `j = k` and vanishes otherwise. -/
  mul_eq : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  /-- The adjoint of `e i j` is `e j i`. -/
  star_eq : ∀ i j, star (e i j) = e j i
  /-- The diagonal units sum to the identity. -/
  hasSum_diag : ∀ ξ, HasSum (fun i => e i i ξ) ξ

end Published.VonNeumann
