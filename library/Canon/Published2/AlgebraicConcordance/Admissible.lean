/-
Admissible bilinear forms.
-/
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Admissible bilinear forms

The Seifert form of a knot of odd dimension is an integral bilinear form `B` for which `B - Bᵗ` or
`B + Bᵗ` is unimodular, where the sign depends on the dimension.  Levine classifies the forms of
both signs at once, by bilinear forms over fields: over the rational numbers `B - Bᵗ` and `B + Bᵗ`
are then both nonsingular.

## Main definitions

* `Published2.AlgebraicConcordance.IsAdmissible`: the forms over a field with this property.
-/

namespace Published2.AlgebraicConcordance

/-- The bilinear form `B` on a vector space over a field is *admissible* if its skew part `B - Bᵗ`
and its symmetric part `B + Bᵗ` are both nonsingular, where `Bᵗ (x, y) = B (y, x)`.  In terms of the
matrix `A` of the form, `(A - Aᵀ) (A + Aᵀ)` is nonsingular.

Original citation: Levine, Invariants of knot cobordism.
See more: standard notion (Livingston, The algebraic concordance order of a knot, arXiv:0806.3068, Section 1
(after Levine, 1969))
Convention: both signs are asked for, as in the usual condition that `(A - Aᵀ) (A + Aᵀ)` is nonsingular. A form is nonsingular if it identifies the space with its dual, so that the dimension is finite. -/
def IsAdmissible {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) : Prop :=
  (B - B.flip).IsPerfPair ∧ (B + B.flip).IsPerfPair

end Published2.AlgebraicConcordance
