/-
Orthosymplectic forms on super vector spaces.
-/
import Canon.LieSuper.Classical
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Orthosymplectic forms

An orthosymplectic form on a super vector space `V = V₀ ⊕ V₁` is a non-degenerate bilinear form
that is symmetric on `V₀`, skew-symmetric on `V₁` and for which `V₀` and `V₁` are orthogonal.  The
linear maps that preserve such a form, in the graded sense, are the orthosymplectic Lie
superalgebra.

## Main definitions

* `Published2.SuperForm.IsOrthosymplectic S B`: the form `B` is orthosymplectic.
* `Published2.SuperForm.standardForm K m n`: the standard form on `K^(m|2n)`.
-/

namespace Published2.SuperForm

/-- An **orthosymplectic form** on a super vector space `V = V₀ ⊕ V₁`: a non-degenerate bilinear
form for which the even part `V₀` and the odd part `V₁` are orthogonal, and which is symmetric on
`V₀` and skew-symmetric on `V₁`.  So it is even and supersymmetric:
`B x y = (-1)^(|x||y|) B y x` for homogeneous `x` and `y`.

See more: standard textbooks
Convention: over any field; in characteristic two skew-symmetric means symmetric, and the form need not be alternating on the odd part. -/
structure IsOrthosymplectic {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (S : SuperVectorSpace K V) (B : LinearMap.BilinForm K V) : Prop where
  /-- The form is non-degenerate. -/
  nondegenerate : B.Nondegenerate
  /-- The even and the odd part are orthogonal, on both sides. -/
  orthogonal : ∀ x ∈ S.part 0, ∀ y ∈ S.part 1, B x y = 0 ∧ B y x = 0
  /-- The form is symmetric on the even part. -/
  symm : ∀ x ∈ S.part 0, ∀ y ∈ S.part 0, B x y = B y x
  /-- The form is skew-symmetric on the odd part. -/
  skew : ∀ x ∈ S.part 1, ∀ y ∈ S.part 1, B x y = -B y x

/-- The **standard orthosymplectic form** on the super vector space `K^(m|2n)`, with `m` even and
`2n` odd coordinates: the sum of squares on the even part and the standard symplectic form on the
odd part.  Its Gram matrix has the identity matrix of size `m` and the matrix `J` of size `2n` as
diagonal blocks.

See more: standard textbooks
Convention: the odd coordinates come in two rows of `n`, and `J = [0, -1; 1, 0]` is Mathlib's standard symplectic matrix, so that the form of the basis vector `j` of the second row with that of the first row is `1`. -/
def standardForm (K : Type*) [Field K] (m n : ℕ) :
    LinearMap.BilinForm K (Fin m ⊕ (Fin n ⊕ Fin n) → K) :=
  Matrix.toBilin' (LieSuperalgebraB.ospForm K m n)

end Published2.SuperForm
