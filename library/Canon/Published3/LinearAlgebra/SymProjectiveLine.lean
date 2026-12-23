/-
The symmetric products of the projective line.
-/
import Canon.Lemmas.Links3.Algebra.LinearFormProduct

/-!
# The symmetric products of the projective line

A point of the projective line is a linear form in two variables up to a factor, and a binary form
of degree `d` over an algebraically closed field is a product of `d` linear forms, unique up to
order and factors.  So unordered tuples of `d` points of the projective line are the points of
projective `d`-space.

## Main definition

* `Published3.symProjectiveLineEquiv k d`: the bijection.
-/

namespace Published3

open scoped LinearAlgebra.Projectivization

/-- The **identification of the symmetric product of the projective line with projective space**,
`Sym^d(ℙ¹) = ℙ^d`, over the algebraically closed field `k`: the unordered tuple of the points
`[a₁ : b₁], …, [a_d : b_d]` goes to the class of the polynomial `(a₁ + b₁ X) ⋯ (a_d + b_d X)`.

See more: standard textbooks
Convention: the polynomials of degree at most `d` stand for the binary forms of degree `d`; their coefficients are the homogeneous coordinates of projective `d`-space. -/
noncomputable def symProjectiveLineEquiv (k : Type*) [Field k] [IsAlgClosed k] (d : ℕ) :
    Sym (ℙ k (k × k)) d ≃ ℙ k (Polynomial.degreeLT k (d + 1)) :=
  Equiv.ofBijective (LinearFormProduct.toForm k d)
    ⟨LinearFormProduct.toForm_injective d, LinearFormProduct.toForm_surjective d⟩

end Published3
