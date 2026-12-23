/-
Series of Jacobi diagrams on a skeleton that the coproduct sends to their square.
-/
import Canon.Published3.Jacobi.TangleCoproduct
import Canon.RingTheory.GradedCompletion

/-!
# Semigroup-like series of Jacobi diagrams

The coproduct splits a Jacobi diagram on a skeleton in two, in all possible ways. A formal series of
diagrams is semigroup-like when it goes to its own tensor square.

## Main definitions

* `Published2.JacobiGroupLike.IsSemigroupLike hκ x`: the series `x` satisfies `δ x = x ⊗ x`.
-/

noncomputable section

namespace Published2.JacobiGroupLike

open Jacobi TensorProduct Published3

/-- A formal series `x = ∑ x_d` of Jacobi diagrams on a skeleton, `x_d` being of degree `d`, is
**semigroup-like** when `δ x = x ⊗ x`: the coproduct of `x_d` is the sum of the tensors `x_i ⊗ x_j`
with `i + j = d`. When the term `x_0` is the class of the empty diagram, such a series is
group-like.

See more: cdm-vassiliev-book p.474 -/
def IsSemigroupLike {R : Type*} [CommRing R] {S : Type} {κ : S → SiteKind}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (x : GradedCompletion.space (TangleSpace.degreePart R κ)) : Prop :=
  ∀ d, tangleCoproduct R κ hκ (x.1 d) = ∑ p ∈ Finset.antidiagonal d, x.1 p.1 ⊗ₜ[R] x.1 p.2

end Published2.JacobiGroupLike

end
