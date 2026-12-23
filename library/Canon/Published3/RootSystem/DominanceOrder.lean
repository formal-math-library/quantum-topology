/-
The strict dominance order on the weights of a root system.
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finsupp.Basic

/-!
# The dominance order on weights

The weights of a semisimple Lie algebra, or of a quantum group, are compared by the simple roots: a
weight is greater than another one if their difference is a sum of simple roots.

* `Published3.DominanceLT α μ ν`: the weight `ν` is strictly greater than `μ`, where the `α i` are
  the simple roots.
-/

namespace Published3

/-- The **dominance order** on weights in its strict form, `μ < ν`: the weight `ν` is the sum of
`μ` and of simple roots `α i`, at least one and with repetitions allowed. That is,
`ν = μ + ∑ i, c i • α i` with natural numbers `c i` which are not all zero.

Original citation: Humphreys, Introduction to Lie Algebras and Representation Theory.
See more: standard notion (Kirillov, Introduction to Lie Groups and Lie Algebras, §8.2, (8.11); Loos and Neher,
Locally finite root systems; Wikipedia, Root system)
Convention: the simple roots are any family of elements of an abelian group; for a linearly independent family, such as the simple roots of a root system, the relation is a strict partial order. -/
def DominanceLT {I X : Type*} [AddCommGroup X] (α : I → X) (μ ν : X) : Prop :=
  ∃ c : I →₀ ℕ, c ≠ 0 ∧ ν = μ + c.sum fun i n => n • α i

end Published3
