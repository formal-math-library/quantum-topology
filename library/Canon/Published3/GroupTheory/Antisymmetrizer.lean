/-
Signed sums over subgroups of a symmetric group.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Antisymmetrizers

The group algebra of the permutations of a finite set acts on tensors by permuting the factors. The
antisymmetrizer of a subgroup `Q` is the element that makes a tensor antisymmetric under `Q`, up to
the order of `Q`. For the permutations that keep the columns of a Young tableau it is one of the two
factors of the Young symmetrizer.

## Main definition

* `Published3.antisymmetrizer k Q`: the antisymmetrizer of the subgroup `Q`, with coefficients in
  `k`.
-/

namespace Published3

open Equiv

open scoped Classical in
/-- The *antisymmetrizer* `∑ sgn(τ) τ` of a subgroup `Q` of the permutations of a finite set, the sum
being over the elements `τ` of `Q`: an element of the group algebra of all the permutations over
the commutative ring `k`.

See more: bullock-characters p.10; standard (Etingof et al., Introduction to representation theory,
arXiv:0901.0827, Section 4.12)
Convention: the sum is not divided by the order of `Q`. -/
noncomputable def antisymmetrizer (k : Type*) [CommRing k] {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Subgroup (Perm α)) : MonoidAlgebra k (Perm α) :=
  ∑ τ with τ ∈ Q, ((Perm.sign τ : ℤ) : k) • MonoidAlgebra.of k (Perm α) τ

end Published3
