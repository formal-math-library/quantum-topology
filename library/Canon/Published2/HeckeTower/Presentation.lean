/-
The universal property of the Hecke algebra of type A.
-/
import Canon.Hecke.Tower

/-!
# The universal property of the type A Hecke algebra

The Hecke algebra on `n` strands is given by `n - 1` generators and three kinds of relations.  A
family of elements of an algebra that satisfies these relations is the family of values of exactly
one algebra homomorphism out of the Hecke algebra.

## Main definitions

* `Published2.HeckeTower.IsHeckeFamily a b n g`: the elements `g i` satisfy the relations.
* `Published2.HeckeTower.lift h`: the homomorphism that sends the `i`-th generator to `g i`.
-/

namespace Published2.HeckeTower

variable {R : Type*} [CommRing R] {A : Type*} [Semiring A] [Algebra R A]

/-- The elements `g 0, …, g (n - 2)` of the `R`-algebra `A` **satisfy the relations of the Hecke
algebra** on `n` strands with parameters `a` and `b`: each of them satisfies the quadratic relation
`g i ^ 2 = a g i + b`, neighbours satisfy the braid relation, and elements whose indices differ by
at least two commute.

See more: standard notion (the Iwahori-Hecke algebra by generators and relations and its universal property:
Birman and Brendle, Braids: a survey, arXiv:math/0409205, Section 4.3, relations (16); Jordan and
White, The center of the reflection equation algebra via quantum minors, arXiv:1709.09149,
Definition 2.13; Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902)
See more: birman-brendle-braids-survey p.47
Convention: the source's relations are those with `(a, b) = (t - 1, t)`; the elements are numbered from 0. -/
structure IsHeckeFamily (a b : R) (n : ℕ) (g : Fin (n - 1) → A) : Prop where
  /-- The quadratic relation. -/
  quadratic : ∀ i, g i * g i = a • g i + algebraMap R A b
  /-- The braid relation for neighbours. -/
  braid : ∀ i j : Fin (n - 1), (j : ℕ) = i + 1 → g i * g j * g i = g j * g i * g j
  /-- Elements at distance at least two commute. -/
  comm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → g i * g j = g j * g i

/-- The **homomorphism out of the Hecke algebra with given values on the generators**: for elements
`g i` of an `R`-algebra that satisfy the relations of the Hecke algebra on `n` strands, the
homomorphism of `R`-algebras that sends the `i`-th generator to `g i`.

See more: standard notion (the Iwahori-Hecke algebra by generators and relations and its universal property:
Birman, Brendle, Braids: a survey, arXiv:math/0409205, Section 4.3, relations (16))
See more: birman-brendle-braids-survey p.47 -/
def lift {a b : R} {n : ℕ} {g : Fin (n - 1) → A} (h : IsHeckeFamily a b n g) :
    HeckeAlgebraB R a b n →ₐ[R] A :=
  HeckeAlgebraB.lift a b g h.quadratic h.braid h.comm

end Published2.HeckeTower
