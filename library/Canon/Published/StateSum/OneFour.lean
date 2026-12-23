/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published.StateSum.LocalWeights

/-!
# The identity behind the 1–4 Pachner move

A 1–4 Pachner move replaces a tetrahedron by four tetrahedra that meet in a new vertex.  A state
sum does not change, up to the factor of the new vertex, if the weights of the four tetrahedra,
summed over the labels of the four new edges and over the states of the six new triangles, give
the weight of the old tetrahedron.  For a spherical category this is Lemma 5.3 of Barrett and
Westbury, where the factor is the dimension of the category.

## Main definitions

* `Published.StateSum.IsOneFour`: the identity of the 1–4 move up to a factor `c`.
-/

universe u v w

namespace Published.StateSum

variable {R : Type u} [CommSemiring R] {I : Type v} {S : I → I → I → Type w}

/-- The identity of the 1–4 Pachner move up to the factor `c`, for the weights `pos` and `neg` of the
positively and the negatively oriented tetrahedra and the weights `μ i j` of the labels of the edges
`(ij)`, `i < j`, of the five vertices `0, …, 4` of the move.

The tetrahedron `(0234)` is subdivided by a new vertex `1` into `(0123)`, `(0134)`, `(1234)`, which
keep its orientation, and `(0124)`, whose order of vertices is a negative one.  Let labels `eᵢⱼ` of
the edges of `(0234)` and states of its faces be given.  The sum over all labels of the new edges
`(01)`, `(12)`, `(13)`, `(14)` and all states of the new triangles `(012)`, `(013)`, `(014)`,
`(123)`, `(124)`, `(134)` of the product of the weights of the new edges and of the four tetrahedra
is `c` times the weight of `(0234)`.  This is required when the labels of the six edges of `(0234)`
have weights other than zero; other labels contribute nothing to a state sum.

See more: barrett-westbury-pl-invariants p.21
Convention: Lemma 5.3 in coordinates: states are the members of bases of the state spaces, `pos` and `neg` the matrix coefficients of the partition functions, `c` the dimension of the category, and the weight of every edge is the quantum dimension, not zero for a simple object. -/
def IsOneFour (μ : Fin 5 → Fin 5 → I → R) (pos neg : TetrahedronWeight R S) (c : R) : Prop :=
  ∀ (e02 e03 e04 e23 e24 e34 : I) (s234 : S e34 e24 e23) (s034 : S e34 e04 e03)
    (s024 : S e24 e04 e02) (s023 : S e23 e03 e02),
    μ 0 2 e02 ≠ 0 → μ 0 3 e03 ≠ 0 → μ 0 4 e04 ≠ 0 → μ 2 3 e23 ≠ 0 → μ 2 4 e24 ≠ 0 →
      μ 3 4 e34 ≠ 0 →
    ∑ᶠ (e01 : I) (e12 : I) (e13 : I) (e14 : I),
      μ 0 1 e01 * μ 1 2 e12 * μ 1 3 e13 * μ 1 4 e14 *
        ∑ᶠ (s012 : S e12 e02 e01) (s013 : S e13 e03 e01) (s014 : S e14 e04 e01)
          (s123 : S e23 e13 e12) (s124 : S e24 e14 e12) (s134 : S e34 e14 e13),
          pos e01 e02 e03 e12 e13 e23 s123 s023 s013 s012 *
            pos e01 e03 e04 e13 e14 e34 s134 s034 s014 s013 *
            pos e12 e13 e14 e23 e24 e34 s234 s134 s124 s123 *
            neg e01 e02 e04 e12 e14 e24 s124 s024 s014 s012 =
      c * pos e02 e03 e04 e23 e24 e34 s234 s034 s024 s023

end Published.StateSum
