/-
The obstruction cocycle of a principal circle bundle.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Topology.PrincipalBundle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Obstructions to sections of circle bundles

A section of a principal circle bundle is constructed one dimension at a time.  Over points and
paths there is always one.  It extends over a triangle when it makes no turns along the boundary,
compared with a section over the whole triangle.  The numbers of turns are a singular 2-cocycle,
whose class, the Euler class, does not depend on the section over the paths.

## Main definitions

* `Published2.CircleBundle.IsObstructionCocycle p s c`: the cochain `c` is the obstruction cocycle
  of the section `s` over the 1-skeleton.
-/

namespace Published2.CircleBundle

open AlgebraicTopology stdSimplex

/-- The integral 2-cochain `c` of `X` is the **obstruction cocycle** of the section `s` over the
1-skeleton of the principal circle bundle `p : P → X`.

The cells of `X` are its singular simplices.  So `s` gives a lift to `P` of every path in `X`, that
is, of every singular 1-simplex, and lifts of paths with a common end have the same point over it.
The value of `c` on a singular triangle `τ` counts the turns of `s` around the boundary of `τ`: if
`L` is a section over the triangle, then on the `i`-th side `s` is `L` turned by an angle, which
is `θ i` full turns and depends continuously on the point, and the changes of `θ 0`, `-θ 1` and
`θ 2` along the sides are added up.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.202.
See more: Miller, Lectures on Algebraic Topology, Lecture 53, before Proposition 53.2; Theorem 53.6
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.204.
See more: Kirby, Melvin, Canonical framings for 3-manifolds, arXiv:math/9903056
Convention: the case of a cross section and of fibres that are circles, where obstructions are integers; singular simplices in place of the cells of a CW-complex; counterclockwise turns are positive for the given left action of the circle group. -/
structure IsObstructionCocycle {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [MulAction Circle P] (p : P → X)
    (s : C(stdSimplex ℝ (Fin 2), X) → C(stdSimplex ℝ (Fin 2), P)) (c : singularCochain X ℤ 2) :
    Prop where
  isPrincipalBundle : IsPrincipalBundle Circle p
  proj_apply (γ : C(stdSimplex ℝ (Fin 2), X)) (t : stdSimplex ℝ (Fin 2)) : p (s γ t) = γ t
  apply_vertex (γ γ' : C(stdSimplex ℝ (Fin 2), X)) (i j : Fin 2)
    (h : γ (vertex i) = γ' (vertex j)) : s γ (vertex i) = s γ' (vertex j)
  eq_sum (τ : C(stdSimplex ℝ (Fin 3), X)) (L : C(stdSimplex ℝ (Fin 3), P))
    (hL : ∀ x, p (L x) = τ x) (θ : Fin 3 → C(stdSimplex ℝ (Fin 2), ℝ))
    (hθ : ∀ i t, s (τ.comp (stdFace i)) t = Circle.exp (2 * Real.pi * θ i t) • L (stdFace i t)) :
    (c (SingularSimplex.ofMap τ) : ℝ) =
      ∑ i : Fin 3, (-1) ^ (i : ℕ) * (θ i (vertex 1) - θ i (vertex 0))

end Published2.CircleBundle
