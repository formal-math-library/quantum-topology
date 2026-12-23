/-
Chain homotopy equivalences of Khovanov complexes that respect the action of marked points.
-/
import Canon.Khovanov.BasepointAction

/-!
# Khovanov complexes with marked points

A marked point of a link diagram acts on the Khovanov complex by multiplication by `x`.  Two
diagrams of one link have chain homotopy equivalent complexes, and the equivalence can be chosen so
that the actions of corresponding points agree on the homology.

## Main definition

* `Published3.Khovanov.IsBasepointEquivalence R r e`: the map `e` between the Khovanov complexes of
  two diagrams is a chain homotopy equivalence that respects the actions of the arcs related by `r`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

variable (R : Type*) [CommRing R]

/-- A linear map between the Khovanov chains of two diagrams is a *chain homotopy equivalence*: it
commutes with the differentials, and so does some map in the other direction for which both
composites are chain homotopic to the identity. -/
def IsChainEquivalence {D D' : PD} (e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)) :
    Prop :=
  e ∘ₗ differential R D = differential R D' ∘ₗ e ∧
    ∃ (e' : (EnhancedState D' → R) →ₗ[R] (EnhancedState D → R))
      (h : Module.End R (EnhancedState D → R)) (h' : Module.End R (EnhancedState D' → R)),
      e' ∘ₗ differential R D' = differential R D ∘ₗ e' ∧
        e' ∘ₗ e - 1 = differential R D ∘ₗ h + h ∘ₗ differential R D ∧
        e ∘ₗ e' - 1 = differential R D' ∘ₗ h' + h' ∘ₗ differential R D'

/-- **Equivalences of Khovanov complexes that respect marked points.**  Let `r` relate arcs of `D`
and arcs of `D'`.  A linear map `e` between the Khovanov chains is such an equivalence when it is a
chain homotopy equivalence and the isomorphism `e_*` of the homologies satisfies `e_* X_a = X_b e_*`
whenever `r a b`.  Here `X_a` is the action of a marked point on the arc `a`, induced by
multiplication by `x` in the factor of its circle: for every cycle `z` the cycles `e (x_a z)` and
`x_b (e z)` differ by a boundary.  So `e_*` is an isomorphism of the Khovanov modules of the two
diagrams.

See more: hedden-ni-khovanov-module-detection p.6
See more: hedden-ni-khovanov-module-detection p.5
Convention: the source has one marked point on each component and coefficients in the field with two elements; over other rings two points separated by a crossing act with opposite signs; the equivalences are those of the complexes without gradings, which the source does not use to compare the modules. -/
def IsBasepointEquivalence {D D' : PD} (r : D.Edge → D'.Edge → Prop)
    (e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)) : Prop :=
  IsChainEquivalence R e ∧ ∀ a b, r a b → ∀ z ∈ LinearMap.ker (differential R D),
    e (basepointMap R D a z) - basepointMap R D' b (e z) ∈ LinearMap.range (differential R D')

end Published3.Khovanov
