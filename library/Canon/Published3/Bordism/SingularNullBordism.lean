/-
Null-bordisms of maps from closed oriented manifolds to a space.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Empty

/-!
# Singular null-bordisms

A singular manifold in a space `X` is a closed oriented manifold `N` with a continuous map `N → X`.
It is null-bordant when `N` is the oriented boundary of a compact oriented manifold to which the
map extends.  Such an extension is a null-bordism of the singular manifold.

## Main definitions

* `Published3.SingularNullBordism f`: the null-bordisms of the map `f : N → X`.
-/

namespace Published3

open BordismB

/-- A **null-bordism** over the space `X` of the continuous map `f : N → X` from a closed oriented
manifold `N`: a compact oriented manifold `W` with boundary `N`, and a continuous map `W → X` which
is `f` on the boundary.

Original citation: Conner, Floyd, Differentiable Periodic Maps.
See more: standard notion (singular bordism; Benedetti, Lectures on Differential Topology, arXiv:1907.10297,
§10.1.1; Freed, Bordism: old and new, Lemma 1.30)
Convention: a compact oriented manifold with boundary `N` is a `BordismB` from the empty manifold to `N`; it has a collar of `N`, and the boundary is oriented by the outward normal first. -/
structure SingularNullBordism {X : Type*} [TopologicalSpace X] {d : ℕ}
    {N : ClosedOrientedManifold d} (f : C(N.carrier, X)) where
  /-- The compact oriented manifold `W` with boundary `N`. -/
  bordism : BordismB (ClosedOrientedManifold.empty d) N
  /-- The continuous map `W → X`. -/
  map : C(bordism.carrier, X)
  /-- The map is `f` on the boundary. -/
  map_comp_outEnd : map.comp bordism.outEnd = f

end Published3
