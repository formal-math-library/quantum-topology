/-
Matrix entries of the finite homotopy theories.
-/
import Canon.Topology.Homotopy.HomotopyCardinality
import Mathlib.Topology.Homotopy.Basic

/-!
# Matrix entries of the finite homotopy theories

A space `X` with finite total homotopy gives a topological field theory in every dimension.  The
state space of a closed manifold `N` has as basis the components of the space of maps `N → X`, and
a bordism acts by counting the maps on the bordism with given restrictions to its two ends.  For a
finite discrete `X` these are the colourings of the components of the bordism that extend given
colourings of the ends.

## Main definitions

* `Published2.FiniteHomotopyTheory.matrixEntry`: the number with which a bordism enters between
  two boundary values.
-/

noncomputable section

namespace Published2.FiniteHomotopyTheory

variable {M N W X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  [TopologicalSpace X]

/-- The **matrix entry**, between the boundary values `f : M → X` and `g : N → X`, of a bordism `W`
with incoming end `i : M → W` and outgoing end `j : N → W` in the field theory of the target `X`:
the count of the maps `W → X` with these restrictions to the two ends.  The maps that restrict to
`g` on the outgoing end and to a map homotopic to `f` on the incoming end form a space, and the
count is its homotopy cardinality.  For a finite discrete `X` it is the number of the locally
constant maps `W → X` that restrict to `f` and `g`.

See more: teleman-five-lectures-tft p.2
See more: teleman-five-lectures-tft p.4
Convention: the components of the space of maps are weighted by the homotopy that is trivial on the outgoing end, as in the source; no manifold structure enters, so the ends may be any maps into any space. -/
def matrixEntry (i : C(M, W)) (j : C(N, W)) (f : C(M, X)) (g : C(N, X)) : ℚ :=
  Topology.homotopyCardinality {Φ : C(W, X) // (Φ.comp i).Homotopic f ∧ Φ.comp j = g}

end Published2.FiniteHomotopyTheory
