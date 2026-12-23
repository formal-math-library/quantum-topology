/-
Serre fibrations of topological spaces.
-/
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Serre fibrations

A map is a Serre fibration when homotopies of cubes in the base lift, given a lift of their start.

## Main definitions

* `ContinuousMap.IsSerreFibration p`: the map `p` is a Serre fibration.
-/

open Topology
open scoped unitInterval

namespace ContinuousMap

/-- A continuous map `p : E → B` is a **Serre fibration** when, for every `n`, a homotopy
`H : Iⁿ × I → B` whose start lifts to `g : Iⁿ → E` lifts to a homotopy `G : Iⁿ × I → E` starting
at `g`.

See more: standard textbooks
Convention: the cubes `Iⁿ` stand for the homeomorphic discs. -/
def IsSerreFibration {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    Prop :=
  ∀ (n : ℕ) (g : C(I^(Fin n), E)) (H : C((I^(Fin n)) × I, B)), (∀ c, H (c, 0) = p (g c)) →
    ∃ G : C((I^(Fin n)) × I, E), (∀ c, G (c, 0) = g c) ∧ p.comp G = H

end ContinuousMap
