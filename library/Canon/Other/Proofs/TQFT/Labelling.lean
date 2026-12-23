import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Labellings of components

## Main definitions

* `componentCount M`: the number of components of `M`.
* `Labelling M`: the numberings of the components of `M`.
-/

namespace Canon.TQFT

universe w

variable (M : Type w) [TopologicalSpace M]

/-- The number of connected components of a space.



-/
noncomputable abbrev componentCount : ℕ := Nat.card (ConnectedComponents M)

/-- A labelling of the components of a space with `n` components: a bijection from the numbers
below `n` to the set of components.



-/
abbrev Labelling : Type w := Fin (componentCount M) ≃ ConnectedComponents M

end Canon.TQFT
