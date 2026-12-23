/-
Simply laced Cartan data and the types `A`, `D`, `E`.
-/
import Canon.RootSystem.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Simply laced Cartan data and the types `A`, `D`, `E`

* `QuantumGroup.CartanDatum.IsSimplyLaced`: every `i · i` equals `2` and every other `i · j` is
  `0` or `-1`, so that the Dynkin diagram is a graph with simple edges.
* `QuantumGroup.CartanDatum.IsADE`: simply laced of finite type, so that every component of the
  Dynkin diagram is one of `A_n`, `D_n`, `E₆`, `E₇`, `E₈`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A Cartan datum is simply laced when all symmetrizers are `1`, so that `i · i = 2`, and the
Cartan integers of distinct indices are `0` or `-1`: two nodes of the Dynkin diagram are joined
by at most a single edge.

See more: kirillov-jr-lie-groups-lie-algebras p.106
See more: standard textbooks
Convention: all roots have square length `2`, so the symmetrizers are `1` and not only equal; multiple bonds are excluded, the affine datum with Cartan integers `-2` too, and finite type is not asked. -/
def IsSimplyLaced : Prop :=
  (∀ i, C.d i = 1) ∧ C.cartan.IsSimplyLaced

/-- A Cartan datum is of type `A`, `D`, `E` when it is simply laced and of finite type: these are
the data of the semisimple Lie algebras whose Dynkin diagram is a disjoint union of diagrams
`A_n`, `D_n`, `E₆`, `E₇`, `E₈`.

See more: kirillov-jr-lie-groups-lie-algebras p.106
See more: standard textbooks
Convention: the types are read semisimply, so several components are allowed, and finite type is positive definiteness of the form, equivalent to the list of diagrams. -/
def IsADE [Fintype I] : Prop :=
  C.IsSimplyLaced ∧ C.IsFiniteType

end CartanDatum

end QuantumGroup
