/-
The weight parts of the crystal lattice of the negative part of a quantum group.
-/
import Canon.Crystal.Infinity

/-!
# The parts of `L(∞)` in the weight spaces

The crystal lattice `L(∞)` of the negative part `f` of the quantum group of a Cartan datum is the
direct sum of its parts in the weight spaces of `f`.

## Main definition

* `Published3.QuantumCrystal.latticePart C ν`: the part `L(∞)_ν`.
-/

namespace Published3.QuantumCrystal

open _root_.QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The part `L(∞)_ν` of the crystal lattice `L(∞)` of the negative part `f` of the quantum group:
the elements of `L(∞)` that lie in the weight space `f_ν`.  It is a module over the ring `A₀` of
rational functions regular at `q = 0`.

See more: kashiwara-saito-geometric-crystal p.5
Convention: `ν` counts the generators, so `f_ν` is the part of weight `-∑ i, ν_i α_i`. -/
noncomputable def latticePart (ν : I →₀ ℕ) :
    Submodule Crystal.regularAtZero (LusztigAlgebraB C) :=
  LusztigAlgebraB.crystalLattice C ⊓
    (LusztigAlgebraB.weightSpace C ν).restrictScalars Crystal.regularAtZero

end Published3.QuantumCrystal
