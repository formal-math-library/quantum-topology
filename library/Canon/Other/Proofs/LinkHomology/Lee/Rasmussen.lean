import Canon.Other.Proofs.LinkHomology.Lee.Basic
import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Rasmussen's invariant

The degree of a class in Lee homology is the last index of the quantum filtration at which the
class still occurs. For a knot the least and the greatest of these degrees are `s ∓ 1`, where `s`
is Rasmussen's invariant. That the invariant depends on the knot alone is a theorem, so for knots
in space it is given as a relation.
-/

namespace Canon.LinkHomology

variable (D : LinkDiagram)

/-- A class of Lee homology has filtration degree `j` when it lies in the `j`-th piece of the
filtration and not in the next one; the class `0` has no degree.


-/
def HasFiltrationDegree (a : leeHomology D) (j : ℤ) : Prop :=
  a ∈ leeHomologyFiltration D j ∧ a ∉ leeHomologyFiltration D (j + 1)

/-- `s_min`: the least filtration degree of a class in Lee homology.


-/
noncomputable def sMin : ℤ := sInf {j | ∃ a, HasFiltrationDegree D a j}

/-- `s_max`: the greatest filtration degree of a class in Lee homology.


-/
noncomputable def sMax : ℤ := sSup {j | ∃ a, HasFiltrationDegree D a j}

/-- Rasmussen's `s` of a diagram, `s_min + 1`; for a knot diagram it is also `s_max - 1`.


-/
noncomputable def rasmussenInvariant : ℤ := sMin D + 1

/-- `s` is a value of Rasmussen's invariant on the knot `K`: some planar diagram of `K` has it.
Independence of the diagram is a theorem and is not built in.


-/
def IsRasmussenInvariant (K : Knot) (s : ℤ) : Prop :=
  ∃ D : LinkDiagram, D.IsPlanar ∧ D.Represents K.1 ∧ rasmussenInvariant D = s

end Canon.LinkHomology
