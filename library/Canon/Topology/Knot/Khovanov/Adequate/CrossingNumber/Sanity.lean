import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set

namespace Khovanov

noncomputable def adequateEmptyDiagram : PlaneDiagram where
  n := 0
  toFun i := i.elim0
  smooth i := i.elim0
  periodic i := i.elim0
  eq i := i.elim0
  deriv_ne_zero i := i.elim0
  no_triple i := i.elim0
  transverse i := i.elim0
  finite := finite_empty.subset fun _ ⟨i, _⟩ => i.elim0

theorem crossings_emptyDiagram : adequateEmptyDiagram.crossings = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0

theorem crossingFinset_emptyDiagram : adequateEmptyDiagram.crossingFinset = ∅ :=
  Set.Finite.toFinset_eq_empty.2 crossings_emptyDiagram

end Khovanov
