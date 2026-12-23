import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient.Construction
import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient.Concat
import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient.Slide


universe u

namespace LinearChordDiagram

open PrintQuotient

theorem single_concat_rotation_sub_mem (R : Type u) [CommRing R] (A B : LinearChordDiagram)
    {D E : LinearChordDiagram} (h : IsCutShift D E) :
    Finsupp.single (A.concat (D.concat B)) (1 : R) - Finsupp.single (A.concat (E.concat B)) 1 ∈
      linFourTerm R := by
  have := linFourTerm_le_comap R fourTermConcatLeft A (slideRotation R D E B h)
  rwa [Submodule.mem_comap, map_sub, leftMul_single, leftMul_single] at this

end LinearChordDiagram
