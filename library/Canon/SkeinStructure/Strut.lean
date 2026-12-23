/-
The strut among open Jacobi diagrams.
-/
import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# The strut

The strut is the open Jacobi diagram that consists of one edge between two univalent vertices.
It spans the part of degree one without trivalent vertices.

## Main definitions

* `SkeinStructure.strut k`: the strut in `Jacobi.OpenSpace k`.
-/

noncomputable section

namespace SkeinStructure

open Jacobi

/-- The **strut** `s` in the space `B` of open Jacobi diagrams over `k`: the class of the diagram
with two univalent vertices, one edge joining them and no trivalent vertex.

See more: cdm-vassiliev-book p.152 -/
def strut (k : Type*) [CommRing k] : OpenSpace k :=
  TangleSpace.of k _ SmallDiagram.strut

end SkeinStructure

end
