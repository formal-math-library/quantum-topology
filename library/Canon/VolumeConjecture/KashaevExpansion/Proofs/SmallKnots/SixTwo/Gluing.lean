import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `6₂`

Five ideal tetrahedra over `ℤ[u]`, where `u ^ 5 - 2 * u ^ 3 + u ^ 2 + 2 * u - 1 = 0` and `u` is near
`0.964913 + 0.621896 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SixTwo.gluingData_isValid`
* `VolumeConjecture.Expansion.SixTwo.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SixTwo

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [1, -2, -1, 2, 0]
  prec := 300
  centre :=
    (1965563279875386111351627404231503615678128029089316404450099244997443580491598907106367559,
      1266825103083698469771070126888767316037776067271166565738951169128433478588066179983190299)
  radius := 2 ^ 248

/-- The five tetrahedra with their pairings and edges. -/
def gluingData : GluingData 5 where
  root := rootData
  vertex :=
    ![
      ![([1], []), ([], [2, 0, -1, 1, 1]), ([1], [1]), ([-1, 0, 1, 0, -1], [1, 0, -1])],
      ![([1], []), ([-1, 0, 1, 0, -1], [1, 0, -1]), ([1], [1]), ([0, 0, -1], [-1])],
      ![([], [2, 0, -1, 1, 1]), ([-1, 0, 1, 0, -1], [1, 0, -1]),
        ([-1, 1, 1, -1], [-2, 2, 2, -2, -1]), ([1, -1], [-1, -1, 1, -1, -1])],
      ![([], [2, 0, -1, 1, 1]), ([-1, 1], [1, 1, -1, 1, 1]), ([1], [1]),
        ([-1, 0, 1, 0, -1], [1, 0, -1])],
      ![([1], []), ([-1, 0, 1, 0, -1], [1, 0, -1]), ([-1, 1, 1, -1], [2, 0, -2, 0, 1]),
        ([], [2, 0, -1, 1, 1])]]
  neighbour :=
    ![![3, 1, 4, 3], ![4, 2, 2, 0], ![1, 1, 3, 4], ![4, 0, 2, 0], ![1, 3, 0, 2]]
  across :=
    ![![![1, 0, 2, 3], ![0, 3, 2, 1], ![0, 3, 2, 1], ![0, 2, 1, 3]],
      ![![0, 1, 3, 2], ![2, 0, 3, 1], ![0, 2, 1, 3], ![0, 3, 2, 1]],
      ![![1, 3, 0, 2], ![0, 2, 1, 3], ![0, 3, 2, 1], ![0, 2, 1, 3]],
      ![![1, 3, 0, 2], ![1, 0, 2, 3], ![0, 3, 2, 1], ![0, 2, 1, 3]],
      ![![0, 1, 3, 2], ![2, 0, 3, 1], ![0, 3, 2, 1], ![0, 2, 1, 3]]]
  pairing :=
    let A : MatrixData :=
      ⟨1, [], [-1, 1], [2, 0, -1, 1, 1], [-1, 1]⟩
    let B : MatrixData :=
      ⟨1, [1, -1], [-1, 1], [1, -1, -1, 1, 1], [1, 1]⟩
    let C : MatrixData :=
      ⟨1, [-1, 1, 1, -1], [2, -2, -1, 1], [-2, 2, 2, -2, -1], [1, -3, -1, 1]⟩
    let D : MatrixData :=
      ⟨1, [], [-1, 1], [2, 0, -1, 1, 1], [0, 2]⟩
    let E : MatrixData :=
      ⟨1, [0, 2, -1], [1, -2, 1], [-1], [1]⟩
    let I := MatrixData.one
    ![![I, I, I, A], ![B, C, D, I], ![C.adj, D.adj, I, D.adj], ![E, I, I, A.adj],
      ![B.adj, E.adj, I, D]]
  cycles := [(0, 0, 1, 5), (0, 0, 2, 9), (0, 0, 3, 4), (0, 1, 3, 8), (1, 2, 3, 4)]
  shapeEdge := ![(0, 1), (0, 2), (0, 3), (0, 1), (0, 1)]

/-- The data pass the tests. -/
theorem gluingData_isValid : gluingData.IsValid where
  table := by decide +kernel
  det := by decide +kernel
  vertex := by decide +kernel
  flat := by decide +kernel
  opposite := by decide +kernel
  cycles := by decide +kernel
  pairing := by decide +kernel
  shape := by decide +kernel

/-- The ball holds a root. -/
theorem exists_isRoot : ∃ u, gluingData.root.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)

/-- The ranks of the vertices in an order that agrees across the faces. -/
def rank : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2], ![0, 2, 1, 3], ![0, 2, 3, 1]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![true, false, true, false, true] = true := by
  decide +kernel


end VolumeConjecture.Expansion.SixTwo
