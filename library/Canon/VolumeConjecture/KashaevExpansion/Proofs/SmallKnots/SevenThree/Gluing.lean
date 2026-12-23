import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `7₃`

Five ideal tetrahedra over `ℤ[u]`, where `u ^ 6 + u ^ 5 - u ^ 4 + 2 * u ^ 3 + u ^ 2 - 2 * u + 1 = 0` and `u` is near
`0.462019 + 1.043572 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SevenThree.gluingData_isValid`
* `VolumeConjecture.Expansion.SevenThree.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SevenThree

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [-1, 2, -1, -2, 1, -1]
  prec := 300
  centre :=
    (941148668894020015073846704859615675264116990451593584455303064049663244997648029168025921,
      2125793981457747850454974249605910603000353592741987989662768075570118379003765511238119452)
  radius := 2 ^ 257

/-- The five tetrahedra with their pairings and edges. -/
def gluingData : GluingData 5 where
  root := rootData
  vertex :=
    ![
      ![([3], []), ([], [3]), ([-2, -4, -3, -1, -2, -1], [-2, -4, -3, -1, -2, -1]),
        ([4, -4, 0, 2, -2, -1], [4, -4, -6, 2, -5, -4])],
      ![([3], []), ([], [3]), ([4, -4, 0, 2, -2, -1], [4, -4, -6, 2, -5, -4]),
        ([-4, 4, 0, -2, 2, 1], [-1, 1, 3, 1, 2, 1])],
      ![([4, -4, -6, 2, -5, -4], [7, -10, -3, 2, -8, -4]), ([], [3]), ([3], [3, 0, -3]),
        ([2, 4, 3, 1, 2, 1], [2, 4, 3, 1, 2, 1])],
      ![([3], [3, 0, -3]), ([], [3]), ([-4, 4, 0, -2, 2, 1], [-4, 4, 6, -2, 5, 4]),
        ([-2, -4, -3, -1, -2, -1], [-2, -4, -3, -1, -2, -1])],
      ![([4, -4, 0, 2, -2, -1], [4, -4, -6, 2, -5, -4]),
        ([-2, -4, -3, -1, -2, -1], [-2, -4, -3, -1, -2, -1]), ([3], []),
        ([1, -7, -3, -1, -2, -1], [-2, -4, -3, -1, -2, -1])]]
  neighbour :=
    ![![3, 4, 1, 4], ![2, 3, 3, 0], ![3, 1, 4, 4], ![0, 1, 2, 1], ![0, 2, 2, 0]]
  across :=
    ![![![0, 1, 3, 2], ![2, 3, 1, 0], ![0, 1, 3, 2], ![3, 1, 2, 0]],
      ![![1, 0, 2, 3], ![3, 1, 2, 0], ![0, 1, 3, 2], ![0, 1, 3, 2]],
      ![![2, 1, 0, 3], ![1, 0, 2, 3], ![0, 2, 1, 3], ![0, 1, 3, 2]],
      ![![0, 1, 3, 2], ![3, 1, 2, 0], ![2, 1, 0, 3], ![0, 1, 3, 2]],
      ![![3, 1, 2, 0], ![0, 2, 1, 3], ![0, 1, 3, 2], ![3, 2, 0, 1]]]
  pairing :=
    let A : MatrixData :=
      ⟨3, [1, -7, -3, -1, -2, -1], [2, 4, 3, 1, 2, 1], [-2, -4, -3, -1, -2, -1],
        [2, 4, 3, 1, 2, 1]⟩
    let B : MatrixData :=
      ⟨3, [-1, 10, 9, 4, 8, 4], [4, -4, -6, 2, -5, -4], [-1, 10, 12, 4, 8, 4],
        [7, -10, -3, 2, -8, -4]⟩
    let C : MatrixData :=
      ⟨3, [-2, -4, -3, -1, -2, -1], [-1, 1, 3, 1, 2, 1], [-2, -4, -3, -1, -2, -1],
        [-4, 4, 3, 1, 2, 1]⟩
    let D : MatrixData :=
      ⟨1, [1], [], [1, 0, -1], [1]⟩
    let E : MatrixData :=
      ⟨1, [-1, -2, 1], [1], [-1], []⟩
    let F : MatrixData :=
      ⟨3, [-2, -10, -3, -1, -2, -1], [2, 4, 3, 1, 2, 1], [-5, -7, -3, -1, -2, -1],
        [2, 4, 3, 1, 2, 1]⟩
    let I := MatrixData.one
    ![![I, I, I, A], ![B, C, D, I], ![I, B.adj, E, F], ![I, C.adj, I, D.adj],
      ![A.adj, E.adj, F.adj, I]]
  cycles := [(0, 0, 1, 5), (0, 0, 2, 6), (0, 0, 3, 7), (0, 1, 3, 7), (1, 0, 3, 5)]
  shapeEdge := ![(0, 1), (0, 2), (0, 1), (0, 1), (0, 1)]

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
  ![![0, 3, 1, 2], ![0, 3, 2, 1], ![3, 2, 1, 0], ![1, 3, 2, 0], ![3, 2, 1, 0]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![true, false, true, true, true] = true := by
  decide +kernel


end VolumeConjecture.Expansion.SevenThree
