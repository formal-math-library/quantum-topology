import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `7₅`

Seven ideal tetrahedra over `ℤ[u]`, where
`u ^ 8 - u ^ 7 + 3 * u ^ 5 - 3 * u ^ 4 - u ^ 3 + 2 * u ^ 2 - u - 1 = 0` and `u` is near
`0.572726 + 0.717749 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SevenFive.gluingData_isValid`
* `VolumeConjecture.Expansion.SevenFive.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SevenFive

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [1, 1, -2, 1, 3, -3, 0, 1]
  prec := 600
  centre :=
    (2376536170996405576163111059335236778511782869113904616700596350829913474833971053727407660694878167718469468420413992022337865218415776673102341107824731269762177323599098851132735,
      2978310927432895804456314782620824767402652839840777838965865891778190625572464138922682346119242786203709511457851438621663637354980977023657055466388361401983962705244810895540943)
  radius := 2 ^ 530

/-- The seven tetrahedra with their pairings and edges. -/
def gluingData : GluingData 7 where
  root := rootData
  vertex :=
    ![
      ![([1], []), ([], [2, -2, -2, 6, -3, -1, 2, -1]), ([-1], [-1]),
        ([-4, 3, 6, -11, 5, 3, -4, 2], [0, 1])],
      ![([-1], [-1]), ([-2, 0, 4, -5, 2, 2, -2, 1], [2, -2, -2, 6, -3, -1, 2, -1]),
        ([], [2, -2, -2, 6, -3, -1, 2, -1]), ([1], [])],
      ![([-4, 2, 3, -11, 7, 2, -4, 3], [-1]),
        ([2, 0, -4, 5, -2, -2, 2, -1], [4, -2, -6, 11, -5, -3, 4, -2]),
        ([], [2, -2, -2, 6, -3, -1, 2, -1]), ([4, -3, -6, 11, -5, -3, 4, -2], [0, -1])],
      ![([1], []), ([], [2, -2, -2, 6, -3, -1, 2, -1]), ([-4, 3, 6, -11, 5, 3, -4, 2], [0, 1]),
        ([4, -2, -3, 11, -7, -2, 4, -3], [1])],
      ![([1, -3, -2, 5, -3, -1, 2, -1], [0, -1]), ([-1], [-1]),
        ([-4, 3, 6, -11, 5, 3, -4, 2], [0, 1]), ([1], [])],
      ![([-1], [-1]), ([-4, 3, 6, -11, 5, 3, -4, 2], [0, 1]),
        ([], [2, -2, -2, 6, -3, -1, 2, -1]),
        ([2, 0, -4, 5, -2, -2, 2, -1], [4, -2, -6, 11, -5, -3, 4, -2])],
      ![([1, -3, -2, 5, -3, -1, 2, -1], [0, -1]), ([-4, 3, 6, -11, 5, 3, -4, 2], [0, 1]),
        ([10, -2, -11, 23, -11, -6, 8, -5], [1]), ([1], [])]]
  neighbour :=
    ![![5, 4, 3, 1], ![5, 0, 3, 5], ![5, 3, 6, 6], ![2, 4, 1, 0], ![0, 6, 3, 6], ![2, 1, 1, 0],
      ![2, 2, 4, 4]]
  across :=
    ![![![3, 2, 0, 1], ![3, 0, 1, 2], ![0, 1, 3, 2], ![3, 2, 0, 1]],
      ![![1, 2, 3, 0], ![2, 3, 1, 0], ![3, 1, 2, 0], ![0, 1, 3, 2]],
      ![![0, 3, 2, 1], ![3, 0, 1, 2], ![1, 3, 0, 2], ![0, 3, 2, 1]],
      ![![1, 2, 3, 0], ![3, 2, 0, 1], ![3, 1, 2, 0], ![0, 1, 3, 2]],
      ![![1, 2, 3, 0], ![0, 2, 1, 3], ![2, 3, 1, 0], ![1, 0, 2, 3]],
      ![![0, 3, 2, 1], ![3, 0, 1, 2], ![0, 1, 3, 2], ![2, 3, 1, 0]],
      ![![2, 0, 3, 1], ![0, 3, 2, 1], ![0, 2, 1, 3], ![1, 0, 2, 3]]]
  pairing :=
    let A : MatrixData :=
      ⟨1, [-1], [-3, 2, 3, -11, 7, 2, -4, 3], [-1], [-4, 2, 3, -11, 7, 2, -4, 3]⟩
    let B : MatrixData :=
      ⟨1, [-1], [-3, 2, 3, -11, 7, 2, -4, 3], [], [-1]⟩
    let C : MatrixData :=
      ⟨1, [-2, 2, 3, -11, 7, 2, -4, 3], [3, -2, -3, 11, -7, -2, 4, -3],
        [-3, 2, 3, -11, 7, 2, -4, 3], [4, -2, -3, 11, -7, -2, 4, -3]⟩
    let D : MatrixData :=
      ⟨1, [0, -4, 6, 1, -4, 2, 0, -1], [-10, 10, 10, -33, 18, 6, -12, 7],
        [-4, 2, 6, -11, 5, 3, -4, 2], [2, 0, -4, 5, -2, -2, 2, -1]⟩
    let E : MatrixData :=
      ⟨1, [2, 1, -8, 5, 1, -3, 2], [6, -7, -4, 22, -13, -3, 8, -5],
        [4, -2, -6, 11, -5, -3, 4, -2], [-2, 0, 4, -5, 2, 2, -2, 1]⟩
    let F : MatrixData :=
      ⟨1, [-1, -1, -3, 2, 0, -1, 1], [0, 4, 5, -7, 3, 2, -3, 1],
        [1, -2, -2, 5, -3, -1, 2, -1], [-1, 3, 2, -5, 3, 1, -2, 1]⟩
    let I := MatrixData.one
    ![![I, I, I, I], ![A, I, B, C], ![I, I, D, E], ![I, B.adj, B.adj, I], ![I, I, B, F],
      ![I, A.adj, C.adj, I], ![D.adj, E.adj, I, F.adj]]
  cycles := [(0, 0, 1, 8), (0, 0, 2, 4), (0, 0, 3, 7), (0, 1, 3, 4), (0, 2, 3, 7), (1, 1, 2, 6),
    (2, 0, 3, 6)]
  shapeEdge := ![(0, 3), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)]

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
def rank : Fin 7 → Fin 4 → Fin 4 :=
  ![![0, 2, 1, 3], ![1, 3, 2, 0], ![1, 0, 2, 3], ![0, 2, 3, 1], ![2, 1, 3, 0], ![0, 3, 2, 1],
    ![1, 2, 3, 0]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![false, true, false, true, true, false, false] = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenFive
