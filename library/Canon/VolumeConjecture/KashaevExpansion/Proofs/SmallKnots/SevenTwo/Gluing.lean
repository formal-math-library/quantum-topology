import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `7₂`

Four ideal tetrahedra over `ℤ[u]`, where `u ^ 5 + 4 * u ^ 4 + 2 * u ^ 3 + 3 * u ^ 2 - 2 * u + 1 = 0` and `u` is near
`0.304213 + 0.337334 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.gluingData_isValid`
* `VolumeConjecture.Expansion.SevenTwo.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SevenTwo

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [-1, 2, -3, -2, -4]
  prec := 300
  centre :=
    (619693384049525182230726267872744790254529709649622230621325973114147143566927643756247216,
      687161977482626246825703254109551417279409241356965149129091198294165214620410523196191834)
  radius := 2 ^ 248

/-- The four tetrahedra with their pairings and edges. -/
def gluingData : GluingData 4 where
  root := rootData
  vertex :=
    ![
      ![([11], []), ([], [-8, 1, 4, 19, 5]), ([15, -28, -35, -37, -8], [15, -28, -35, -37, -8]),
        ([-22, 33, 22, 44, 11], [-11, 33, 22, 44, 11])],
      ![([5, 20, 14, 6, 1], [8, -1, -4, -19, -5]),
        ([-22, 33, 22, 44, 11], [-11, 33, 22, 44, 11]), ([], [-8, 1, 4, 19, 5]), ([11], [])],
      ![([-15, 28, 35, 37, 8], [10, 7, 17, 12, 2]), ([11], []),
        ([5, 20, 14, 6, 1], [8, -1, -4, -19, -5]), ([], [8, -1, -4, -19, -5])],
      ![([], [-8, 1, 4, 19, 5]), ([11], []), ([15, -28, -35, -37, -8], [15, -28, -35, -37, -8]),
        ([11], [10, 7, 17, 12, 2])]]
  neighbour :=
    ![![0, 0, 1, 3], ![0, 2, 2, 3], ![1, 1, 3, 3], ![1, 2, 2, 0]]
  across :=
    ![![![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 0, 1], ![1, 0, 2, 3]],
      ![![2, 3, 1, 0], ![2, 0, 3, 1], ![2, 3, 1, 0], ![3, 1, 2, 0]],
      ![![1, 3, 0, 2], ![3, 2, 0, 1], ![2, 3, 1, 0], ![1, 3, 0, 2]],
      ![![3, 1, 2, 0], ![3, 2, 0, 1], ![2, 0, 3, 1], ![1, 0, 2, 3]]]
  pairing :=
    let A : MatrixData :=
      ⟨33, [69, -87, -117, -168, -39], [-76, 70, 82, 131, 31], [45, -84, -105, -111, -24],
        [-45, 84, 105, 111, 24]⟩
    let B : MatrixData :=
      ⟨33, [-45, 84, 105, 111, 24], [76, -70, -82, -131, -31], [30, 21, 51, 36, 6],
        [-21, -84, -105, -111, -24]⟩
    let C : MatrixData :=
      ⟨1, [1, -4, -2, -4, -1], [-2, 3, 2, 4, 1], [1, -3, -2, -4, -1], [-2, 3, 2, 4, 1]⟩
    let D : MatrixData :=
      ⟨11, [11], [], [10, 7, 17, 12, 2], [11]⟩
    let E : MatrixData :=
      ⟨33, [-33], [14, 67, 70, 74, 16], [-30, -21, -51, -36, -6], [-45, 84, 105, 111, 24]⟩
    let I := MatrixData.one
    ![![A, A.adj, I, I], ![I, I, B, C], ![I, B.adj, D, E], ![C.adj, D.adj, E.adj, I]]
  cycles := [(0, 0, 1, 8), (0, 0, 2, 5), (0, 0, 3, 5), (1, 0, 1, 6)]
  shapeEdge := ![(0, 3), (0, 1), (0, 1), (0, 1)]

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
def rank : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![1, 2, 3, 0], ![1, 0, 2, 3], ![3, 1, 2, 0]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![true, false, false, false] = true := by
  decide +kernel

/-- The ball holds no second root. -/
theorem rootUnique : gluingData.root.rootUnique = true := by decide +kernel

end VolumeConjecture.Expansion.SevenTwo
