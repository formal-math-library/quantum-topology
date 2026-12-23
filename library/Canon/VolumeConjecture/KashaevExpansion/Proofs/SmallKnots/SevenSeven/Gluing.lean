import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `7₇`

Eight ideal tetrahedra over `ℤ[u]`, where `u ^ 4 + u ^ 2 + u + 1 = 0` and `u` is near
`0.547424 + 1.120873 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.gluingData_isValid`
* `VolumeConjecture.Expansion.SevenSeven.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SevenSeven

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [-1, -1, -1, 0]
  prec := 300
  centre :=
    (1115121963873341033779425280268416504131136362992858312310900912135727745526698391871675766,
      2283259623921380362414365320605812278408340654543374971104985150400455153519539114575654130)
  radius := 2 ^ 235

/-- The eight tetrahedra with their pairings and edges. -/
def gluingData : GluingData 8 where
  root := rootData
  vertex :=
    ![
      ![([1], []), ([], [-1, 0, 0, -1]), ([1, 0, 0, 1], [1, 0, 0, 1]),
        ([1, 1, 0, 1], [2, 1, 0, 1])],
      ![([1, 0, 0, 1], [1, 0, 0, 1]), ([], [-1, 0, 0, -1]), ([1], []), ([1], [2, 1, 0, 1])],
      ![([1], []), ([0, -1, 1], [-1, -1, 1, -1]), ([-1, 0, 1, -1], [-1, 0, 0, -1]),
        ([-1, -1, 0, -1], [-2, -1, 0, -1])],
      ![([-1, -1, 0, -1], [-1, -1, 1, -1]), ([1], []), ([-1, -1, 0, -1], [-2, -1, 0, -1]),
        ([], [-1, 0, 0, -1])],
      ![([1, 0, 0, 1], [1, 0, 0, 1]), ([1, 1, 0, 1], [2, 1, 0, 1]), ([], [1, 0, 0, 1]),
        ([-1], [0, 1, 0, 1])],
      ![([1, 0, 0, 1], [1, 0, 0, 1]), ([1], []), ([1, 1, 0, 1], [2, 1, 0, 1]),
        ([0, 1, -1], [1, 1, -1, 1])],
      ![([1], []), ([0, 1, -1], [1, 1, -1, 1]), ([1, 0, 0, 1], [1, 0, 0, 1]),
        ([0, 0, -1], [1, 1, -1, 1])],
      ![([], [1, 0, 0, 1]), ([1], [2]), ([1, 0, 0, 1], [1, 0, 0, 1]), ([-1], [0, 1, 0, 1])]]
  neighbour :=
    ![![4, 5, 3, 1], ![7, 2, 6, 0], ![6, 1, 5, 6], ![0, 4, 4, 7], ![3, 7, 3, 0], ![2, 7, 6, 0],
      ![1, 2, 2, 5], ![3, 4, 1, 5]]
  across :=
    ![![![3, 2, 0, 1], ![1, 3, 0, 2], ![1, 3, 0, 2], ![2, 1, 0, 3]],
      ![![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 0, 3], ![2, 1, 0, 3]],
      ![![2, 1, 0, 3], ![2, 1, 0, 3], ![1, 3, 0, 2], ![0, 3, 2, 1]],
      ![![2, 0, 3, 1], ![0, 2, 1, 3], ![1, 3, 0, 2], ![2, 3, 1, 0]],
      ![![2, 0, 3, 1], ![2, 1, 0, 3], ![0, 2, 1, 3], ![2, 3, 1, 0]],
      ![![2, 0, 3, 1], ![2, 3, 1, 0], ![2, 0, 3, 1], ![2, 0, 3, 1]],
      ![![2, 1, 0, 3], ![0, 3, 2, 1], ![2, 1, 0, 3], ![1, 3, 0, 2]],
      ![![3, 2, 0, 1], ![2, 1, 0, 3], ![1, 3, 0, 2], ![3, 2, 0, 1]]]
  pairing :=
    let A : MatrixData :=
      ⟨1, [-1], [], [0, 1, 0, 1], [-1]⟩
    let B : MatrixData :=
      ⟨2, [2], [1, 2, 1, 1], [], [2]⟩
    let C : MatrixData :=
      ⟨1, [-1, 1, 0, 1], [0, -1, 0, -1], [0, 1, 0, 1], [-1, -1, 0, -1]⟩
    let D : MatrixData :=
      ⟨1, [1, 0, 1, -1], [-1, -1, -2], [-1, 0, 0, -1], [1, 0, -1, 1]⟩
    let E : MatrixData :=
      ⟨2, [-4, 0, -2], [1, 0, 1, 1], [-2, 2, -2, 2], [0, 0, 2]⟩
    let F : MatrixData :=
      ⟨2, [-2], [1, 2, 1, 1], [0, 2, 0, 2], [0, 2, 2]⟩
    let I := MatrixData.one
    ![![I, I, I, I], ![A, B, C, I], ![D, B.adj, I, B.adj], ![I, E, A, F], ![A.adj, I, E.adj, I],
      ![I, C.adj, I, I], ![C.adj, B, D.adj, I], ![F.adj, I, A.adj, C]]
  cycles := [(0, 0, 1, 5), (0, 0, 2, 5), (0, 0, 3, 6), (0, 1, 2, 6), (0, 1, 3, 8), (0, 2, 3, 5),
    (1, 0, 3, 8), (1, 1, 3, 5)]
  shapeEdge := ![(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)]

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
def rank : Fin 8 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![2, 1, 0, 3], ![0, 2, 1, 3], ![2, 0, 3, 1], ![2, 3, 1, 0], ![2, 0, 3, 1],
    ![0, 1, 2, 3], ![1, 3, 2, 0]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![true, false, false, false, false, false, true, true] = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenSeven
