import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `6₁`

Four ideal tetrahedra over `ℤ[u]`, `u ^ 4 + u ^ 2 - u + 1 = 0` with `u` in the first quadrant: the
table and the vectors of `Canon.SixOne.gluing`, as data for the tests.

## Main results

* `VolumeConjecture.Expansion.SixOne.gluingData_isValid`
* `VolumeConjecture.Expansion.SixOne.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SixOne

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [-1, 1, -1, 0]
  prec := 300
  centre :=
    (1115121963873341033779425280268416504131136362992858312310900912135727745526698391871675766,
      1192994152239173166586614272505109937354533471869413743704491693195271225194778205562319604)
  radius := 2 ^ 230

/-- The four tetrahedra with their pairings and edges. -/
def gluingData : GluingData 4 where
  root := rootData
  vertex :=
    ![![([1], []), ([], [0, 1]), ([1, -1, -1, -1], [0, -1, -1, -1]), ([1], [1])],
      ![([1], []), ([1, -1, -1, -2], [0, -1, -1, -1]), ([1, -1, -1, -1], [0, -1, -1, -1]),
        ([1], [1])],
      ![([1, -1, -1, -1], [0, -1, -1, -1]), ([1, -1, 0, -1], [0, -1]), ([], [0, 1]), ([1], [])],
      ![([1, -1, -1, -1], [0, -1, -1, -1]), ([1, -1, 0, -1], [1, -2, 0, -1]), ([], [0, 1]),
        ([1], [1])]]
  neighbour := ![![3, 1, 3, 2], ![3, 0, 2, 2], ![3, 0, 1, 1], ![2, 0, 0, 1]]
  across :=
    ![![![1, 2, 0, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![3, 2, 0, 1]],
      ![![3, 0, 1, 2], ![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 3, 1, 2]],
      ![![0, 1, 2, 3], ![2, 3, 1, 0], ![0, 2, 3, 1], ![1, 0, 3, 2]],
      ![![0, 1, 2, 3], ![2, 0, 1, 3], ![0, 1, 2, 3], ![1, 2, 3, 0]]]
  pairing :=
    let T : MatrixData := ⟨1, [1], [], [1], [1]⟩
    let A : MatrixData :=
      ⟨1, [1, -1, -1, -1], [0, 1, 1, 1], [0, -1, -1, -1], [1, 1, 1, 1]⟩
    let M : MatrixData :=
      ⟨1, [1, -1, -1, -1], [-2, 0, 0, 1], [0, -1, -1, -1], [-1, 1, 1, 2]⟩
    let B : MatrixData := ⟨1, [-1, 1, 0, 1], [1, -1, 0, -1], [0, 1], [0, -2]⟩
    let I := MatrixData.one
    ![![I, I, A, I], ![B, I, B, M], ![T, I, M.adj, B.adj], ![T.adj, I, A.adj, B.adj]]
  cycles := [(0, 0, 1, 8), (0, 0, 2, 5), (0, 0, 3, 7), (0, 1, 2, 4)]
  shapeEdge := ![(0, 2), (0, 3), (0, 2), (0, 3)]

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
  ![![1, 3, 2, 0], ![2, 0, 3, 1], ![1, 3, 2, 0], ![1, 3, 2, 0]]

/-- The orders agree on glued faces and only the last ordered tetrahedron is positive. -/
theorem orderTest : gluingData.orderTest rank ![false, false, false, true] = true := by
  decide +kernel


end VolumeConjecture.Expansion.SixOne
