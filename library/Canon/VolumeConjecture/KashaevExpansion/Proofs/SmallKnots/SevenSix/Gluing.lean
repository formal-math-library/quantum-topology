import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `7₆`

Eight ideal tetrahedra over `ℤ[u]`, where `u ^ 9 - u ^ 8 - 2 * u ^ 7 + 4 * u ^ 6 - u ^ 5 - 9 * u ^ 4 + 15 * u ^ 3 - 12 * u ^ 2 + 5 * u - 1 = 0` and `u` is near
`0.425734 + 0.444312 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SevenSix.gluingData_isValid`
* `VolumeConjecture.Expansion.SevenSix.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SevenSix

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [1, -5, 12, -15, 9, 1, -4, 2, 1]
  prec := 600
  centre :=
    (1766589191063965709449940225375622558885457985158564610317097786904244382551551841539608507778762988108808681417173882291097335380461721758108685515378441979467873695418195098741446,
      1843679715553350863371606622007672307995924491314657927432509766074878012962370098188347728484655630410580066601795885371634331316800556198758958360372931856603179436280107993451782)
  radius := 2 ^ 538

/-- The null vectors at the vertices. -/
def vertices : Fin 8 → Fin 4 → List ℤ × List ℤ :=
  ![
    ![([1], []), ([], [1, -13, 32, -35, 6, 9, -10, -1, 4]),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-8, 24, -32, 12, 4, -9, 2, 3, -1]),
      ([1, 4, -12, 17, -3, -3, 5, 0, -2], [1, 3, -12, 17, -3, -3, 5, 0, -2])],
    ![([], [1, -13, 32, -35, 6, 9, -10, -1, 4]), ([1], []),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-8, 24, -32, 12, 4, -9, 2, 3, -1]),
      ([0, 12, -32, 40, -8, -8, 12, 0, -5], [-3, 11, -16, 9, 1, -4, 2, 1, -1])],
    ![([0, -12, 32, -40, 8, 8, -12, 0, 5], [-3, -1, 17, -31, 9, 4, -10, 1, 4]),
      ([], [1, -13, 32, -35, 6, 9, -10, -1, 4]),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-8, 24, -32, 12, 4, -9, 2, 3, -1]),
      ([17, -60, 96, -59, -2, 27, -14, -7, 6], [17, -61, 96, -59, -2, 27, -14, -7, 6])],
    ![([], [1, -13, 32, -35, 6, 9, -10, -1, 4]),
      ([0, -12, 32, -40, 8, 8, -12, 0, 5], [-3, -1, 17, -31, 9, 4, -10, 1, 4]),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-8, 24, -32, 12, 4, -9, 2, 3, -1]),
      ([1, 4, -12, 17, -3, -3, 5, 0, -2], [1, 3, -12, 17, -3, -3, 5, 0, -2])],
    ![([1], []), ([1, 4, -12, 17, -3, -3, 5, 0, -2], [1, 3, -12, 17, -3, -3, 5, 0, -2]),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-8, 24, -32, 12, 4, -9, 2, 3, -1]),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-3, 11, -16, 9, 1, -4, 2, 1, -1])],
    ![([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-3, 11, -16, 9, 1, -4, 2, 1, -1]),
      ([-1, -4, 12, -17, 3, 3, -5, 0, 2], [-1, -3, 12, -17, 3, 3, -5, 0, 2]),
      ([8, -24, 32, -12, -4, 9, -2, -3, 1], [8, -24, 32, -12, -4, 9, -2, -3, 1]),
      ([-13, 36, -42, 9, 10, -13, -1, 5], [-14, 49, -74, 44, 4, -22, 9, 6, -4])],
    ![([0, -12, 32, -40, 8, 8, -12, 0, 5], [-3, -1, 17, -31, 9, 4, -10, 1, 4]),
      ([], [1, -13, 32, -35, 6, 9, -10, -1, 4]),
      ([-17, 60, -96, 59, 2, -27, 14, 7, -6], [-8, 45, -90, 78, -9, -24, 22, 4, -9]),
      ([1, 4, -12, 17, -3, -3, 5, 0, -2], [1, 3, -12, 17, -3, -3, 5, 0, -2])],
    ![([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-8, 24, -32, 12, 4, -9, 2, 3, -1]),
      ([-8, 24, -32, 12, 4, -9, 2, 3, -1], [-3, 11, -16, 9, 1, -4, 2, 1, -1]),
      ([1, -12, 32, -35, 6, 9, -10, -1, 4], [1, -13, 32, -35, 6, 9, -10, -1, 4]), ([1], [])]]

/-- The pairings. -/
def pairings : Fin 8 → Fin 4 → MatrixData :=
  let A : MatrixData :=
    ⟨1, [-8, 24, -32, 12, 4, -9, 2, 3, -1], [22, -96, 179, -157, 15, 48, -43, -8, 18],
      [-8, 24, -32, 12, 4, -9, 2, 3, -1], [10, -24, 32, -12, -4, 9, -2, -3, 1]⟩
  let B : MatrixData :=
    ⟨1, [0, -12, 32, -40, 8, 8, -12, 0, 5], [-22, 96, -179, 157, -15, -48, 43, 8, -18],
      [-3, -1, 17, -31, 9, 4, -10, 1, 4], [-2, 12, -32, 40, -8, -8, 12, 0, -5]⟩
  let C : MatrixData :=
    ⟨1, [0, 12, -32, 40, -8, -8, 12, 0, -5], [22, -96, 179, -157, 15, 48, -43, -8, 18],
      [11, -35, 46, -17, -7, 14, -2, -5, 1], [10, -24, 32, -12, -4, 9, -2, -3, 1]⟩
  let D : MatrixData :=
    ⟨1, [1, -12, 32, -35, 6, 9, -10, -1, 4], [-29, 75, -97, 19, 19, -29, 0, 12],
      [1, -13, 32, -35, 6, 9, -10, -1, 4], []⟩
  let E : MatrixData :=
    ⟨1, [15, -84, 164, -143, 14, 45, -39, -8, 16],
      [-16, 84, -164, 143, -14, -45, 39, 8, -16], [16, -84, 164, -143, 14, 45, -39, -8, 16],
      [-17, 84, -164, 143, -14, -45, 39, 8, -16]⟩
  let F : MatrixData :=
    ⟨1, [1, -12, 32, -35, 6, 9, -10, -1, 4], [-16, 84, -164, 143, -14, -45, 39, 8, -16],
      [1, -13, 32, -35, 6, 9, -10, -1, 4], [1, 12, -32, 35, -6, -9, 10, 1, -4]⟩
  let G : MatrixData :=
    ⟨1, [-17, 92, -188, 175, -21, -51, 49, 8, -20], [-5, -8, 41, -58, 14, 11, -18, 0, 7],
      [20, -67, 92, -44, -8, 26, -9, -8, 4], [-41, 126, -170, 73, 19, -49, 13, 16, -6]⟩
  let H : MatrixData :=
    ⟨1, [-17, 84, -164, 143, -14, -45, 39, 8, -16],
      [16, -84, 164, -143, 14, 45, -39, -8, 16], [16, -47, 56, -16, -9, 16, -2, -6, 1],
      [-25, 62, -62, -3, 20, -19, -6, 9, 2]⟩
  let I := MatrixData.one
  ![![I, I, A, I], ![B, C, D, I], ![E, B.adj, B.adj, I], ![A.adj, I, I, I], ![I, I, F, I],
    ![E.adj, G, H, I], ![H.adj, G.adj, I, C.adj], ![D.adj, B, I, F.adj]]

/-- The eight tetrahedra with their pairings and edges. -/
def gluingData : GluingData 8 where
  root := rootData
  vertex := vertices
  neighbour :=
    ![![3, 4, 3, 1], ![2, 6, 7, 0], ![5, 7, 1, 3], ![0, 0, 6, 2], ![5, 7, 7, 0], ![2, 6, 6, 4],
      ![5, 5, 3, 1], ![1, 2, 4, 4]]
  across :=
    ![![![1, 0, 2, 3], ![0, 3, 2, 1], ![2, 1, 0, 3], ![1, 0, 2, 3]],
      ![![2, 0, 3, 1], ![0, 3, 2, 1], ![3, 2, 0, 1], ![1, 0, 2, 3]],
      ![![0, 3, 2, 1], ![3, 1, 2, 0], ![1, 3, 0, 2], ![1, 0, 2, 3]],
      ![![2, 1, 0, 3], ![1, 0, 2, 3], ![1, 0, 2, 3], ![1, 0, 2, 3]],
      ![![3, 1, 2, 0], ![3, 2, 0, 1], ![2, 0, 3, 1], ![0, 3, 2, 1]],
      ![![0, 3, 2, 1], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 1, 2, 0]],
      ![![2, 3, 1, 0], ![3, 1, 2, 0], ![1, 0, 2, 3], ![0, 3, 2, 1]],
      ![![2, 3, 1, 0], ![3, 1, 2, 0], ![2, 3, 1, 0], ![1, 3, 0, 2]]]
  pairing := pairings
  cycles := [(0, 0, 1, 5), (0, 0, 2, 5), (0, 0, 3, 8), (0, 1, 2, 6), (0, 1, 3, 6), (1, 0, 3, 8),
    (1, 2, 3, 4), (4, 1, 3, 6)]
  shapeEdge := ![(0, 1), (0, 2), (0, 1), (0, 1), (0, 3), (0, 1), (0, 1), (0, 1)]

/-- The data pass the test of the table. -/
theorem tableTest_eq : gluingData.tableTest = true := by decide +kernel

/-- The data pass the test of the determinants. -/
theorem detTest_eq : gluingData.detTest = true := by decide +kernel

/-- The data pass the test of the vertices. -/
theorem vertexTest_eq : gluingData.vertexTest = true := by decide +kernel

/-- The data pass the test of flatness. -/
theorem flatTest_eq : gluingData.flatTest = true := by decide +kernel

/-- The data pass the test of the opposite vertices, each tetrahedron on its own. -/
theorem oppositeTest_eq : gluingData.oppositeTest = true := by
  refine decide_eq_true fun i => ?_
  fin_cases i <;> decide +kernel

/-- The data pass the test of the edges, each edge on its own. -/
theorem cyclesTest_eq : gluingData.cyclesTest = true := by
  refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun c hc => ?_, by decide +kernel⟩
  simp only [gluingData, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The data pass the test of the pairings back. -/
theorem pairingTest_eq : gluingData.pairingTest = true := by decide +kernel

/-- The data pass the test of the shapes. -/
theorem shapeTest_eq : gluingData.shapeTest = true := by decide +kernel

/-- The data pass the tests. -/
theorem gluingData_isValid : gluingData.IsValid where
  table := tableTest_eq
  det := detTest_eq
  vertex := vertexTest_eq
  flat := flatTest_eq
  opposite := oppositeTest_eq
  cycles := cyclesTest_eq
  pairing := pairingTest_eq
  shape := shapeTest_eq

/-- The ball holds a root. -/
theorem exists_isRoot : ∃ u, gluingData.root.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)

/-- The ranks of the vertices in an order that agrees across the faces. -/
def rank : Fin 8 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![2, 1, 3, 0], ![2, 0, 1, 3], ![0, 2, 1, 3], ![1, 3, 2, 0], ![1, 3, 2, 0],
    ![1, 0, 3, 2], ![3, 0, 1, 2]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![true, true, true, false, true, true, true, false] = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenSix
