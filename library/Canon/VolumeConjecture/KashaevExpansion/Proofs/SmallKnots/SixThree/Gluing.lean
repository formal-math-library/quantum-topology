import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `6₃`

Six ideal tetrahedra over `ℤ[u]`, where
`u ^ 6 - 3 * u ^ 5 + 4 * u ^ 4 - 3 * u ^ 3 - u ^ 2 + 2 * u + 1 = 0` and `u` is near
`0.500000 + 1.377643 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SixThree.gluingData_isValid`
* `VolumeConjecture.Expansion.SixThree.exists_isRoot`
-/

namespace VolumeConjecture.Expansion.SixThree

/-- The root `u` and its ball. -/
def rootData : RootData where
  rel := [-1, -2, 1, 3, -4, 3]
  prec := 300
  centre :=
    (1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688,
      2806307466551239938115328312335015597557703068827782313086238453122254160052296823857638389)
  radius := 2 ^ 257

/-- The six tetrahedra with their pairings and edges. -/
def gluingData : GluingData 6 where
  root := rootData
  vertex :=
    ![
      ![([3], []), ([], [5, 5, -13, 13, -8, 2]), ([2, -1, 2, -2, 1, -1], [2, -1, 2, -2, 1, -1]),
        ([0, -3, -6, 9, -6, 3], [-3, -6, 9, -6, 3])],
      ![([2, -1, 2, -2, 1, -1], [2, -1, 2, -2, 1, -1]), ([3], []),
        ([-2, 1, -2, 2, -1, 1], [-5, -2, 13, -13, 8, -2]), ([], [5, 5, -13, 13, -8, 2])],
      ![([0, -3, -6, 9, -6, 3], [-3, -6, 9, -6, 3]), ([-2, -2, 1, 2, -1, 1], [-3, -6, 9, -6, 3]),
        ([2, -1, 2, -2, 1, -1], [2, -1, 2, -2, 1, -1]), ([3], [])],
      ![([], [-5, -5, 13, -13, 8, -2]), ([2, -1, 2, -2, 1, -1], [2, -1, 2, -2, 1, -1]),
        ([0, -3, -6, 9, -6, 3], [-3, -6, 9, -6, 3]), ([-3], [2, 5, -13, 13, -8, 2])],
      ![([0, 3, 6, -9, 6, -3], [3, 6, -9, 6, -3]),
        ([-4, -4, 2, 1, -2, 2], [-2, 1, -2, 2, -1, 1]), ([3], []), ([], [5, 5, -13, 13, -8, 2])],
      ![([], [-5, -5, 13, -13, 8, -2]), ([-3], [2, 5, -13, 13, -8, 2]),
        ([0, -3, -6, 9, -6, 3], [-3, -6, 9, -6, 3]),
        ([4, 4, -2, -1, 2, -2], [3, -3, 9, -9, 6, -3])]]
  neighbour :=
    ![![3, 2, 4, 1], ![3, 3, 0, 5], ![4, 0, 4, 5], ![1, 5, 1, 0], ![5, 0, 2, 2], ![1, 2, 4, 3]]
  across :=
    ![![![3, 0, 1, 2], ![3, 1, 2, 0], ![2, 3, 1, 0], ![1, 3, 0, 2]],
      ![![2, 3, 1, 0], ![1, 0, 2, 3], ![2, 0, 3, 1], ![3, 1, 2, 0]],
      ![![3, 0, 1, 2], ![3, 1, 2, 0], ![0, 3, 2, 1], ![2, 0, 3, 1]],
      ![![1, 0, 2, 3], ![0, 3, 2, 1], ![3, 2, 0, 1], ![1, 2, 3, 0]],
      ![![2, 3, 1, 0], ![3, 2, 0, 1], ![0, 3, 2, 1], ![1, 2, 3, 0]],
      ![![3, 1, 2, 0], ![1, 3, 0, 2], ![3, 2, 0, 1], ![0, 3, 2, 1]]]
  pairing :=
    let A : MatrixData :=
      ⟨3, [-3], [], [2, 5, -13, 13, -8, 2], [-3]⟩
    let B : MatrixData :=
      ⟨3, [2, -1, 5, -5, 4, -1], [1, 1, -5, 5, -4, 1], [-1, -1, 5, -5, 4, -1],
        [4, 1, -5, 5, -4, 1]⟩
    let C : MatrixData :=
      ⟨3, [3], [-1, -1, -4, 7, -5, 2], [-2, -5, 13, -13, 8, -2], [6, 0, -9, 12, -9, 3]⟩
    let D : MatrixData :=
      ⟨3, [-3], [1, 1, 4, -7, 5, -2], [], [-3]⟩
    let E : MatrixData :=
      ⟨3, [-4, -4, 2, 1, -2, 2], [2, 5, 2, -8, 7, -4], [-2, 1, -2, 2, -1, 1],
        [-2, 4, -2, -1, 2, -2]⟩
    let I := MatrixData.one
    ![![I, I, I, I], ![A, B, I, C], ![D, I, E, E], ![B.adj, I, A.adj, I], ![A, I, E.adj, D.adj],
      ![C.adj, E.adj, A.adj, I]]
  cycles := [(0, 0, 1, 5), (0, 0, 2, 5), (0, 0, 3, 8), (0, 1, 2, 8), (0, 1, 3, 5), (0, 2, 3, 5)]
  shapeEdge := ![(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)]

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
def rank : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![2, 0, 3, 1], ![3, 2, 1, 0], ![1, 2, 3, 0], ![3, 1, 0, 2], ![2, 0, 3, 1]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![true, false, true, false, true, false] = true := by
  decide +kernel


end VolumeConjecture.Expansion.SixThree
