import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The gluing certificate of the knot `7₄`

Six ideal tetrahedra over `ℤ[u]`, where `u ^ 3 + 2 * u - 1 = 0` and `u` is near
`-0.226699 + 1.467712 i`: the table of the certificate of the complement, with null vectors,
pairings, edges and an order of the vertices that agrees on the faces.

## Main results

* `VolumeConjecture.Expansion.SevenFour.gluingData_isValid`
* `VolumeConjecture.Expansion.SevenFour.exists_isRoot_gluing`
-/

namespace VolumeConjecture.Expansion.SevenFour

/-- The root `u` and its ball. -/
def gluingRoot : RootData where
  rel := [1, -2, 0]
  prec := 300
  centre :=
    (-461793663862240317406659996532269808711138447992326497005632769311366290638867591582656056,
      2989781146122893275749005801545020428396540485717435450855505856955400906879407683584823346)
  radius := 2 ^ 214

/-- The six tetrahedra with their pairings and edges. -/
def gluingData : GluingData 6 where
  root := gluingRoot
  vertex :=
    ![
      ![([2], []), ([], [-1, 1, -1]), ([0, -2], [0, -2]), ([0, 2], [-1, 1, -1])],
      ![([], [-1, 1, -1]), ([0, -2], [0, -2]), ([-2, 0, -2], [-1, 1, -1]), ([2], [])],
      ![([0, -2], [1, -1, 1]), ([], [-1, 1, -1]), ([0, 2], [0, 2]), ([2], [1, -1, -1])],
      ![([-2, 2, -2], [0, 2, -2]), ([0, 2], [0, 2]), ([2], [1, -1, -1]), ([0, -2], [1, -1, 1])],
      ![([2], []), ([-2, 2, -2], [-1, 1, -1]), ([0, 2], [-1, 1, -1]), ([0, 2, 2], [-1, 1, 1])],
      ![([0, -2], [0, -2]), ([2], []), ([0, 2], [-1, 1, -1]), ([0, 2, 2], [-1, 1, 1])]]
  neighbour :=
    ![![2, 5, 2, 1], ![3, 4, 0, 2], ![0, 3, 1, 0], ![2, 4, 5, 1], ![3, 5, 5, 1], ![4, 4, 3, 0]]
  across :=
    ![![![3, 1, 2, 0], ![1, 3, 0, 2], ![3, 2, 0, 1], ![3, 0, 1, 2]],
      ![![3, 1, 2, 0], ![2, 3, 1, 0], ![1, 2, 3, 0], ![0, 1, 3, 2]],
      ![![2, 3, 1, 0], ![3, 0, 1, 2], ![0, 1, 3, 2], ![3, 1, 2, 0]],
      ![![1, 2, 3, 0], ![3, 0, 1, 2], ![1, 0, 2, 3], ![3, 1, 2, 0]],
      ![![1, 2, 3, 0], ![1, 0, 2, 3], ![3, 0, 1, 2], ![3, 2, 0, 1]],
      ![![1, 0, 2, 3], ![1, 2, 3, 0], ![1, 0, 2, 3], ![2, 0, 3, 1]]]
  pairing :=
    let A : MatrixData :=
      ⟨2, [2], [2, 0, 2], [1, -1, -1], [2, 0, 2]⟩
    let B : MatrixData :=
      ⟨1, [-1, 1, -1], [0, -1, 1], [0, 1, -1], [-1, -1, 1]⟩
    let C : MatrixData :=
      ⟨1, [1], [-1, 0, -1], [], [1]⟩
    let D : MatrixData :=
      ⟨2, [-2, 0, 2], [0, 2, -2], [-1, 1, 1], [-2, 0, -2]⟩
    let E : MatrixData :=
      ⟨2, [0, 2, 2], [2, -4, -2], [-1, 1, 1], [4, -2]⟩
    let I := MatrixData.one
    ![![I, I, A, I], ![B, C, I, A.adj], ![A.adj, I, A, I], ![I, D, B.adj, B.adj],
      ![D.adj, I, E, C.adj], ![I, E.adj, B, I]]
  cycles := [(0, 0, 1, 9), (0, 0, 2, 4), (0, 1, 2, 5), (0, 2, 3, 9), (1, 0, 2, 4), (3, 0, 3, 5)]
  shapeEdge := ![(0, 3), (0, 1), (0, 1), (0, 1), (0, 1), (0, 2)]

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
theorem exists_isRoot_gluing : ∃ u, gluingData.root.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)

/-- The ranks of the vertices in an order that agrees across the faces. -/
def rank : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 2, 1, 3], ![3, 2, 0, 1], ![3, 2, 1, 0], ![1, 2, 0, 3], ![1, 0, 3, 2], ![1, 0, 3, 2]]

/-- The orders agree on glued faces, and the ordered tetrahedra have these signs. -/
theorem orderTest : gluingData.orderTest rank
    ![false, false, true, true, true, true] = true := by
  decide +kernel


end VolumeConjecture.Expansion.SevenFour
