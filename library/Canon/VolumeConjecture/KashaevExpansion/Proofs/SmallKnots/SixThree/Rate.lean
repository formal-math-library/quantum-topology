/-
The rate of the reduced sum of the knot 6₃ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootMap
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Saddle

/-!
# The rate for the knot `6₃` as a sum of Rogers values

With `v` the root of the saddle, the root of the gluing equations is
`u = 1 + v - 2 v² + 2 v³ - 2 v⁴ + v⁵`.  Reflections and inversions alone carry the five symbols to
the six tetrahedra, so `2π i` times the rate is, modulo `π²`, the signed sum of the Rogers values of
the flattenings of the gluing.

## Main definitions

* `VolumeConjecture.Expansion.SixThree.gluingRootInSaddle`: the root of the gluing equations in
  terms of that of the saddle.

## Main results

* `VolumeConjecture.Expansion.SixThree.exists_two_pi_I_mul_rate`
-/

noncomputable section

open Complex
open scoped Real

namespace VolumeConjecture.Expansion.SixThree

/-- The root of the gluing equations as a polynomial in the root of the saddle. -/
def gluingRootInSaddle : List ℤ := [1, 1, -2, 2, -2, 1]

/-- The polynomial is that root, in a wide enough ball. -/
theorem mapTest_gluingRootInSaddle :
    saddleRoot.mapTest (gluingData.root.coarsen 0 (2 ^ 266)) gluingRootInSaddle = true := by
  decide +kernel

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 13 where
  root := saddleRoot
  point :=
    ![([-2, 4, -4, 3, -1], [1]), ([3, -1, -1, 2, -2, 1], [1]), ([1, -3, 5, -5, 3, -1], [1]),
      ([0, 1], [1]), ([-1, 5, -6, 5, -3, 1], [1]), ([0, 1, -3, 3, -2, 1], [1]),
      ([1, -1, 1, -1], [1]), ([2, -5, 6, -5, 3, -1], [1]), ([-2, 1, 1, -2, 2, -1], [1]),
      ([0, 1, -1, 1], [1]), ([3, -4, 4, -3, 1], [1]), ([1, -1, 3, -3, 2, -1], [1]),
      ([0, 6, -9, 9, -6, 2], [1])]
  reflection :=
    [(2, 6, 9), (2, 10, 0), (-1, 5, 11), (1, 8, 1), (-1, 4, 7)]
  inversion :=
    [(-2, 9, 10, -1), (-1, 2, 0, 1), (1, 11, 1, 1), (-1, 7, 3, -1)]
  fiveTerm :=
    []
  turns := -1

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the flattenings of the gluing. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 1, 0, 0, 0, 1]
    ![0, 1, 0, -1, 0, 0] ![0, 1, 2, 3, 4, 12]
    (fun t => saddleRoot.mapFrac gluingRootInSaddle (gluingData.flatShape rank t))
    ![1, -1, 1, -1, 1, -1] ![1, 0, 0, 0, 0, -1] ![-1, -1, 1, -1, 1, 1] ![5, 6, 7, 6, 7, 8] =
      true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the rate at the saddle is the signed sum of the Rogers
values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_rate {u v : ℂ} (hu : gluingData.root.IsRoot u)
    (hv : saddleRoot.IsRoot v) {F : Fin 6 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![1, 0, 0, 0, 0, -1] i) (hq : ∀ i, (F i).q = ![-1, -1, 1, -1, 1, 1] i) :
    ∃ k : ℤ, 2 * π * I * sumData.rate (saddleData.point v) =
      ∑ i, (if ![true, false, true, false, true, false] i then -1 else 1 : ℂ) * rogersTerm (F i) +
        k * (π : ℂ) ^ 2 := by
  have e : coeffValue v gluingRootInSaddle = u :=
    (hv.map mapTest_gluingRootInSaddle).eq (hu.coarsen (by decide) (by decide +kernel))
      (by decide +kernel)
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_rate (G := F) rfl hv saddleData_check
    rogersData_rateTest (fun i => by rw [hv.fracValue_mapFrac, e, hz]) hp hq
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_six]; ring)⟩

end VolumeConjecture.Expansion.SixThree

end
