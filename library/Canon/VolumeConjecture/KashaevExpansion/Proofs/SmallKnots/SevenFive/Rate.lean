/-
The rate of the reduced sum of the knot 7₅ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootMap
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Saddle

/-!
# The rate for the knot `7₅` as a sum of Rogers values

With `v` the root of the saddle, the conjugate of the root of the gluing equations is
`1 - v + 4 v² - 4 v³ + 8 v⁴ - 3 v⁵ - v⁶`.  One five-term configuration and three inversions carry
the symbols to the conjugates of the seven tetrahedra, so `2π i` times the conjugate of the rate
is, modulo `π²`, the signed sum of the Rogers values of the flattenings of the gluing.

## Main definitions

* `VolumeConjecture.Expansion.SevenFive.gluingRootInSaddle`: the conjugate root of the gluing
  equations in terms of that of the saddle.

## Main results

* `VolumeConjecture.Expansion.SevenFive.exists_two_pi_I_mul_conj_rate`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.SevenFive

/-- The conjugate root of the gluing equations as a polynomial in the root of the saddle. -/
def gluingRootInSaddle : List ℤ := [1, -1, 4, -4, 8, -3, -1]

/-- The polynomial is that root, to the precision of the saddle. -/
theorem mapTest_gluingRootInSaddle :
    saddleRoot.mapTest (gluingData.root.conjRoot.coarsen 300 (2 ^ 280)) gluingRootInSaddle =
      true := by
  decide +kernel

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 10 where
  root := saddleRoot
  point :=
    ![([-4, 30, -80, 133, -136, 82, -10, -7], [1]), ([0, 1], [1]),
      ([10, -24, 33, -12, -18, 38, -11, -4], [1]), ([-3, 18, -44, 68, -63, 35, -4, -3], [1]),
      ([-5, 30, -80, 133, -136, 82, -10, -7], [1]), ([4, -13, 25, -31, 25, -12, 1, 1], [1]),
      ([12, -53, 125, -183, 170, -87, 7, 7], [1]), ([4, -18, 44, -68, 63, -35, 4, 3], [1]),
      ([5, -14, 25, -31, 25, -12, 1, 1], [1]), ([3, -11, 24, -31, 25, -12, 1, 1], [1])]
  reflection :=
    []
  inversion :=
    [(1, 7, 0, 1), (-1, 8, 1, -1), (-1, 9, 2, 1)]
  fiveTerm :=
    [⟨1, ![0, 1, 9, 5, 6], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 0]⟩]
  turns := 0

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the conjugate flattenings. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 0, 1, 1, 1]
    ![0, 0, 0, 2, 0] ![0, 1, 2, 3, 4]
    (fun t => saddleRoot.mapFrac gluingRootInSaddle (gluingData.flatShape rank t))
    ![1, -1, 1, -1, -1, 1, 1] ![0, -1, 1, 0, -1, 1, 0] ![0, 0, 0, -1, 0, 0, 1]
    ![5, 1, 0, 6, 7, 8, 3] = true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the conjugate of the rate at the saddle is the signed
sum of the Rogers values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_conj_rate {u v : ℂ} (hu : gluingData.root.IsRoot u)
    (hv : saddleRoot.IsRoot v) {F : Fin 7 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![0, 1, -1, 0, 1, -1, 0] i)
    (hq : ∀ i, (F i).q = ![0, 0, 0, 1, 0, 0, -1] i) :
    ∃ k : ℤ, 2 * π * I * conj (sumData.rate (saddleData.point v)) =
      ∑ i, (if ![false, true, false, true, true, false, false] i then -1 else 1 : ℂ) *
        rogersTerm (F i) + k * (π : ℂ) ^ 2 := by
  have e : coeffValue v gluingRootInSaddle = conj u :=
    (hv.map mapTest_gluingRootInSaddle).eq
      (hu.conjRoot.coarsen (by decide) (by decide +kernel)) (by decide +kernel)
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_conj_rate (u := conj v) (F := F) rfl
    (by rw [conj_conj]; exact hv) saddleData_check rogersData_rateTest (by decide +kernel)
    (by decide) (fun i => by rw [fracValue_conj, hv.fracValue_mapFrac, e, ← fracValue_conj,
      conj_conj, hz]) hp hq
  rw [conj_conj] at hk
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_seven])⟩

end VolumeConjecture.Expansion.SevenFive

end
