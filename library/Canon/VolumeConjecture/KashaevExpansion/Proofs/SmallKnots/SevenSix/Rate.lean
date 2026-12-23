/-
The rate of the reduced sum of the knot 7₆ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FlatteningCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootMap
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Gluing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Saddle

/-!
# The rate for the knot `7₆` as a sum of Rogers values

With `v` the root of the saddle, the conjugate of the root of the gluing equations is
`1 - 4 v + 4 v² - 9 v³ + 8 v⁴ - 9 v⁵ + 5 v⁶ - 4 v⁷ + v⁸`.  Six five-term configurations, with
reflections and inversions, carry the symbols to the conjugates of the eight tetrahedra, so `2π i`
times the conjugate of the rate is, modulo `π²`, the signed sum of the Rogers values of the
flattenings of the gluing.

## Main definitions

* `VolumeConjecture.Expansion.SevenSix.gluingRootInSaddle`: the conjugate root of the gluing
  equations in terms of that of the saddle.

## Main results

* `VolumeConjecture.Expansion.SevenSix.exists_two_pi_I_mul_conj_rate`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.SevenSix

/-- The conjugate root of the gluing equations as a polynomial in the root of the saddle. -/
def gluingRootInSaddle : List ℤ := [1, -4, 4, -9, 8, -9, 5, -4, 1]

/-- The polynomial is that root, to the precision of the saddle. -/
theorem mapTest_gluingRootInSaddle :
    saddleRoot.mapTest (gluingData.root.conjRoot.coarsen 300 (2 ^ 285)) gluingRootInSaddle =
      true := by
  decide +kernel

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 43 where
  root := saddleRoot
  point :=
    ![
      ([14, -38, 68, -105, 110, -102, 64, -41, 9], [1]),
      ([3, -7, 13, -17, 17, -14, 9, -5, 1], [1]), ([-1, 4, -6, 11, -13, 10, -8, 5, -1], [1]),
      ([6, -14, 26, -44, 48, -47, 31, -22, 5], [1]), ([5, -11, 22, -34, 37, -33, 22, -14, 3], [1]),
      ([4, -8, 13, -17, 17, -14, 9, -5, 1], [1]), ([5, -12, 20, -36, 36, -37, 23, -17, 4], [1]),
      ([5, -14, 22, -40, 43, -43, 27, -21, 5], [1]), ([-1, 4, -3, 2, 1, 0, 3, -1], [1]),
      ([-4, 12, -20, 36, -36, 37, -23, 17, -4], [1]), ([-3, 8, -13, 17, -17, 14, -9, 5, -1], [1]),
      ([3, -7, 13, -22, 24, -23, 14, -9, 2], [1]), ([1, -1], [1]), ([0, 1, -1], [1]),
      ([-2, 6, -12, 20, -22, 24, -14, 12, -3], [1]), ([6, -12, 19, -28, 30, -24, 17, -10, 2], [1]),
      ([13, -30, 51, -84, 88, -85, 54, -39, 9], [1]), ([1, -3, 9, -17, 21, -22, 17, -10, 2], [1]),
      ([0, 0, 1, -3, 5, -4, 4, -1], [1]), ([-11, 28, -53, 78, -71, 78, -38, 31, -8], [7]),
      ([-43, 126, -218, 352, -373, 359, -223, 160, -37], [7]),
      ([-1, 5, -10, 17, -20, 19, -13, 9, -2], [1]), ([0, 3, -4, 5, -4, 4, -1], [1]),
      ([-4, 15, -26, 39, -41, 37, -23, 14, -3], [1]),
      ([-2, 8, -14, 24, -26, 23, -17, 10, -2], [1]), ([-3, 8, -16, 27, -28, 28, -18, 13, -3], [1]),
      ([-2, 5, -8, 14, -15, 15, -9, 8, -2], [1]), ([3, -9, 16, -22, 21, -18, 10, -5, 1], [1]),
      ([4, -7, 13, -22, 24, -24, 17, -13, 3], [1]), ([-2, 7, -12, 19, -19, 19, -10, 8, -2], [1]),
      ([8, -16, 25, -40, 40, -38, 23, -17, 4], [1]), ([0, 1], [1]),
      ([-3, 7, -13, 22, -24, 24, -17, 13, -3], [1]),
      ([-4, 14, -22, 40, -43, 43, -27, 21, -5], [1]),
      ([50, -126, 218, -352, 373, -359, 223, -160, 37], [7]),
      ([3, -6, 11, -18, 20, -19, 13, -9, 2], [1]), ([-2, 6, -11, 18, -20, 19, -13, 9, -2], [1]),
      ([1, 0, -1, 3, -5, 4, -4, 1], [1]), ([-11, 29, -47, 76, -79, 76, -46, 34, -8], [1]),
      ([12, -29, 47, -76, 79, -76, 46, -34, 8], [1]), ([-2, 6, -9, 13, -12, 10, -5, 4, -1], [1]),
      ([3, -6, 9, -13, 12, -10, 5, -4, 1], [1]), ([3, -5, 8, -14, 15, -15, 9, -8, 2], [1])]
  reflection :=
    [
      (1, 12, 31), (1, 10, 5), (-2, 28, 32), (-1, 9, 6), (1, 33, 7), (-1, 34, 20), (1, 35, 36),
      (1, 37, 18), (1, 38, 39), (-1, 40, 41), (-1, 42, 26)]
  inversion :=
    [
      (-1, 14, 3, -1), (-1, 31, 5, 1), (1, 21, 28, -1), (2, 32, 6, -1), (-1, 17, 33, 1),
      (1, 25, 34, -1), (2, 20, 11, -1), (-1, 24, 35, -1), (-1, 36, 16, -1), (-1, 22, 37, 1),
      (-1, 27, 38, -1), (-1, 39, 19, -1), (1, 30, 40, -1), (1, 41, 23, -1), (1, 29, 42, -1)]
  fiveTerm :=
    [⟨1, ![1, 4, 5, 12, 13], ![0, 0, 2, 2, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![0, 4, 14, 15, 16], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, -2]⟩,
      ⟨-1, ![3, 17, 18, 19, 20], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![2, 21, 22, 23, 24], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 2]⟩,
      ⟨1, ![8, 25, 26, 13, 27], ![0, 0, 0, -2, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨-1, ![3, 28, 29, 15, 30], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]⟩]
  turns := 2

/-- The indices of the conjugates of the shapes among the points. -/
def shapeIndex : Fin 8 → Fin 43 := ![6, 7, 8, 9, 10, 11, 11, 5]

/-- The conjugates of the shapes are among the points. -/
theorem eqFrac_flatShape : ∀ t, saddleRoot.eqFrac
    (saddleRoot.mapFrac gluingRootInSaddle (gluingData.flatShape rank t))
    (rogersData.point (shapeIndex t)) = true := by
  decide +kernel

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the conjugate flattenings. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![0, 1, 1, 0, 0, 1]
    ![1, -1, 0, 0, 0, 0] ![0, 1, 2, 3, 4, 5]
    (fun t => rogersData.point (shapeIndex t))
    ![-1, -1, -1, 1, -1, -1, -1, 1] ![0, 1, 0, 1, -1, 0, 0, 1] ![-1, -1, 0, 0, 0, -1, 0, 1]
    shapeIndex = true := by
  decide +kernel

/-- The denominators of those points are not zero. -/
theorem point_den_neZero :
    ∀ t, (saddleRoot.eltBall (rogersData.point (shapeIndex t)).2).neZero = true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the conjugate of the rate at the saddle is the signed
sum of the Rogers values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_conj_rate {u v : ℂ} (hu : gluingData.root.IsRoot u)
    (hv : saddleRoot.IsRoot v) {F : Fin 8 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![0, -1, 0, -1, 1, 0, 0, -1] i)
    (hq : ∀ i, (F i).q = ![1, 1, 0, 0, 0, 1, 0, -1] i) :
    ∃ k : ℤ, 2 * π * I * conj (sumData.rate (saddleData.point v)) =
      ∑ i, (if ![true, true, true, false, true, true, true, false] i then -1 else 1 : ℂ) *
        rogersTerm (F i) + k * (π : ℂ) ^ 2 := by
  have e : coeffValue v gluingRootInSaddle = conj u :=
    (hv.map mapTest_gluingRootInSaddle).eq
      (hu.conjRoot.coarsen (by decide) (by decide +kernel)) (by decide +kernel)
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_conj_rate (u := conj v) (F := F) rfl
    (by rw [conj_conj]; exact hv) saddleData_check rogersData_rateTest (by decide +kernel)
    (by decide) (fun i => by
      have hd : coeffValue v (saddleRoot.mapFrac gluingRootInSaddle
          (gluingData.flatShape rank i)).2 ≠ 0 := fun h => (F i).z.2.1 (by
        have h' := hv.fracValue_mapFrac (g := gluingRootInSaddle) (gluingData.flatShape rank i)
        rw [fracValue, h, div_zero, e, fracValue_conj, ← hz] at h'
        simpa using h'.symm)
      rw [fracValue_conj, ← hv.fracValue_eq_of_eqFrac hd
        ((hv.contains_eltBall _).ne_zero (point_den_neZero i)) (eqFrac_flatShape i),
        hv.fracValue_mapFrac, e, ← fracValue_conj, conj_conj, hz]) hp hq
  rw [conj_conj] at hk
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_eight])⟩

end VolumeConjecture.Expansion.SevenSix

end
