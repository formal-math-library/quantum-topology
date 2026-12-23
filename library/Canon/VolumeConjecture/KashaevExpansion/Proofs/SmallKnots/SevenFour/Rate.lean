/-
The rate of the double twist sum of the knot 7₄ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootMap
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Saddle

/-!
# The rate for the knot `7₄` as a sum of Rogers values

With `K` the root of the saddle, the root of the gluing equations is `u = K² - 1`.  Five five-term
configurations, seven reflections and ten inversions carry the five symbols to the six tetrahedra,
so `2π i` times the rate is, modulo `π²`, the signed sum of the Rogers values of the flattenings
of the gluing.

## Main definitions

* `VolumeConjecture.Expansion.SevenFour.gluingRootInSaddle`: the root of the gluing equations in
  terms of that of the saddle.

## Main results

* `VolumeConjecture.Expansion.SevenFour.exists_two_pi_I_mul_rate`
-/

noncomputable section

open Complex
open scoped Real

namespace VolumeConjecture.Expansion.SevenFour

/-- The root of the gluing equations as a polynomial in the root of the saddle. -/
def gluingRootInSaddle : List ℤ := [-1, 0, 1]

/-- The polynomial is that root. -/
theorem mapTest_gluingRootInSaddle :
    rootData.mapTest (gluingData.root.coarsen 0 (2 ^ 266)) gluingRootInSaddle = true := by
  decide +kernel

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 29 where
  root := rootData
  point :=
    ![([3, 1, -1], [2]), ([0, 1], [1]), ([-1, 1, 3], [4]), ([-1, 0, 1], [1]), ([0, 0, 1], [1]),
      ([2, 0, -1], [1]), ([2, 1], [1]), ([1, 1], [1]), ([2, 1, -1], [2]), ([2, 1], [2]),
      ([1, 1, 1], [2]), ([-1, 1, 1], [2]), ([0, 1], [2]), ([0, -1, -1], [2]), ([-1, -1], [1]),
      ([2, -1], [2]), ([2, -1, -1], [2]), ([1, -1, -1], [2]), ([1, 3, 1], [4]),
      ([1, 1, -1], [2]), ([0, -1, 1], [1]), ([3, 1, -1], [4]), ([0, 1, 1], [1]),
      ([2, 1, -1], [1]), ([1, 0, -1], [1]), ([1, -1, 1], [2]), ([-1, -1, 1], [1]),
      ([3, 3, 1], [2]), ([-1, -3, -1], [2])]
  reflection :=
    [(-1, 17, 10), (1, 3, 5), (-1, 6, 14), (-2, 19, 25), (-1, 15, 12), (-1, 23, 26),
      (-1, 27, 28)]
  inversion :=
    [(1, 11, 1, 1), (-2, 8, 2, -1), (-1, 7, 3, -1), (-2, 10, 5, 1), (1, 21, 4, -1),
      (1, 22, 19, 1), (2, 25, 9, 1), (1, 26, 13, 1), (1, 20, 27, 1), (1, 28, 16, 1)]
  fiveTerm :=
    [⟨2, ![0, 1, 8, 9, 10], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![0, 11, 12, 13, 14], ![0, 0, 2, 2, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![0, 5, 15, 16, 17], ![0, 0, 0, 0, 0], ![0, 0, 0, 2, 2]⟩,
      ⟨-1, ![1, 10, 18, 19, 20], ![0, 0, 2, 2, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![3, 21, 18, 22, 23], ![0, 0, 0, -2, 0], ![0, 0, 0, 0, 0]⟩]
  turns := 4

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the flattenings of the gluing. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 1, 0, 1, 0]
    ![1, -1, 1, -1, 1] ![0, 1, 2, 1, 2]
    (fun t => rootData.mapFrac gluingRootInSaddle (gluingData.flatShape rank t))
    ![-1, -1, 1, 1, 1, 1] ![-1, -2, -1, -1, -1, 1] ![1, 0, 1, 0, 1, 1] ![3, 4, 5, 6, 5, 7] =
      true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the rate at the saddle is the signed sum of the Rogers
values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_rate {u v : ℂ} (hu : gluingData.root.IsRoot u)
    (hv : rootData.IsRoot v) {F : Fin 6 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![-1, -2, -1, -1, -1, 1] i)
    (hq : ∀ i, (F i).q = ![1, 0, 1, 0, 1, 1] i) :
    ∃ k : ℤ, 2 * π * I * sumData.rate (saddleData.point v) =
      ∑ i, (if ![false, false, true, true, true, true] i then -1 else 1 : ℂ) * rogersTerm (F i) +
        k * (π : ℂ) ^ 2 := by
  have e : coeffValue v gluingRootInSaddle = u :=
    (hv.map mapTest_gluingRootInSaddle).eq
      (hu.coarsen (Nat.zero_le _) (by decide +kernel)) (by decide +kernel)
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_rate (G := F) rfl hv saddleData_check
    rogersData_rateTest (fun i => by rw [hv.fracValue_mapFrac, e, hz]) hp hq
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_six]; ring)⟩

end VolumeConjecture.Expansion.SevenFour

end
