/-
The rate of the reduced sum of the knot 7₇ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FlatteningCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootMap
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Gluing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Saddle

/-!
# The rate for the knot `7₇` as a sum of Rogers values

With `v` the root of the saddle, the conjugate of the root of the gluing equations is
`-1 + v - v²`.  Two five-term configurations, three reflections and five inversions carry the
symbols to the conjugates of the eight tetrahedra, so `2π i` times the conjugate of the rate is,
modulo `π²`, the signed sum of the Rogers values of the flattenings of the gluing.

## Main definitions

* `VolumeConjecture.Expansion.SevenSeven.gluingRootInSaddle`: the conjugate root of the gluing
  equations in terms of that of the saddle.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.exists_two_pi_I_mul_conj_rate`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.SevenSeven

/-- The conjugate root of the gluing equations as a polynomial in the root of the saddle. -/
def gluingRootInSaddle : List ℤ := [-1, 1, -1]

/-- The polynomial is that root, in a wide enough ball. -/
theorem mapTest_gluingRootInSaddle :
    saddleRoot.mapTest (gluingData.root.conjRoot.coarsen 0 (2 ^ 276)) gluingRootInSaddle =
      true := by
  decide +kernel

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 13 where
  root := saddleRoot
  point :=
    ![([1, -1, 2, -1], [2]), ([-1, 1], [1]), ([0, 1], [1]), ([1, -1, 1], [1]),
      ([3, -3, 2, -1], [2]), ([2, -1, 1], [1]), ([2, -1, 1, -1], [1]), ([2, -2, 1, -1], [1]),
      ([0, 1, -1, 1], [1]), ([-1, 3, -2, 1], [2]), ([1, -1, 1, -1], [1]),
      ([3, -1, 0, 1], [4]), ([1, 1, 0, -1], [4])]
  reflection :=
    [(-3, 9, 4), (2, 8, 10), (1, 11, 12)]
  inversion :=
    [(1, 7, 9, 1), (1, 4, 2, 1), (-3, 10, 3, -1), (-1, 6, 11, -1), (-1, 12, 5, -1)]
  fiveTerm :=
    [⟨2, ![0, 2, 5, 8, 9], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 2]⟩,
      ⟨1, ![1, 3, 10, 6, 5], ![0, 0, 2, 2, 0], ![0, 0, 0, 0, 0]⟩]
  turns := 0

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the conjugate flattenings. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 1, 1, 1, 0, 0, 0]
    ![-1, 1, 1, 0, 0, 1, 0] ![0, 0, 1, 2, 3, 3, 4]
    (fun t => saddleRoot.mapFrac gluingRootInSaddle (gluingData.flatShape rank t))
    ![-1, 1, 1, 1, 1, 1, -1, -1] ![-1, 0, 0, 0, 0, 0, 0, -1] ![0, 0, 1, 1, 1, 0, -1, 0]
    ![5, 6, 2, 2, 2, 6, 7, 5] = true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the conjugate of the rate at the saddle is the signed
sum of the Rogers values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_conj_rate {u v : ℂ} (hu : gluingData.root.IsRoot u)
    (hv : saddleRoot.IsRoot v) {F : Fin 8 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![1, 0, 0, 0, 0, 0, 0, 1] i)
    (hq : ∀ i, (F i).q = ![0, 0, -1, -1, -1, 0, 1, 0] i) :
    ∃ k : ℤ, 2 * π * I * conj (sumData.rate (saddleData.point v)) =
      ∑ i, (if ![true, false, false, false, false, false, true, true] i then -1 else 1 : ℂ) *
        rogersTerm (F i) + k * (π : ℂ) ^ 2 := by
  have e : coeffValue v gluingRootInSaddle = conj u :=
    (hv.map mapTest_gluingRootInSaddle).eq
      (hu.conjRoot.coarsen (by decide) (by decide +kernel)) (by decide +kernel)
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_conj_rate (u := conj v) (F := F) rfl
    (by rw [conj_conj]; exact hv) saddleData_check rogersData_rateTest (by decide +kernel)
    (by decide) (fun i => by rw [fracValue_conj, hv.fracValue_mapFrac, e, ← fracValue_conj,
      conj_conj, hz]) hp hq
  rw [conj_conj] at hk
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_eight])⟩

end VolumeConjecture.Expansion.SevenSeven

end
