/-
The rate of the reduced sum of the knot 6₂ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Saddle

/-!
# The rate for the knot `6₂` as a sum of Rogers values

The saddle lives at the conjugate of the root of the gluing equations.  One five-term
configuration, six reflections and four inversions carry the five symbols to the conjugates of the
five tetrahedra, so `2π i` times the conjugate of the rate is, modulo `π²`, the signed sum of the
Rogers values of the flattenings of the gluing.

## Main results

* `VolumeConjecture.Expansion.SixTwo.exists_two_pi_I_mul_conj_rate`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.SixTwo

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 15 where
  root := saddleRoot
  point :=
    ![([1, -1, 0, 1], [1]), ([2, 0, -1, 1, 1], [1]), ([2, 0, -2, 0, 1], [1]),
      ([-1, 0, 1, -1, -1], [1]), ([2, -1, -2, 1, 1], [1]), ([3, 0, -2, 1, 1], [1]),
      ([5, 0, -4, 1, 2], [1]), ([1, 1, -1, 0, 1], [1]), ([2, 1, -2, 0, 1], [1]),
      ([0, 1, 0, -1], [1]), ([0, 0, 1, 0, -1], [1]), ([-1, -1, 2, 0, -1], [1]),
      ([1, 0, -1, 0, 1], [1]), ([0, -1, 1, 0, -1], [1]), ([-4, 0, 4, -1, -2], [1])]
  reflection :=
    [(1, 9, 0), (1, 8, 11), (1, 3, 1), (1, 10, 12), (1, 7, 13), (1, 14, 6)]
  inversion :=
    [(-2, 5, 9, -1), (-1, 11, 3, -1), (-1, 12, 4, -1), (-1, 13, 14, 1)]
  fiveTerm :=
    [⟨-1, ![7, 5, 8, 9, 10], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]⟩]
  turns := -2

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the conjugate flattenings. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 1, 0, 0, 0]
    ![0, 1, 0, 0, 0] ![0, 1, 2, 3, 4] (fun t => gluingData.flatShape rank t) ![-1, 1, -1, 1, -1]
    ![0, -1, -1, 0, -2] ![0, 1, -1, 0, 1] ![3, 5, 2, 1, 6] = true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the conjugate of the rate at the saddle is the signed
sum of the Rogers values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_conj_rate {u : ℂ} (hu : gluingData.root.IsRoot u)
    {F : Fin 5 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![0, 1, 1, 0, 2] i) (hq : ∀ i, (F i).q = ![0, -1, 1, 0, -1] i) :
    ∃ k : ℤ, 2 * π * I * conj (sumData.rate (saddleData.point (conj u))) =
      ∑ i, (if ![true, false, true, false, true] i then -1 else 1 : ℂ) * rogersTerm (F i) +
        k * (π : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_conj_rate rfl hu.conjRoot
    saddleData_check rogersData_rateTest (by decide +kernel) (by decide) hz hp hq
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_five])⟩

end VolumeConjecture.Expansion.SixTwo

end
