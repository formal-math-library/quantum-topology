/-
The rate of the reduced sum of the knot 7₃ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Saddle

/-!
# The rate for the knot `7₃` as a sum of Rogers values

The saddle lives in the field of the gluing equations.  The exponentials of `b` and `d` are shapes
of the gluing, those of `a` and `c` inverses of shapes, so two inversions carry the symbols to the
five tetrahedra and `2π i` times the rate is, modulo `π²`, the signed sum of the Rogers values of
the flattenings of the gluing.

## Main results

* `VolumeConjecture.Expansion.SevenThree.exists_two_pi_I_mul_rate`
-/

noncomputable section

open Complex
open scoped Real

namespace VolumeConjecture.Expansion.SevenThree

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 8 where
  root := rootData
  point :=
    ![([1, -1], [1]), ([-1, 1, 2, -1, 1, 1], [1]), ([2, -2, 1, 0, -1], [1]),
      ([0, 1, 0, -1], [1]), ([0, -1], [1]), ([4, -4, 0, 2, -2, -1], [3]),
      ([2, 1, 0, 1, 2, 1], [3]), ([1, -4, -3, -1, -2, -1], [3])]
  reflection := []
  inversion := [(-1, 2, 6, 1), (-1, 1, 7, 1)]
  fiveTerm := []
  turns := 2

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the flattenings of the gluing. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 0, 0, 0, 1, 1]
    ![-1, 1, -3, -2, 0, 0] ![0, 1, 2, 3, 4, 5] (fun t => gluingData.flatShape rank t)
    ![1, -1, 1, 1, 1] ![0, 0, 0, 1, 1] ![0, -1, 1, 0, 0] ![0, 3, 0, 6, 7] = true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the rate at the saddle is the signed sum of the Rogers
values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_rate {u : ℂ} (hu : gluingData.root.IsRoot u)
    {F : Fin 5 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![0, 0, 0, 1, 1] i) (hq : ∀ i, (F i).q = ![0, -1, 1, 0, 0] i) :
    ∃ k : ℤ, 2 * π * I * sumData.rate (saddleData.point u) =
      ∑ i, (if ![true, false, true, true, true] i then -1 else 1 : ℂ) * rogersTerm (F i) +
        k * (π : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_rate (G := F) rfl
    (show saddleData.root.IsRoot u from hu) saddleData_check
    rogersData_rateTest hz hp hq
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_five]; ring)⟩

end VolumeConjecture.Expansion.SevenThree

end
