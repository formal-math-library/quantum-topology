/-
The rate of the double twist sum of the knot 7₂ as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RateCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootMap
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Saddle

/-!
# The rate for the knot `7₂` as a sum of Rogers values

If `T` is the root of the saddle, the root of the gluing equations is the conjugate of
`-T ^ 2 - 2 * T`.  Four five-term configurations with reflections and inversions carry the four
symbols to the conjugates of the four tetrahedra, so `2π i` times the conjugate of the rate is,
modulo `π²`, the signed sum of the Rogers values of the flattenings of the gluing.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.gluingRootInSaddle`: the root of the gluing equations in
  terms of the conjugate of that of the saddle.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.exists_two_pi_I_mul_conj_rate`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.SevenTwo

/-- The root of the gluing equations as a polynomial in the conjugate of that of the saddle. -/
def gluingRootInSaddle : List ℤ := [0, -2, -1]

/-- The polynomial is that root. -/
theorem mapTest_gluingRootInSaddle :
    saddleRoot.conjRoot.mapTest gluingData.root gluingRootInSaddle = true := by
  decide +kernel

/-- The points and the identities between their Rogers values. -/
def rogersData : RogersCertificate 29 where
  root := saddleRoot
  point :=
    ![([1, 1, 2, -1, -1], [1]), ([0, 1, -4, 1, 2], [1]), ([0, 1], [1]),
      ([2, 5, 0, -3, -1], [1]), ([2, 9, -3, -2, 1], [9]), ([1, 3, 3, -1, -1], [3]),
      ([0, 1, 2, -1, -1], [1]), ([-2, 1, 3, -1, -1], [1]), ([-2, 5, 3, -2, -1], [1]),
      ([0, 0, -4, -4, -1], [1]), ([2, -1, 1, 3, 1], [1]), ([0, 2, -1, -1], [1]),
      ([-1, 3, 2, -2, -1], [1]), ([2, -3, -3, 1, 1], [3]), ([4, -3, 0, -1, -1], [3]),
      ([-1, 9, 3, -5, -2], [3]), ([7, -9, 3, 2, -1], [9]), ([1, 2, -1, -3, -1], [1]),
      ([-1, 1], [1]), ([0, -1, -2, 1, 1], [1]), ([-1, 2, 1, -2, -1], [1]),
      ([0, 2, 1, -2, -1], [1]), ([1, -1, -2, 1, 1], [1]), ([1, -1, 4, -1, -2], [1]),
      ([2, -3, -2, 2, 1], [1]), ([-1, 1, -1, -3, -1], [1]), ([-1, -5, 0, 3, 1], [1]),
      ([1, -2, 1, 1], [1]), ([0, -2, 1, 3, 1], [1])]
  reflection :=
    [(2, 19, 0), (-1, 23, 1), (1, 24, 12), (-1, 10, 25), (-1, 26, 3), (1, 16, 4), (-1, 22, 6),
      (-2, 13, 5), (1, 27, 11), (1, 28, 17)]
  inversion :=
    [(-1, 20, 19, -1), (1, 9, 23, 1), (-1, 2, 24, -1), (1, 25, 26, 1), (1, 21, 13, -1),
      (-1, 15, 27, 1), (-1, 18, 28, -1)]
  fiveTerm :=
    [⟨-1, ![7, 8, 9, 10, 11], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![7, 12, 13, 14, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 2, 2]⟩,
      ⟨-1, ![8, 15, 16, 14, 17], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]⟩,
      ⟨1, ![18, 19, 20, 21, 22], ![0, 0, 2, 2, 0], ![0, 0, 0, 0, 0]⟩]
  turns := -2

/-- The test of the rate: the branches and second integers of the symbols, their points, and those
of the conjugate flattenings. -/
theorem rogersData_rateTest : rogersData.rateTest saddleData sumData ![1, 0, 1, 0] ![2, 4, 0, 2]
    ![0, 1, 2, 3] (fun t => saddleRoot.mapFrac gluingRootInSaddle (gluingData.flatShape rank t))
    ![-1, 1, 1, 1] ![-1, 0, 0, 1] ![0, 0, 1, 0] ![4, 5, 5, 6] = true := by
  decide +kernel

/-- **The rate**: modulo `π²`, `2π i` times the conjugate of the rate at the saddle is the signed
sum of the Rogers values of the flattenings of the gluing. -/
theorem exists_two_pi_I_mul_conj_rate {u v : ℂ} (hu : gluingData.root.IsRoot u)
    (hv : saddleRoot.IsRoot v) {F : Fin 4 → FlattenedBloch.Flattening}
    (hz : ∀ i, (F i).z.1 = fracValue u (gluingData.flatShape rank i))
    (hp : ∀ i, (F i).p = ![1, 0, 0, -1] i) (hq : ∀ i, (F i).q = ![0, 0, -1, 0] i) :
    ∃ k : ℤ, 2 * π * I * conj (sumData.rate (saddleData.point v)) =
      ∑ i, (if ![true, false, false, false] i then -1 else 1 : ℂ) * rogersTerm (F i) +
        k * (π : ℂ) ^ 2 := by
  have hv' := hv.conjRoot
  have e : coeffValue (conj v) gluingRootInSaddle = u :=
    (hv'.map mapTest_gluingRootInSaddle).eq hu rootUnique
  have hz' : ∀ i, (F i).z.1 = fracValue (conj v)
      (saddleRoot.mapFrac gluingRootInSaddle (gluingData.flatShape rank i)) := fun i => by
    rw [hz, ← e]
    exact (hv'.fracValue_mapFrac _).symm
  obtain ⟨k, hk⟩ := RogersCertificate.exists_two_pi_I_mul_conj_rate (u := conj v) rfl
    (by rw [conj_conj]; exact hv) saddleData_check rogersData_rateTest (by decide +kernel)
    (by decide) hz' hp hq
  rw [conj_conj] at hk
  exact ⟨k, hk.trans (by simp [Fin.sum_univ_four])⟩

end VolumeConjecture.Expansion.SevenTwo

end
