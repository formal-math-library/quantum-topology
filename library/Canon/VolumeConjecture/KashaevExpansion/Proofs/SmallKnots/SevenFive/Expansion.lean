import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Saddle

/-!
# The expansion of the reduced sum of `7₅`

The box certificate of the saddle passes its test, so the sum over the range of the data grows
like `exp (N V) N ^ (3 / 2)`, `V` the rate at the saddle, with an expansion to all orders
whose leading coefficient is not zero.

## Main definitions

* `VolumeConjecture.Expansion.SevenFive.certificate`: the boxes, the height and the level.

## Main results

* `VolumeConjecture.Expansion.SevenFive.exists_hasExpansion_sum`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SevenFive

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 3 where
  region := [(24, 90), (166, 232), (6, 100)]
  argRegion := [(166, 232), (24, 90), (76, 208), (156, 250), (66, 226)]
  core := [(24, 90), (166, 232), (6, 100)]
  saddleRe := [(27269, 27270), (105821, 105822), (21566, 21567)]
  saddleIm := [(56268, 56281), (15794, 15807), (30027, 30040)]
  height := 104858
  level := 1084479242
  formLower := 10737418
  pieces := 0
  fuel := 24

/-- The subdivision of the cube outside the region. -/
def outsideWords : List ℕ := [
    0xbcc2f3000f3cf30f3c0cf333cc3003cb2c0cf30bb0b2c02f3c02ccbc303c3cf0cccc0037c10f3c3cf0f3c000,
    0x23cbc2c000f3cf2c0c3cce3832f3c03cb303c00fc3cf083ff0fc0c03f3c3cf00fccf300f0af3c0acb0b2c00,
    0x3cf3c30f3cc3c3f0fc0f00df100fc3f03d0fc03cf0f3c0d33cc03cf3f0f200fc3cce3838e]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [
    0x2a0a80]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [
    0x28a280]

/-- The certificate passes its test; off the core there is no point of the region.  The covers are
replayed along their subdivisions. -/
theorem certificate_check : certificate.check sumData = true :=
  BoxCertificate.check_of_parts (by decide +kernel)
    (BoxCertificate.checkConcave_of_replay concaveWords (by decide +kernel))
    (BoxCertificate.checkOutside_of_replay outsideWords (by decide +kernel))
    (BoxCertificate.checkLines_of_replay linesWords (by decide +kernel)) (by decide +kernel)

/-- The expansion of the reduced sum at the saddle. -/
theorem exists_hasExpansion_sum {u : ℂ} (hu : saddleRoot.IsRoot u) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ =>
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (Complex.exp (N * sumData.rate (saddleData.point u)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a :=
  BoxCertificate.exists_hasExpansion_saddle certificate_check saddleData_check
    (by decide +kernel) hu (by show ∑ j : Fin 5, _ + _ = _; simp [sumData, Fin.sum_univ_five])

end VolumeConjecture.Expansion.SevenFive

end
