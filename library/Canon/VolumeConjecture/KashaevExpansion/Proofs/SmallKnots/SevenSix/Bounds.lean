import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Saddle

/-!
# The bounds at the saddle of the reduced sum of `7₆`

The box certificate of the saddle passes its test, so the sum has an expansion at its saddle with
a leading coefficient that is not zero.

## Main results

* `VolumeConjecture.Expansion.SevenSix.exists_hasExpansion_saddle`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SevenSix

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 3 where
  region := [(31, 97), (39, 116), (30, 118)]
  argRegion := [(77, 212), (70, 214), (142, 233), (26, 114), (39, 114), (141, 230)]
  core := [(31, 97), (39, 116), (30, 118)]
  saddleRe := [(25038, 25039), (36114, 36115), (34969, 34970)]
  saddleIm := [(-72351, -72338), (-65900, -65887), (27607, 27620)]
  height := 192516
  level := 1207614406
  formLower := 10737418
  pieces := 1
  fuel := 24

/-- The subdivision of the cube outside the region. -/
def outsideWords : List ℕ := [
    0x3c3ccf30cf03300e338c2b2c2cb00accb3c003c3ccf3cc3c30c2b2c2cb00acf0b300f3c0f0f33c3c333c0000,
    0x33c2f0acb0ec00fc0f003cfc23f080e3838e020f3f3f0c3cfc3f030300f23c83c2f3f0ccf3c33003f30ccfc3,
    0xfcc3f0003cfc0f3f03cf00fcc3f0f0fc33c00ff03f80f8e0203f30e3c832fc003fc0cf38c2cbb0b2c003c0fc,
    0x35d7000fcf3c03f3cf00170cf33cc0f3c33f0fc000d7c03cf3cfc00fcf303f0f0]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [0x2a80aa028a800]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [0x28a0]

/-- The certificate passes its test.  The covers are replayed along
their subdivisions. -/
theorem certificate_check : certificate.check sumData = true :=
  BoxCertificate.check_of_parts (by decide +kernel)
    (BoxCertificate.checkConcave_of_replay concaveWords (by decide +kernel))
    (BoxCertificate.checkOutside_of_replay outsideWords (by decide +kernel))
    (BoxCertificate.checkLines_of_replay linesWords (by decide +kernel))
    (by decide +kernel)

/-- The sum has an expansion at its saddle, with a leading coefficient that is not zero. -/
theorem exists_hasExpansion_saddle {u : ℂ} (hu : saddleRoot.IsRoot u) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ =>
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (Complex.exp (N * sumData.rate (saddleData.point u)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a :=
  BoxCertificate.exists_hasExpansion_saddle certificate_check saddleData_check
    (by decide +kernel) hu (by show ∑ j : Fin 6, _ + _ = _; simp [sumData, Fin.sum_univ_six])

end VolumeConjecture.Expansion.SevenSix

end
