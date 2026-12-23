import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Saddle

/-!
# The expansion of the reduced sum of `7₇`

The box certificate of the saddle passes its test, so the sum over the range of the data grows
like `exp (N V) N ^ (3 / 2)`, `V` the rate at the saddle, with an expansion to all orders whose
leading coefficient is not zero.

## Main definitions

* `VolumeConjecture.Expansion.SevenSeven.certificate`: the boxes, the height and the level.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.exists_hasExpansion_sum`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SevenSeven

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 4 where
  region := [(31, 97), (47, 127), (47, 127), (31, 97)]
  argRegion := [(78, 224), (78, 224), (94, 254), (159, 225), (47, 127), (47, 127), (31, 97)]
  core := [(31, 97), (47, 127), (47, 127), (31, 97)]
  saddleRe := [(32031, 32032), (42245, 42246), (42245, 42246), (32031, 32032)]
  saddleIm := [(34263, 34276), (-36900, -36887), (-36900, -36887), (34263, 34276)]
  height := 83886
  level := 1305200000
  formLower := 10737418
  pieces := 0
  fuel := 32

/-- The subdivision of the cube of indices outside the region. -/
def outsideWords : List ℕ := [
    0xf32cb00fc0f3f303c0f323c3c8c3c2f0b0f03c3ccccf3330f00f2ccb3033c3ccf02ccb30cf0f0f3c3f000000,
    0xb00cf3c3cc2cb0b2c030fcf0c33f330c0e3332c3ccb03c3c2cb0b2c0f0f03cf0ccf0f3333c003cfcf02338c0,
    0x38e0e380e3838c083e0cf308f3c203cc2f300ff0333ccf3c0cc3cf0fc0ccf3c3cf033003cf0f3c0f8c32c3cc,
    0xf3c3cc203cfcf0c0f3f3c3003f0f20fc3c80f0f23c838e038e0e380238e0e30e33c083c0e3838e038e0e3802,
    0xf3fc0fc20f3803f0f0e383c8f2038ce380238ce380f8c0803cf3c38e0e38023ce3838e0083ce38308f8cc200,
    0xf3c08c0fc2cb00fc03cf30cf3cc30f0f233cc8f03c2cbc0f03c03f0cf0f3cb3033c0fc33c3c2ccb30cf0f000,
    0xcf3c0f2c3f0cb00cf3cf02cb0b2c0303fc0cf0fcf033c0f32c3cccb033c2cb0b2c0f0f000ff03fcc03c3ce33,
    0xc3cc238e0e380e383e00830fe03f023cc838e0e380e3838e008e3838e038ce380203f02fc000ffc033fcc0c3,
    0x23f8c083cf0e3838e008f8e0e380200f3cf0200ffc033fcf00c3f3c3f00cfcf0f3c0303f0f20fcc3cc80cf83,
    0x3c00fc3cf0f0f3c3cf0003cffc00ff03fcf000fe0ff03fe00803fc0f3e03c238e0e3c80f38e00803cf3ce380,
    0xf00f0f0f3f0cf0c3f03f0f0000f3c3cfc03cf0f3c0f3c3cf003f0f3cf03cf0f3c003cf0fc3c0f3c3cf03cf0f,
    0x3f3c3cf300fc33fcf00c3fc30f0f3cfc30c3f0003cfc3fc03c3f30ff0fc0ff00c0fc3f000fcf30f3cc03fc,
    0xccf3cf0fc030f3cc0f3c3cf30f3c0cf03f0f3c000017c05f3c00d7cf000f3c3cffc00fc3f03f0ffc0fc3f00c,
    0xfc3cffc0303f0f3fcc0cf0001705c0cf3cf03f0fc3f000fc3cffc0ff0003f0fc03cf33f3c0fcf00c0f3c03,
    0x3d7c00f3cfc0f3c3cf000fcf30f3c3cf003cf0fc3f03cf0f3c00057033c3cfc0fc3fff0000fc3cf3fcf00c,
    0xf0f3c0f30f33f0f003cf0f3f00f3f00fc3cf3c00f3c3f0f03cf303f0fc3cf00000d5f00175c170005f1705c0,
    0xcfc3cf00f3c3cf0fc3c0001705c0d7c00f3ccf3c3cf000f3c3cf03f3c3cf003cf0fc3cf0f3c0005f01703c3c,
    0x3575700005d705f000157c0c5c170000d7cf0035f3c003cd7c00ff0fc03cf0f3c3cf000f3f3c3cf003]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [
    0x2a880a28a00aa02a8028a280a828aa80000]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [
    0x288a220a2228880a0a280]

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
    (by decide +kernel) hu (by show ∑ j : Fin 7, _ + _ = _; simp [sumData, Fin.sum_univ_seven])

end VolumeConjecture.Expansion.SevenSeven

end
