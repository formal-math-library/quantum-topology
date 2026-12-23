import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Saddle

/-!
# The expansion of the reduced sum of `6₂`

The box certificate of the saddle passes its test, so the sum over the range of the data grows
like `exp (N V) N ^ (3 / 2)`, `V` the rate at the saddle, with an expansion to all orders
whose leading coefficient is not zero.

## Main definitions

* `VolumeConjecture.Expansion.SixTwo.certificate`: the boxes, the height and the level.

## Main results

* `VolumeConjecture.Expansion.SixTwo.exists_hasExpansion_sum`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SixTwo

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 3 where
  region := [(28, 106), (63, 162), (28, 118)]
  argRegion := [(150, 228), (151, 228), (28, 106), (11, 114), (71, 197)]
  core := [(28, 106), (63, 162), (28, 118)]
  saddleRe := [(37140, 37141), (53593, 53594), (31592, 31593)]
  saddleIm := [(-18665, -18652), (-23035, -23022), (78996, 79009)]
  height := 52429
  level := 749820000
  formLower := 1073741
  pieces := 2
  fuel := 24

/-- The subdivision of the cube outside the region. -/
def outsideWords : List ℕ := [
    0x3cccf333003ccf33c0ccfc33c3f3033f0c007133cf3333cf033f0c0cfccc30f33c33c3cccf00f0fccc3c0000,
    0xcf8ce3030b8ce3082f3c2002e338c20bcc808f8ce30332f320b80020ae0b808ee0c0e3080fc3f033cf0f3c0c,
    0x33e338c0c0cfe338c0cc300ee0b808ee0b800e3c03f000ff0fc0c3f3300bf0c2b8ce3082e338c2023e338c0,
    0xfcb8ce3082e33c2023e338c0cf8ce3030b8ce3082e338c2002f320b808f8cf0332e338c20bcc8000ff8f0e3c,
    0xc3fcc0cf3ccfcc3f03030fc333cf30cf00f003e338c0cf30ae0b808ee0b800b8323b82e00082e3b83038c200,
    0x2e0b800b8ce3082e338c2023e338c0cf8ce3030bcf082e338c200080f3c3f0fc0cf33cf030003710fcc3f303,
    0xc38f00c0c0003cf0e338e00cf3c3c8e0f803fc00bfc02ee0232e0b808fb80020af38c20b8ce30808fe338c0c,
    0xc20b8ce30800bce3082e338c2023e338c0cf8ce3030b8ce3082e338c20003ff38c0cf8ce303033f8ce3033e3,
    0xce3ee00082ec23b82e002e0b808ee0b800200fec23ee002e0b808ee0b8000ff300f2e0bf0808fe338c0c2f38,
    0x803e3838e003f30f8e0c020f3f3c300fc3c32c8b20c3cfc3300037c10fcf383e003ff8c0c03fe3030e382238,
    0xfc33e3838e00f8e0e3800388e38220803fc3ce3030f3f032c8b20c00fc3c3f303f0fc0fccf303f00f8e0e3,
    0xff3c3c0fcf0c0fc3cff033f0c03fcf0000fcf03f03ccf30f3c0fcf003cf3c0f0f3fcf38003ff00fc3f3f0,
    0x15f030fc1f0f303f0f3c3fc]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [
    0x649084924210109846108261184200561184045846101002898461082611842020a82611842098461080a000,
    0x20282986022618080a800561011924212490840426118420984610801584610116118404019242124908404,
    0x29826020a26098080a61808986]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [
    0x840464908492421010984610826118420056118404584610100298461082611842020a611842098461080800,
    0x29826020a6098080a056101192421249084042611842098461080158461011611840401924212490]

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

end VolumeConjecture.Expansion.SixTwo

end
