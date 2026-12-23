import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Saddle

/-!
# The bounds at the saddle of the double twist sum of `7₄`

The box certificate of the saddle passes its test, so the double twist sum has an expansion at
its saddle with a leading coefficient that is not zero.

## Main results

* `VolumeConjecture.Expansion.SevenFour.exists_hasExpansion_saddle`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SevenFour

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 3 where
  region := [(150, 228), (23, 177), (23, 177)]
  argRegion := [(145, 239), (6, 189), (23, 206), (6, 189), (23, 206)]
  core := [(150, 228), (23, 177), (23, 177)]
  saddleRe := [(108419, 108420), (76862, 76863), (76862, 76863)]
  saddleIm := [(-31206, -31193), (-42245, -42232), (-42245, -42232)]
  height := 126835
  level := 877032000
  formLower := 10737418
  pieces := 0
  fuel := 24

/-- The subdivision of the cube outside the region. -/
def outsideWords : List ℕ := [
    0xc0fc332ccf0cc02b2c2cb0332cb0b2c0cc0f32cccc30bcccc3ccccc3ccccc000df40437404fc3cf03cfc000,
    0x2c0c3b0f0cb2c2cb03003cf0bf03f330c00becb030f32cb0b2c0c02b2c3c32cb0b2c0c30acb0b2c0cb2c2cc3,
    0xc0c03f3c3cf00cf08f3c2fc33b2c0c2cb0b2c0cb2c2cb0300bf0ccb2c2cb032cb0b2c0c000f32ec3b032cb0b,
    0x3032e3808bc8f2020ec3b003f8e0c3e383030fe3830cc0cbc8f2022f238083b0ec0030fccb8e022c83b0c0f,
    0xf308f20f2e383238e0c803b8cc8f2000803cf0f30f3c38e0ee380308f3f2cb0300034ff8e0c0c3f8e0c3e383,
    0x23b2c0033f0ccb82c23b303c0c00f3c3cf03fcf0f3c00f0ff023f3c083cbe0c8e383200f2e383238e0c80023,
    0x20f3c3c8ee0c0f0bfb0ec0c00034cff38c0cf8ce303033f8ce3033e33c0c0c2f20bcf0808ecb00bcf082f320,
    0xb2e02f80830300f3c3f03cf0f03cfcf0f3c030fc3f023cf0b8ce3082e338c2003f0f08f32e338c20b8cf0800,
    0x3cf0f0f3c3c0f3c3cf03cffc3cf000f833f08ee0bf080038f20ee3803b8f2000800f3fc3c]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [
    0x900892421924028028a08a28a08288a282028a00a28a08288a2028a02a08a2820a28228a80a00a2800a2a000,
    0x82a282028a002490864909009242192400a800a2882a028a08288a2820a2880a280a288a2028024892064901,
    0xa280a28280a282828a08092424816402490864900249086490080a82828288a2820a28a080a28028a08a8a0,
    0x2888a]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [
    0x10610061184216118400a200a2828a018604861205846101618100a0611842161811860402028a0a280a2800,
    0x28a0a280581184184815604018461085846100184610858604618100a00a2828a018461085846]

/-- The certificate passes its test.  The covers are replayed along
their subdivisions. -/
theorem certificate_check : certificate.check sumData = true :=
  BoxCertificate.check_of_parts (by decide +kernel)
    (BoxCertificate.checkConcave_of_replay concaveWords (by decide +kernel))
    (BoxCertificate.checkOutside_of_replay outsideWords (by decide +kernel))
    (BoxCertificate.checkLines_of_replay linesWords (by decide +kernel))
    (by decide +kernel)

/-- The double twist sum has an expansion at its saddle, with a leading coefficient that is not
zero. -/
theorem exists_hasExpansion_saddle {u : ℂ} (hu : rootData.IsRoot u) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ =>
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (Complex.exp (N * sumData.rate (saddleData.point u)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a :=
  BoxCertificate.exists_hasExpansion_saddle certificate_check saddleData_check
    (by decide +kernel) hu (by show ∑ j : Fin 5, _ + _ = _; simp [sumData, Fin.sum_univ_five])

end VolumeConjecture.Expansion.SevenFour

end
