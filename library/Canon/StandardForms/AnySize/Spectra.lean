import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Small spectra in the universe of a target

The spaces of a spectrum such as the Madsen–Tillmann spectrum are small, while the invertible
objects of a target may form a spectrum in any universe `w`.  To have maps from the one to the
other, the small spectrum is lifted to that universe, space by space.

## Main definitions

* `StandardForms.AnySize.liftSpectrum E`: a small spectrum in the universe `w`.
-/

universe w

namespace StandardForms.AnySize

/-- The **lift of a small spectrum** `E` to the universe `w`: each space `E_n` keeps its points, its
topology and its base point, and the structure maps act on them as those of `E` do.

See more: standard textbooks
Convention: small objects enter a larger universe through Mathlib's lift `ULift` of types, level by level. -/
def liftSpectrum (E : SequentialSpectrum.{0}) : SequentialSpectrum.{w} where
  space n := ULift.{w} (E.space n)
  base n := ULift.up (E.base n)
  structMap n := ⟨fun p => ULift.up (E.structMap n (p.1, p.2.down)),
    continuous_uliftUp.comp ((E.structMap n).continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))⟩
  structMap_zero n x := congrArg ULift.up (E.structMap_zero n x.down)
  structMap_one n x := congrArg ULift.up (E.structMap_one n x.down)
  structMap_base n t := congrArg ULift.up (E.structMap_base n t)

end StandardForms.AnySize
