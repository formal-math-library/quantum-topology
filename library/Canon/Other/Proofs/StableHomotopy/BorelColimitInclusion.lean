import Canon.Other.Proofs.StableHomotopy.BorelColimit

/-!
# The inclusions of the stages in a colimit of Borel spectra

The inclusion of a stage in the colimit of a sequence of Borel spectra is equivariant.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- The inclusion of a stage in the colimit of Borel spectra. -/
def borelColimitInclusion {G : Type} [Group G] [Finite G] (E : ℕ ⥤ BorelSpectrum G) (i : ℕ) :
    E.obj i ⟶ borelColimit E where
  hom := Spectrum.colimitInclusion (E ⋙ Action.forget Spectrum G) i
  comm g := by
    refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
    rfl

end StableHomotopy

end Canon

end
