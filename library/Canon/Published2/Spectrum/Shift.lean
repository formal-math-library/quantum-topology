import Canon.Lemmas.Links2.SpectrumShift

/-!
# The shift of spectra as a functor

The library has the shift `CobordismProgram.spectrumShift E k` of a sequential spectrum `E` by an
integer `k`, with the spaces `E_{k+q}`.  This file makes it a functor.

## Main definitions

* `Published2.Spectrum.shift k`: the shift by `k`, as a functor.
-/

open CategoryTheory CobordismProgram Published2.SpectrumShift

namespace Published2.Spectrum

/-- The **shift** `Σ^k` of sequential spectra by an integer `k`, as a functor.  The spectrum `Σ^k E`
has the spaces `E_{k+q}`, and a map `f : E → E'` goes to the map `Σ^k E → Σ^k E'` of the maps of
spaces `f_{k+q} : E_{k+q} → E'_{k+q}`.

See more: hopkins-singer-quadratic-functions p.47
Convention: a spectrum has no spaces of negative index; for negative k the spaces of Σ^k E with k + q negative are points. -/
def shift (k : ℤ) : SequentialSpectrum.{0} ⥤ SequentialSpectrum.{0} where
  obj E := spectrumShift E k
  map f := match k with
    | Int.ofNat k =>
      { app := fun q => f.app (k + q)
        app_base := fun q => f.app_base (k + q)
        app_structMap := fun q => f.app_structMap (k + q) }
    | Int.negSucc j => iterateDesuspendMap (j + 1) f
  map_id E := match k with
    | Int.ofNat _ => rfl
    | Int.negSucc j => iterateDesuspendMap_id (j + 1) E
  map_comp f g := match k with
    | Int.ofNat _ => rfl
    | Int.negSucc j => iterateDesuspendMap_comp (j + 1) f g

end Published2.Spectrum
