import Canon.Published2.Spectrum.Shift

/-!
# Tests for the shift of spectra as a functor

The functor has the values of the library's shift.  A positive shift moves the maps of spaces, and a
negative shift keeps all of them.
-/

namespace Published2.Spectrum

open CategoryTheory CobordismProgram

variable {E E' : SequentialSpectrum.{0}}

/-- The values of the functor. -/
theorem shift_obj (k : ℤ) : (shift k).obj E = spectrumShift E k := rfl

/-- A positive shift moves the maps of spaces. -/
theorem shift_map_app (f : E ⟶ E') (k q : ℕ) :
    SequentialSpectrum.Hom.app ((shift k).map f) q = SequentialSpectrum.Hom.app f (k + q) :=
  rfl

/-- The shift by `-1` moves the maps of spaces in the other direction. -/
theorem shift_neg_one_map_app (f : E ⟶ E') (q : ℕ) :
    SequentialSpectrum.Hom.app ((shift (-1)).map f) (q + 1) = SequentialSpectrum.Hom.app f q :=
  rfl

/-- No information on a map is lost by a negative shift. -/
theorem faithful_shift_neg (j : ℕ) : (shift (-j)).Faithful where
  map_injective {E E' f g} h := by
    cases j with
    | zero =>
      refine SequentialSpectrum.hom_ext fun q x => ?_
      have key (a b : ℕ) (e : a = b) (H : SequentialSpectrum.Hom.app f a =
          SequentialSpectrum.Hom.app g a) : SequentialSpectrum.Hom.app f b =
            SequentialSpectrum.Hom.app g b := e ▸ H
      exact DFunLike.congr_fun (key (0 + q) q (Nat.zero_add q)
        (congrArg (fun φ => SequentialSpectrum.Hom.app φ q) h)) x
    | succ j =>
      have H (i : ℕ) : ∀ {E E' : SequentialSpectrum.{0}} {f g : E ⟶ E'},
          SpectrumShift.iterateDesuspendMap i f = SpectrumShift.iterateDesuspendMap i g →
            f = g := by
        induction i with
        | zero => exact fun h => h
        | succ i ih => exact fun h => SequentialSpectrum.hom_ext fun q x =>
            DFunLike.congr_fun (congrArg (fun φ => SequentialSpectrum.Hom.app φ (q + 1)) (ih h)) x
      exact H (j + 1) h

end Published2.Spectrum
