import Canon.AlgebraicTopology.StableHomotopy.Smash

/-!
# The smash product of a spectrum with the sphere of dimension zero

The smash product of a spectrum with the pointed space `S⁰` of two points is the spectrum itself.

## Main definitions

* `Published2.Spectrum.smashUnit E`: the isomorphism from `E` to `E ∧ S⁰`.
-/

universe u

open CategoryTheory SequentialSpectrum

namespace Published2.Spectrum

/-- The **unit isomorphism** from a spectrum `E` to its smash product `E ∧ S⁰` with the pointed space
`S⁰` of two points.  It sends a point `x` to the class `[x, s]`, where `s` is the point of `S⁰` other
than the base point.

See more: hss-symmetric-spectra p.9
Convention: spectra are sequences of topological spaces; the points of S⁰ are false and true, and false is the base point. -/
def smashUnit (E : SequentialSpectrum.{u}) : E ⟶ E.smash Bool false where
  app n := ⟨fun x => E.smashMk Bool false n (x, true), by fun_prop⟩
  app_base _ := E.smashSpace_eq_base false (Or.inl rfl)
  app_structMap _ _ _ := rfl

end Published2.Spectrum
