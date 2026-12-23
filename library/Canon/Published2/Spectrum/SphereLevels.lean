import Canon.Lemmas.Links2.LoopLevels

/-!
# The infinite loop spaces of the suspensions of a spectrum

For a sequential spectrum `E` the infinite loop spaces `Ω^∞ (E ∧ S^m)` of the suspensions of `E` are
the levels of a spectrum of simplicial sets.

## Main definitions

* `Published2.Spectrum.sphereSmash m`: the functor `E ↦ E ∧ S^m`.
* `Published2.Spectrum.sphereLevels`: the functor that sends `E` to the spectrum with the levels
  `Ω^∞ (E ∧ S^m)`.
-/

universe u

open CategoryTheory CobordismProgram

namespace Published2.Spectrum

/-- The smash product with the sphere `S^m`, as a functor `E ↦ E ∧ S^m` of sequential spectra.  It
is the `m`-fold suspension: `E ∧ S^{m+1} = (E ∧ S^m) ∧ S¹`.  A map `f : E → E'` goes to the map
`[x, s] ↦ [f(x), s]` of smash products.

See more: freed-hopkins-reflection-positivity-invertible-phases p.40
Convention: the sphere S^m is the m-fold smash power of the circle I/{0, 1}, and E ∧ S^0 is E. -/
def sphereSmash : ℕ → SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u}
  | 0 => 𝟭 _
  | m + 1 => sphereSmash m ⋙ SequentialSpectrum.suspensionFunctor

/-- The spectrum of the infinite loop spaces `Ω^∞ (E ∧ S^m)` of the suspensions of a spectrum `E`,
as a functor of `E`.  The structure map `Ω^∞ (E ∧ S^m) ∧ S¹ → Ω^∞ (E ∧ S^{m+1})` sends a loop `γ` in
`E_q ∧ S^m` and a point `t` of the circle to the loop `x ↦ [γ(x), t]`.

See more: Adams, Stable Homotopy and Generalised Homology, Part III
Convention: the infinite loop spaces are simplicial sets, and so the value is a spectrum of simplicial sets. -/
noncomputable def sphereLevels : SequentialSpectrum.{0} ⥤ SSet.Spectrum.{0} where
  obj E := LoopLevels.spectrum (fun m => (sphereSmash m).obj E) fun _ => 𝟙 _
  map f := LoopLevels.map (fun m => (sphereSmash m).map f) fun _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm
  map_id E := SSet.Spectrum.Hom.ext (funext fun m =>
    (congrArg infiniteLoop.map ((sphereSmash m).map_id E)).trans (infiniteLoop.map_id _))
  map_comp f g := SSet.Spectrum.Hom.ext (funext fun m =>
    (congrArg infiniteLoop.map ((sphereSmash m).map_comp f g)).trans (infiniteLoop.map_comp _ _))

end Published2.Spectrum
