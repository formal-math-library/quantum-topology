/-
Maps of spectra out of free spectra.
-/
import Canon.Lemmas.Links2.FreeSpectrum
import Canon.Published2.FreeSpectrum

/-!
# Maps out of free spectra

The free spectrum on a pointed simplicial set `K` at the level `n` is the value at `K` of the left
adjoint of the functor that takes a spectrum to its level `n`.  So a pointed map from `K` to the
level `n` of a spectrum extends to a map of spectra in one way.  It is given by the structure maps:
at the level `n + m` a simplex `x` of `K`, suspended `m` times, goes to the `m`-fold suspension of
its image.

## Main definitions

* `Published2.FreeSpectrumMap.ofLevel n f`: the map of spectra that extends a pointed map `f` to the
  level `n`.
* `Published2.FreeSpectrumMap.ofSimplex n x`: the map of spectra given by a simplex `x` of the level
  `n`, defined on the free spectrum on a simplex with a disjoint base point.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits

namespace Published2.FreeSpectrumMap

open FreeSpectrum

/-- The map of spectra from the free spectrum on `K` at the level `n` to the spectrum `E` that
extends a pointed map `f` of `K` to the level `n` of `E`.

See more: hss-symmetric-spectra p.43 -/
noncomputable def ofLevel (n : ℕ) {K : PointedSSet.{u}} {E : SSet.Spectrum.{u}}
    (f : K ⟶ Under.mk (E.base n)) : (free n).obj K ⟶ E :=
  ((adjunction n).homEquiv K E).symm f

/-- The map of spectra that corresponds to a simplex `x` of dimension `k` of the level `n` of the
spectrum `E`.  It is defined on the free spectrum at the level `n` on the simplex `Δ[k]` with a
disjoint base point, which for `k = 0` is the sphere `S⁰`.

See more: hss-symmetric-spectra p.43 -/
noncomputable def ofSimplex (n : ℕ) {k : ℕ} {E : SSet.Spectrum.{u}} (x : E.X n _⦋k⦌) :
    (free n).obj ((disjointBasepoint SSet.{u}).obj Δ[k]) ⟶ E :=
  ofLevel n (Under.homMk (coprod.desc (SSet.yonedaEquiv.symm x) (E.base n)) (coprod.inr_desc _ _))

end Published2.FreeSpectrumMap
