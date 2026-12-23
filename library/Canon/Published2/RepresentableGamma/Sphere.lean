/-
The wedges of sphere spectra and the spectra of the representable Γ-spaces.
-/
import Canon.Published2.FreeSpectrumMap
import Canon.Published2.RepresentableGamma

/-!
# Sphere spectra and representable Γ-spaces

The spectrum of the representable Γ-space `Γ^m` is the `m`-fold product of the sphere spectrum.  The
`m`-fold wedge of the sphere spectrum maps to it, each copy to its own factor.  For `m = 1` this is
an isomorphism.

## Main definitions

* `Published2.RepresentableGamma.ofSphere`: the map from the `m`-fold wedge of the sphere spectrum
  to the spectrum of `Γ^m`.
-/

universe u

open CategoryTheory HigherCat Limits MonoidalCategory Opposite Simplicial

namespace Published2.RepresentableGamma

/-- The **canonical map from the `m`-fold wedge of the sphere spectrum to the spectrum of `Γ^m`**.
The wedge is the free spectrum at the level `0` on `m` points with a disjoint base point, so a map
out of it is given by `m` vertices of the level `0`.  This one takes the point `k` to the pointed
map from `⟨m⟩` to `⟨1⟩` that is `1` at `k` alone, a vertex of `Γ^m` at `⟨1⟩`.

See more: schwede-symmetric-spectra p.153
Convention: the sequential spectra are taken, without the actions of the symmetric groups. -/
noncomputable def ofSphere (m : ℕ) :
    (FreeSpectrum.free 0).obj ((disjointBasepoint SSet.{u}).obj (∐ fun _ : Fin m => 𝟙_ SSet)) ⟶
      spectrum.obj (op (m : SegalGamma)) :=
  let vertex (k : Fin m) : ((gammaSpace.{u}.obj (op (m : SegalGamma))).obj
    ((1 : ℕ) : SegalGamma)) _⦋0⦌ := ⟨SegalGamma.segalMorphism m k⟩
  FreeSpectrumMap.ofLevel 0 (Under.homMk (coprod.desc
    (Sigma.desc fun k => SSet.const (Quot.mk _ (some (vertex k))))
    ((spectrum.obj (op (m : SegalGamma))).base 0)) (coprod.inr_desc _ _))

end Published2.RepresentableGamma
