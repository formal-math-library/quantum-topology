import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.LoopSpaces
import Canon.Published5.SpectrumCollapse

/-!
# The collapse maps on loop spaces

The collapse map from the Madsen–Tillmann spectrum to the spectrum of manifolds induces maps of loop
spaces, from the loops of affine planes to the loops of manifolds. They commute with stabilisation.

## Main definitions

* `Published5.collapseLoops θ k q`: the map of the `q`-fold loop spaces of planes and of manifolds
  in `ℝ^(k+q)`.
* `Published5.collapseLadder θ k`: these maps as a map of sequences.
-/

open CategoryTheory CobordismProgram

noncomputable section

namespace Published5

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (k : ℕ)

/-- The **collapse map on loops**, from the `q`-fold loops in the Thom space of the `d`-planes of
`ℝ^(k+q)` with a `θ`-structure to the `q`-fold loops in the space `Ψ_θ(ℝ^(k+q))` of manifolds that
are closed as subsets, compact or not: at each point of the cube the affine plane given by the loop.

See more: schommer-pries-invertible-tft p.26
See more: bokstedt-madsen-cobordism-category-waldhausen p.10
Convention: the map of q-fold loop spaces that the first source's L induces (Corollary 3.8, last display), for planes and manifolds of ℝ^(k+q); θ is any continuous map to the infinite Grassmannian. -/
def collapseLoops (q : ℕ) : loopStage (spectrumShift (madsenTillmann θ) k) q ⟶ loopStage
    (spectrumShift (manifoldSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) k) q :=
  loopStageMap (spectrumShiftMap (spectrumCollapse θ) k) q

/-- The **collapse maps on loops as a map of sequences**, from the loop spaces of the shifted
Madsen–Tillmann spectrum `Σ^k MTθ(d)` to those of the spaces `Ψ_θ(ℝ^(k+q))` of manifolds: they
commute with the stabilisation maps. In the limit they give the map of infinite loop spaces.

See more: schommer-pries-invertible-tft p.26
See more: gmtw-homotopy-type-cobordism p.22
Convention: the first source has the map of loop spaces (Corollary 3.8, last display) for one dimension of the surrounding space at a time, the second the colimit of the loop spaces of planes; k is the number of long directions; spaces stand for their singular sets. -/
def collapseLadder : loopSystem (spectrumShift (madsenTillmann θ) k) ⟶ loopSystem
    (spectrumShift (manifoldSpectrum (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) k) :=
  loopSystemMap (spectrumShiftMap (spectrumCollapse θ) k)

end Published5
