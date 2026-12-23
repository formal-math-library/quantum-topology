import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.MadsenTillmann
import Canon.Published5.ManifoldSpectrum

/-!
# The sequences of long manifolds, of loops of closed manifolds and of loops of planes

The classifying space of the cobordism category is compared with the infinite loop space of a
Madsen–Tillmann spectrum through spaces of manifolds in euclidean spaces of growing dimension.
Three sequences of spaces occur: the long manifolds, which extend to infinity in one direction,
the loops in the spaces of all closed manifolds, and the loops in the Thom spaces of affine planes.

## Main definitions

* `Published5.longSeq F E d`: the spaces `ψ_E(1+q, 1)` of long manifolds.
* `Published5.closedSeq F E d`: the spaces `Ω^q Ψ_E(ℝ^(1+q))` of loops of closed manifolds.
* `Published5.planeSeq θ`: the spaces of `q`-fold loops in the Thom space of the planes of
  `ℝ^(1+q)` with a `θ`-structure.
-/

open Bundle CategoryTheory CobordismProgram

noncomputable section

namespace Published5

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (d : ℕ)

/-- The **sequence of the spaces of long manifolds** under stabilisation: in the place `q` the
singular set of the space `ψ_E(1+q, 1)` of the `d`-manifolds with an `E`-structure that are closed
in `ℝ^(1+q)` and lie in `ℝ × (-1, 1)^q`, and the maps that add a last coordinate.

See more: bokstedt-madsen-cobordism-category-waldhausen p.9
See more: gmtw-homotopy-type-cobordism p.14
Convention: the case k = 1 of the first source, whose box (-1,1)^q replaces the properness of the second; q counts the bounded coordinates; the manifolds carry a bundle map to E; spaces stand for their singular sets. -/
def longSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun q =>
    TopCat.toSSet.map (TopCat.ofHom (stabiliseLong F E d (1 + q) 1))

/-- The **sequence of the loop spaces of the spaces of closed manifolds** under stabilisation: in
the place `q` the singular set of `Ω^q Ψ_E(ℝ^(1+q))`, the maps of the cube `[0, 1]^q` that send its
boundary to the empty manifold, and the maps given by the structure maps of the spectrum of spaces
of manifolds.

See more: bokstedt-madsen-cobordism-category-waldhausen p.10
See more: schommer-pries-invertible-tft p.24
Convention: the number of loop coordinates is one less than the dimension, k = 1 in both sources; a loop γ is stabilised to (t, s) ↦ γ(s) × {c}, t = 1/(1+exp(-c)), which the sources leave out; spaces stand for their singular sets. -/
def closedSeq : ℕ ⥤ SSet.{0} :=
  loopSystem (spectrumShift (manifoldSpectrum F E d) 1)

variable {d} in
/-- The **sequence of the loop spaces of the spaces of affine planes** under stabilisation: in the
place `q` the singular set of the `q`-fold loops in the Thom space of the complement bundle over
the `d`-planes of `ℝ^(1+q)` with a `θ`-structure. The colimit is the infinite loop space
`Ω^(∞-1) MTθ(d)`.

See more: gmtw-homotopy-type-cobordism p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: θ is any continuous map to the infinite Grassmannian; q is one less than the dimension of the space around the planes; spaces stand for their singular sets. -/
def planeSeq {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    ℕ ⥤ SSet.{0} :=
  loopSystem (spectrumShift (madsenTillmann θ) 1)

end Published5
