/-
Isotopies between two diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isotopies between two diffeomorphisms

An isotopy between two diffeomorphisms of a manifold `M` onto a manifold `N` is a smooth family of
diffeomorphisms that leads from the one to the other.  Like an ambient isotopy it is recorded by its
track, a diffeomorphism of the products with the line of times.

## Main definitions

* `Published2.DiffeomorphismIsotopy I J f g`: the isotopies from `f` to `g`.
-/

namespace Published2

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- An *isotopy* from the map `f` to the map `g` of a manifold `M` to a manifold `N`: a smooth
family of diffeomorphisms `F t` of `M` onto `N`, one for each time `t`, which is `f` up to the time
`0` and `g` from the time `1` on.  It is given by its track `(t, x) ↦ (t, F t x)`, a diffeomorphism
of `ℝ × M` onto `ℝ × N` that preserves the time.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1; Freed, Bordism:
old and new, Definition 14.5
Convention: the time runs over the whole real line, and nothing moves before the time 0 or after the time 1. -/
@[ext]
structure DiffeomorphismIsotopy (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] (f g : M → N) where
  /-- The track of the isotopy. -/
  track : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × N)
  /-- The track preserves the time. -/
  fst_track : ∀ p, (track p).1 = p.1
  /-- Up to the time `0` the isotopy is `f`. -/
  snd_track_of_le : ∀ t x, t ≤ 0 → (track (t, x)).2 = f x
  /-- From the time `1` on the isotopy is `g`. -/
  snd_track_of_ge : ∀ t x, 1 ≤ t → (track (t, x)).2 = g x

end Published2
