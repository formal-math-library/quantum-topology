/-
Homotopy of framed links relative to some of their components.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Logic.Relation

/-!
# Homotopy of framed links

The components of a framed link in a manifold `M` are annuli, parametrised by bands
`b i : ℝ × ℝ → M`.  In a homotopy of framed links the annuli move smoothly and stay immersed, so
that the framing moves along, but they may pass through themselves and through each other: the link
changes by isotopy and by crossing changes.  In a homotopy relative to some components these do not
move.

## Main definitions

* `Published2.FramedHomotopy.FramedHomotopic I S b b'`: the bands `b` and `b'` are homotopic
  relative to the components in `S`.
-/

open scoped Manifold ContDiff

namespace Published2.FramedHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed links with the annuli `b i` and `b' i`, where `b i (s, t)` is the point at `s` modulo
`1` along the annulus and at `t ∈ [-1, 1]` across it, are **homotopic relative to the components in
`S`**: a finite chain of smooth families of immersed annuli in the interior of `M`, not necessarily
embedded or disjoint, leads from the one to the other, and the annuli of the components in `S` do
not move.

See more: przytycki-sikora p.5
Convention: components are numbered and parametrised, and a homotopy relative to no component is one of the whole link; the annuli stay immersed, since otherwise a homotopy could change the framing at will. -/
def FramedHomotopic {ι : Type*} (S : Set ι) : (ι → ℝ × ℝ → M) → (ι → ℝ × ℝ → M) → Prop :=
  Relation.EqvGen fun b b' => ∃ F : ℝ → ι → ℝ × ℝ → M,
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => F x.1 i x.2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s t, F u i (s + 1, t) = F u i (s, t)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → I.IsInteriorPoint (F u i (s, t)) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F u i) (s, t))) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ S, F u i = b i) ∧ F 0 = b ∧ F 1 = b'

end Published2.FramedHomotopy
