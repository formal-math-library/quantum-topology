/-
Spanning discs of components of a link.
-/
import Canon.Knot.Basic

/-!
# Spanning discs

In the dotted circle notation a 1-handle of a four-dimensional handlebody is drawn as a component
of a link with a dot, together with a disc that the component bounds. The discs of different
components are disjoint; the components without a dot may cross them.

## Main definitions

* `Published2.DottedLink.IsSpanningDiscs L d Δ`: the maps `Δ i` are disjoint spanning discs of the
  components of `L` in `d`.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Published2.DottedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The maps `Δ i`, for `i` in the set `d`, are disjoint **spanning discs** of the components `L i`
of the link `L`. Each of them embeds the closed unit disc smoothly and runs along the component on
the unit circle, and no two of the discs meet. Components outside `d` may cross the discs.

See more: bbrp-algebraic-presentation-4 p.37 ; bbrp-algebraic-presentation-4 p.32
Convention: the discs are parametrised by the closed unit disc of `ℂ`, `exp (t * I)` going to the point `L i t`, and the parametrisation is smooth on all of `ℂ`; the ambient manifold may be any one. -/
def IsSpanningDiscs (L : Knot.Link I M n) (d : Set (Fin n)) (Δ : Fin n → ℂ → M) : Prop :=
  (∀ i ∈ d, ContMDiff 𝓘(ℝ, ℂ) I ∞ (Δ i) ∧ InjOn (Δ i) (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (Δ i) z)) ∧
    ∀ t : ℝ, Δ i (Complex.exp (t * Complex.I)) = L i t) ∧
  d.PairwiseDisjoint fun i => Δ i '' closedBall 0 1

end Published2.DottedLink
