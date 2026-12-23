/-
Framed links in a four-manifold along which 2-handles are attached.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Manifold.Morse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Attaching links

A closed four-manifold with a handle decomposition, its handles attached in the order of their
indices, is described by the union `X₁` of the handles of index at most one and by the framed link
in the boundary of `X₁` along which the 2-handles are attached, their attaching link.  Here such a
link is laid down inside the manifold: the part `X₁` is where a function `cut` is at most zero, its
boundary is the zero level, and the link is given by disjoint solid tori in that level.

## Main definitions

* `Published5.Cerf.IsTubeFamily h T`: the maps `T i` parametrise disjoint solid tori in the zero
  level of `h`.
* `Published5.Cerf.AttachingLink M`: the attaching links in `M`.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The maps `T i : ℝ × ℂ → M` parametrise disjoint solid tori in the zero level of the function
`h` on the four-manifold `M`: each of them is smooth, has period `2π` in the first variable and
takes its values in the level, and together they embed the solid tori `S¹ × D²`, one for each
`i`, whose points are the pairs `(t, w)` with `‖w‖ ≤ 1`: on these the differentials are injective
and distinct points have distinct images. -/
def IsTubeFamily (h : M → ℝ) {n : ℕ} (T : Fin n → ℝ × ℂ → M) : Prop :=
  (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (T i)) ∧
    (∀ i (t : ℝ) (w : ℂ), T i (t + 2 * Real.pi, w) = T i (t, w)) ∧
    (∀ i (p : ℝ × ℂ), h (T i p) = 0) ∧
    (∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, w))) ∧
    ∀ i j (s t : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

namespace IsTubeFamily

variable {h : M → ℝ} {n : ℕ} {T : Fin n → ℝ × ℂ → M}

/-- Each of the maps is smooth. -/
theorem contMDiff (hT : IsTubeFamily h T) (i : Fin n) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (T i) :=
  hT.1 i

/-- Each of the maps has period `2π` in the first variable. -/
theorem periodic (hT : IsTubeFamily h T) (i : Fin n) (t : ℝ) (w : ℂ) :
    T i (t + 2 * Real.pi, w) = T i (t, w) :=
  hT.2.1 i t w

/-- Each of the maps takes its values in the zero level. -/
theorem apply_eq_zero (hT : IsTubeFamily h T) (i : Fin n) (p : ℝ × ℂ) : h (T i p) = 0 :=
  hT.2.2.1 i p

/-- The differential of each map is injective at the points of the solid torus. -/
theorem mfderiv_injective (hT : IsTubeFamily h T) (i : Fin n) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, w)) :=
  hT.2.2.2.1 i t w hw

/-- Distinct points of the solid tori have distinct images. -/
theorem injective (hT : IsTubeFamily h T) (i j : Fin n) (s t : ℝ) (w w' : ℂ) (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) (h' : T i (s, w) = T j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  hT.2.2.2.2 i j s t w w' hw hw' h'

end IsTubeFamily

/-- An **attaching link** in the smooth four-manifold `M`: a framed link, for 2-handles to be
attached along, in the boundary of a compact part `X₁` of `M` that is a union of handles of index at
most one.  The part `X₁` is where a smooth function `cut` is at most zero.  Zero is a regular value,
so that the boundary is the zero level, and the critical points below it are non-degenerate of index
at most one, one for each handle.  The link is given by the attaching maps of the 2-handles,
disjoint embeddings `tube i` of the solid torus `S¹ × D²` in the level: its components are the
curves `t ↦ tube i (t, 0)`, and the solid tori about them give the framings.

See more: bbrp-algebraic-presentation-4 p.35 ; piergallini-bobtcheva-four-dimensional-2 p.22 ; sullivan-zhang-kirby-belts-categorified p.25
Convention: `M` need not be closed nor contain the 2-handles. `X₁` may be non-orientable, disconnected or empty; `cut` counts its handles by index, but does not choose them. `S¹` is `ℝ` modulo `2π`, and values `tube i (t, w)` with `‖w‖ > 1` mean nothing. -/
structure AttachingLink (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] where
  /-- The function that cuts `M` in two. -/
  cut : M → ℝ
  /-- The function is smooth. -/
  contMDiff_cut : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cut
  /-- The zero level is regular. -/
  isRegularValue_cut : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) cut 0
  /-- The part below the level is compact. -/
  isCompact_nonpos : IsCompact {x | cut x ≤ 0}
  /-- The critical points below the level are non-degenerate. -/
  isNondegenerate_of_neg : ∀ p, IsCriticalPoint (𝓡 4) cut p → cut p < 0 →
    IsNondegenerateCriticalPointB (𝓡 4) cut p
  /-- The critical points below the level have index at most one. -/
  index_le_one_of_neg : ∀ p, IsCriticalPoint (𝓡 4) cut p → cut p < 0 → morseIndexB (𝓡 4) cut p ≤ 1
  /-- The number of 2-handles. -/
  numTubes : ℕ
  /-- The parametrisations of the solid tori. -/
  tube : Fin numTubes → ℝ × ℂ → M
  /-- The solid tori are disjoint and lie in the level. -/
  isTubeFamily : IsTubeFamily cut tube

end Published5.Cerf
