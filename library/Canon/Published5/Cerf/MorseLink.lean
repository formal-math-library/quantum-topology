/-
The attaching links that Morse functions and their gradient-like fields give.
-/
import Canon.Export.Manifold.PseudoGradient
import Canon.Published5.Cerf.AttachingLink
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Attaching links of Morse functions

A Morse function `f` on a closed four-manifold and a gradient-like field `X` of it decompose the
manifold into handles, one for each critical point.  When a level separates the critical points of
index at most one from the others, and no orbit ends in a critical point of index two without
having crossed the level, the orbits into such a point leave the level along a circle, the
attaching circle of its 2-handle.

## Main definitions

* `Published5.Cerf.IsAttachingTube f X p T`: the map `T` is a framed attaching circle of the
  critical point `p` of index two.
* `Published5.Cerf.IsAttachingLinkOf f X L`: the attaching link `L` is given by the function `f` and
  its field `X`.
* `Published5.Cerf.HasAttachingLink f L`: it is given by `f` and some field.
-/

open Manifold Export.Manifold Metric Set
open scoped Manifold ContDiff

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The map `T : ℝ × ℂ → M` is a *framed attaching circle* of the critical point `p` of index two
of the function `f` with the gradient-like field `X`.  In some chart centred at `p`, with
coordinates `(x, y)` in `ℝ² × ℝ²`, the function is `f p - |x|² + |y|²` and the field its Euclidean
gradient.  For some `δ > 0` such that the chart shows the ball of radius `2δ`, the solid torus of
the points with `|y| ≤ δ` and `|x|² = 2δ² + |y|²` is the product of a circle and a disc by means of
`(t, w) ↦ (δ √(2 + |w|²) e^{it}, δ w)`, and `T` carries `(t, w)` to a point of the orbit through
this one. -/
def IsAttachingTube (f : M → ℝ) (X : ∀ x : M, TangentSpace (𝓡 4) x) (p : M) (T : ℝ × ℂ → M) :
    Prop :=
  ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, ∃ δ : ℝ, p ∈ e.source ∧ e p = 0 ∧
    (∀ x ∈ e.source, f x = f p - e x 0 ^ 2 - e x 1 ^ 2 + e x 2 ^ 2 + e x 3 ^ 2 ∧
      mfderiv (𝓡 4) (𝓡 4) e x (X x) = !₂[-2 * e x 0, -2 * e x 1, 2 * e x 2, 2 * e x 3]) ∧
    0 < δ ∧ closedBall 0 (2 * δ) ⊆ e.target ∧
    ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ∃ γ : ℝ → M, IsMIntegralCurve γ X ∧ T (t, w) ∈ range γ ∧
      e.symm (δ • !₂[√(2 + ‖w‖ ^ 2) * Real.cos t, √(2 + ‖w‖ ^ 2) * Real.sin t, w.re, w.im]) ∈
        range γ

/-- The attaching link `L` in the closed four-manifold `M` is the one *of* the Morse function `f`
with the gradient-like field `X`: the critical points of index at most one lie below the level of
`L` and the others above it, the field crosses the level upwards, and the solid tori of `L` are
framed attaching circles of the critical points of index two, one for each.

See more: zemke-link-cobordisms-functoriality p.96 ; zemke-link-cobordisms-functoriality p.97 ; juhasz-tqft-via-surgery p.12
Convention: all critical points of index two at once; each orbit into one of them crosses the level, so none leads from one to another. The framing is that of Juhász's Definition 2.12 with `ε = 2δ²`. The level need not be one of `f`. No orientation, so the charts have either one. -/
structure IsAttachingLinkOf [CompactSpace M] [T2Space M] (f : M → ℝ)
    (X : ∀ x : M, TangentSpace (𝓡 4) x) (L : AttachingLink M) : Prop where
  /-- The field is a pseudo-gradient of the function. -/
  isPseudoGradient : IsPseudoGradient 4 f X
  /-- The field crosses the level from the negative to the positive side. -/
  pos : ∀ x, L.cut x = 0 → (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.cut x (X x)
  /-- The critical points of index at most one are on the negative side. -/
  neg_of_index_le_one : ∀ p, IsCriticalPoint (𝓡 4) f p → morseIndexB (𝓡 4) f p ≤ 1 → L.cut p < 0
  /-- The critical points of index at least two are on the positive side. -/
  pos_of_two_le_index : ∀ p, IsCriticalPoint (𝓡 4) f p → 2 ≤ morseIndexB (𝓡 4) f p → 0 < L.cut p
  /-- The solid tori are framed attaching circles of the critical points of index two. -/
  exists_equiv :
    ∃ p : Fin L.numTubes ≃ {q // IsCriticalPoint (𝓡 4) f q ∧ morseIndexB (𝓡 4) f q = 2},
      ∀ i, IsAttachingTube f X (p i) (L.tube i)

/-- The Morse function `f` on the closed four-manifold `M` *has* the attaching link `L`: with one of
its gradient-like fields it gives this link.

See more: zemke-link-cobordisms-functoriality p.97 ; piergallini-bobtcheva-four-dimensional-2 p.24
Convention: the attaching circles depend on the choice of the field; any is admitted for which all of them lie in one level above the handles of index at most one. -/
def HasAttachingLink [CompactSpace M] [T2Space M] (f : M → ℝ) (L : AttachingLink M) : Prop :=
  ∃ X : ∀ x : M, TangentSpace (𝓡 4) x, IsAttachingLinkOf f X L

end Published5.Cerf
