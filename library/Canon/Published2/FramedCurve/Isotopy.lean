/-
Isotopy of framed links relative to some of their components.
-/
import Canon.Published2.FramedCurve.Link

/-!
# Isotopy of framed links

Two framed links are isotopic if the first can be deformed into the second through framed links.  In
an isotopy relative to some of the components the curves of these components do not move, but their
framings may.  If this is asked for all components, the isotopy is a deformation of one framing of a
link into another one.

## Main definitions

* `Published2.FramedCurve.IsotopicRel I T S ν ν'`: the framed links `ν` and `ν'` are isotopic
  relative to the components in `S`.
-/

open scoped Manifold ContDiff

namespace Published2.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*}

/-- The framed links `ν` and `ν'` in the manifold `M` are **isotopic relative to the components in**
`S`: there is a smooth family `G u` of framed links with `G 0 = ν` and `G 1 = ν'` in which the curve
of every component in `S` stays the same, while its framing may change.  If `S` is empty, these are
the isotopic framed links.  If `S` consists of all components, `ν` and `ν'` are two equivalent
framings of one link.

See more: le-murakami-universal-vk p.5
See more: cdm-vassiliev-book p.32
Convention: a framed link consists of numbered closed curves of period `T ≠ 0` with vectors along them, as in `IsFramedLinkOn` (for `T = 0` of lines), and a deformation is a smooth family of these with its parameter `u` on the real line; the sources' case is `ℝ³`. -/
def IsotopicRel (T : ℝ) (S : Set ι) (ν ν' : ι → ℝ → TangentBundle I M) : Prop :=
  ∃ G : ℝ → ι → ℝ → TangentBundle I M,
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ ↦ G p.1 i p.2) ∧
    (∀ u, IsFramedLinkOn I T (G u) Set.univ) ∧
    (∀ i ∈ S, ∀ u t, (G u i t).proj = (ν i t).proj) ∧ G 0 = ν ∧ G 1 = ν'

end Published2.FramedCurve
