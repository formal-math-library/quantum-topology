/-
Surgery presentations of a 3-manifold with a framed link in it.
-/
import Canon.WRT.Pair

/-!
# Presentations of a 3-manifold with a framed link

The skein theoretical invariants of a closed oriented 3-manifold `M` with a framed link `Λ` in it
are computed on a diagram of two framed links `L` and `L'` in the 3-sphere: surgery on `L` gives
`M`, and `L'` becomes a link isotopic to `Λ`.  The relation `WRT.IsPairDiagram` says this with the
image of `L'` in place of a link isotopic to it.

## Main definitions

* `Published3.IsPairPresentation D o f c M oM Λ`: the marked framed diagram presents `(M, oM)` with
  the framed link `Λ`.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The framed link diagram `(D, o, f)`, whose components are marked by `c` as surgery components
(`c a = true`) or link components (`c a = false`), presents the oriented 3-manifold `(M, oM)`
together with the framed link `Λ` in it: surgery on the framed link in the 3-sphere that the surgery
components draw gives `(M, oM)`, and the framed link that the link components draw in its
complement has an image in `M` which is isotopic to `Λ` as a framed link.

See more: gilmer-masbaum-skein-surface-times-circle p.6
Convention: the links in the 3-sphere are given by a diagram with an integer, the framing, on each component; their linking matrix may have any signature, as in other surgery formulas (the source's formula asks for signature zero); `M`, a result of surgery, is closed and connected. -/
def IsPairPresentation (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) : Prop :=
  ∃ Λ₀ : Skein.FramedLink I M, Λ₀.IsotopicB Λ ∧ WRT.IsPairDiagram D o f c M oM Λ₀

end Published3
