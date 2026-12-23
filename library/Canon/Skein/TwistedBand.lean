/-
Families of embedded annuli and Möbius bands in a manifold.
-/
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Annuli and Möbius bands

To treat thickenings of orientable and of non-orientable surfaces at once, Przytycki allows framed
links with half-integer framings: finite disjoint unions of embedded annuli and Möbius bands.  A
curve on a surface which reverses the orientation of the surface has a Möbius band as its
neighbourhood in the surface, and this band is its framing.

## Main definition

* `Skein.IsTwistedBandFamily I b`: the maps `b i : ℝ × ℝ → M` parametrise pairwise disjoint
  embedded closed bands in the interior of `M`, each of them an annulus or a Möbius band.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The maps `b i : ℝ × ℝ → M`, `i : Fin n`, parametrise `n` pairwise disjoint smoothly embedded
closed bands in the interior of the Hausdorff smooth manifold `M`, each of which is an annulus or
a Möbius band.  The `i`-th band is the image of the strip `ℝ × [-1, 1]`, with the centre line
`ℝ × {0}` going to the core of the band.  The conditions are: each `b i` is smooth; going once
around, that is adding `2π` to the first variable, either gives the same point of the band (an
annulus) or the point with the opposite second coordinate (a Möbius band); the differential of
`b i` is injective at every point of the strip; on the part of the strips with first coordinate
in `[0, 2π)`, which contains one point for each point of the bands, the maps `b i` together are
injective; and every point of every strip is sent to an interior point of `M`.  Since the bands
are compact and `M` is Hausdorff, such injective immersions are embeddings.

The union of the bands, `Skein.bandSet b`, is a framed link in the wide sense of the source; it
is a framed link in the usual sense when all bands are annuli.

See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
Convention: the bands are parametrised over the strip of the pairs `(s, u)` with `|u| ≤ 1`, with `s` read modulo `2π`, are numbered and avoid the boundary of `M`; the framed link is the union of the bands. `M` is a Hausdorff smooth manifold of any dimension, the source's being three. -/
def IsTwistedBandFamily [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
  (∀ i, (∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) ∨
    ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) ∧
  (∀ i s, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, u))) ∧
  Set.InjOn (fun x : Fin n × ℝ × ℝ => b x.1 x.2)
    {x | x.2.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2.2 ∈ Set.Icc (-1 : ℝ) 1} ∧
  ∀ i s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, I.IsInteriorPoint (b i (s, u))

end Skein
