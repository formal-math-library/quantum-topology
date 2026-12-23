/-
Framings of links: the relation between a framed link and the link that it frames.
-/
import Canon.Skein.FramedLink

/-!
# Framings of a link

A framed link is a union of annuli embedded into a manifold.  A central curve of an annulus is a
circle, a core of it, and central curves of the annuli together form an ordinary (unframed) link,
a closed one-dimensional submanifold.  The framed link is then a framing of that link.  An
annulus given as a set has many central curves, one for each way of parametrising it by a strip,
all of them isotopic inside the annulus; the framed link is a framing of each link that they
form.

Many links in a three-manifold come without a preferred framing, for instance curves drawn on a
surface inside it, and a statement about the skein module has to say which framed links are
meant: those framing the given curves, with whatever framing.  The blackboard framing of curves
on a surface, by annuli inside the surface, is one framing among others.  It exists only for
curves along which the surface keeps its orientation: the neighbourhood in the surface of a
curve along which the orientation is reversed is a Möbius band, which is no framed link, and
such a curve is framed by other bands, for instance by that Möbius band with one more half
twist.

## Main definition

* `Skein.FramedLink.IsFramingOf L K`: the framed link `L` is a framing of the link `K`, a subset
  of the manifold.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed link `L` is a **framing of** the link `K`, a subset of `M`: `L` consists of annuli
around the components of `K`, one for each component and with that component as a central curve.
Precisely, the ambient space `M` is a Hausdorff smooth manifold, and `L` is swept out by some
family of pairwise disjoint embedded annuli, parametrised by maps `b i : ℝ × ℝ → M` on the strips
`ℝ × [-1, 1]` with period `1` in the first variable, such that `K` is the union of the images of
the centre lines `ℝ × {0}`.

The first two clauses say that the charts of `M` are smoothly compatible and that `M` is
Hausdorff.  Nothing is framed in a space that is only charted: not in the line with two origins,
which is not Hausdorff, nor in a line with two charts that are not smoothly compatible.  In a
Hausdorff manifold each centre line is an embedded circle, so `K` is a link in the usual sense.

The bands of a framing are annuli, as in the skein module with its integer framings.  A curve on
a surface along which the orientation of the surface is reversed has a Möbius band as its
neighbourhood in the surface; this band is no framed link and no framing of the curve, and the
curve is framed by other bands, such as that band with a half twist added.  Unions of annuli
and Möbius bands, where a Möbius band around a curve counts as a half-integer framing of it,
are another notion, `Skein.IsTwistedBandFamily`; the framings are its families without Möbius
bands.

This is a relation, a function in neither direction.  A link has several framings: for curves on
a surface `F`, read in `F × ℝ`, both the annuli around them in `F` (the blackboard framing) and
the vertical bands over them are framings.  A framed link, a subset of `M`, frames several
links, since an annulus has a central curve for each way of parametrising it by a strip: a flat
round annulus frames more than one of its concentric circles.  Any two links framed by `L` are
isotopic inside `L`.

See more: przytycki-skein-modules-handbook p.8
See more: przytycki-fundamentals-kbsm p.9
Convention: the ambient space is any Hausdorff smooth manifold, of any dimension, with or without boundary (the sources': an oriented 3-manifold). The bands are annuli (integer framings), never Möbius bands. The link framed is the union of centre lines in some strip parametrisation of the annuli. -/
def FramedLink.IsFramingOf (L : FramedLink I M) (K : Set M) : Prop :=
  IsManifold I ∞ M ∧ T2Space M ∧
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
      K = {x | ∃ i s, b i (s, 0) = x}

end Skein
