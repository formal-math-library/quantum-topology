/-
Kauffman skein related isotopy classes of framed links.
-/
import Canon.Skein.Module

/-!
# Kauffman skein related framed links

Three framed links `L`, `L₀`, `L∞` of an oriented 3-manifold, each taken up to isotopy, are
Kauffman skein related when they can be drawn so that they coincide outside a ball, inside which
`L` is a crossing and `L₀`, `L∞` are its two smoothings.  The relation is one between isotopy
classes, and it is ordered: the orientation of the manifold tells the two smoothings apart.

The definition writes the three pictures out; the framed links of the three classes then form a
skein triple in the sense of `Skein.IsSkeinTriple`, the relation between framed links from which
the Kauffman bracket skein module is built.

## Main definitions

* `Skein.LinkClass.IsSkeinRelated o c c₀ ci`: the isotopy classes `c`, `c₀`, `ci` of framed
  links are Kauffman skein related.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The isotopy classes `c`, `c₀`, `ci` of framed links of the oriented manifold `M` are
**Kauffman skein related**, in this order: they are the classes of three framed links `L`, `L₀`,
`L∞` for which there is a ball `φ '' standardBall` of `M`, identified with the standard ball of
`ℝ³` by a map `φ` which preserves the orientation (`Skein.IsOrientedBall`), such that

* inside the ball `L` is the standard crossing `crossingTangle` of two flat bands, the band
  along the first axis passing over the band along the second, and these two bands are pieces of
  bands of `L` run through lengthwise (`Skein.IsCrossStrip`);
* inside the ball `L₀` is the smoothing `zeroSmoothing` of this crossing, which joins the two
  opposite corners of the crossing that the upper band sweeps out when it is turned
  counterclockwise, and `L∞` is the smoothing `inftySmoothing`, which joins the other two;
* the three links coincide outside the ball.

See more: bullock-characters p.2
See more: przytycki-skein-modules-handbook p.21
See more: marche-santharoubane-asymptotics p.8
Convention: a framed link up to isotopy is an element of `Skein.LinkClass`, and three classes are related when some framed links in them are; any oriented smooth manifold, compact or not, with or without boundary, the links in its interior; related classes exist only in dimension three. -/
def LinkClass.IsSkeinRelated (o : Manifold.Orientation I M) (c c₀ ci : LinkClass I M) : Prop :=
  ∃ (L L₀ Li : FramedLink I M) (φ : EuclideanSpace ℝ (Fin 3) → M),
    Quotient.mk (FramedLink.isotopySetoid I M) L = c ∧
    Quotient.mk (FramedLink.isotopySetoid I M) L₀ = c₀ ∧
    Quotient.mk (FramedLink.isotopySetoid I M) Li = ci ∧
    IsOrientedBall o φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
    (L : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    (L₀ : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    (L : Set M) \ φ '' standardBall = (L₀ : Set M) \ φ '' standardBall ∧
    (L : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall

end Skein
