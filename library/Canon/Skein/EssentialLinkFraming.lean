/-
The framed links `B(F)` of a surface in an `I`-bundle over it.
-/
import Canon.Skein.Framing
import Canon.Manifold.IBundle
import Canon.Surface.SmoothMulticurve

/-!
# The framed links of a surface in an `I`-bundle over it

Let the three-manifold `M` be an `I`-bundle over a surface `F`: the product `F × [0, 1]`, or a
twisted bundle.  The links in `F` without trivial components, taken up to isotopy of `F`, are
the isotopy classes of smooth multicurves of `F`, `Surface.SmoothMulticurveClass F`.  A curve
of `F` is read in `M` through the zero section of the bundle, and there it has no preferred
framing in general; Przytycki's set `B(F)` therefore consists of one framed link of `M` for each
class, a framing of a link of the class, chosen freely and then kept.  These framed links form a
basis of the Kauffman bracket skein module of `M`.

## Main definition

* `Skein.IsEssentialLinkFraming p s L`: the family `L` of framed links of `M`, indexed by the
  isotopy classes of smooth multicurves of `F`, is such a choice for the `I`-bundle `p : M → F`
  with zero section `s`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The family `L` is a **framing of the links of the surface `F`** in the `I`-bundle
`p : M → F` with zero section `s`: the set `B(F)` of framed links on `F` without trivial
components, as a family of framed links of `M` with one member for each isotopy class.

The pair `(p, s)` is a smooth `I`-bundle with zero section over the surface `F`; the surface
need not be orientable and the bundle may be the product `F × [0, 1]` or twisted.  For every
isotopy class `c` of smooth multicurves of `F`, that is, of links in `F` none of whose curves
bounds a disc, the empty link included, the framed link `L c` of `M` is a framing of the copy
`s '' C` in the zero section of some multicurve `C` of the class `c`.  So `L` picks one link of
each class and one framing of it, a union of annuli of `M` around its curves.  Nothing more is
asked of the framings: each may be any framing of the link, and the family is one fixed choice
of them.  For a link with a neighbourhood in `F` made of annuli, these annuli in the zero
section, the blackboard framing, are an admissible choice.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-sikora p.13
See more: przytycki-skein-modules-handbook p.26
Convention: a class is sent to its framed link, so that `B(F)` is the range of the family; links of `F` are smooth, taken up to smooth isotopy of `F`, and are read in `M` through the zero section; the framings are unions of annuli, with any number of twists; no orientation of `M` is used. -/
def IsEssentialLinkFraming (p : M → F) (s : F → M)
    (L : Surface.SmoothMulticurveClass F → FramedLink I M) : Prop :=
  Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s ∧ ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)

end Skein
