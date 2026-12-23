/-
The Kauffman bracket skein module of an `I`-bundle over a surface: statement.
-/
import Canon.Skein.Module
import Canon.Skein.Framing
import Canon.Manifold.IBundle
import Canon.Surface.SmoothMulticurve

/-!
# The skein module of an `I`-bundle over a surface

Przytycki's theorem: for an oriented three-manifold `M` which is an `I`-bundle over a surface
`F`, the Kauffman bracket skein module of `M` is free, with a basis indexed by the isotopy
classes of links in `F` without trivial components: one framed link for each class.
-/

open scoped Manifold ContDiff

namespace Skein

/-- **Przytycki's theorem on the skein module of an `I`-bundle over a surface**
(Theorem 3.1 of *Fundamentals of Kauffman bracket skein modules*, Theorem IX.7.1 of
*Skein modules*).

Let `F` be a surface and `M` an oriented three-manifold which is a smooth `I`-bundle over `F`,
with projection `p` and zero section `s`.  The product `F × [0, 1]` over an oriented surface
and the twisted `I`-bundle over a non-orientable surface are the two kinds of such `M`: an
`I`-bundle with oriented total space is the product when its base is orientable, and the
twisted bundle when it is not.  For every isotopy class `c` of smooth multicurves of `F`, that
is, of links in `F` without trivial components, the empty link included, choose a framed link
`L c` in `M` which is a framing of the copy `s '' C` in the zero section of some multicurve `C`
of the class `c`.  Such choices exist, and for every one of them, every commutative ring `R`
and every unit `A` of `R`, the classes of the framed links `L c` form a basis of the Kauffman
bracket skein module of `M` over `R`.  In particular this module is free.

Catalogue: qt-thm-kauffman-bracket-skein-module-of-an-i-bundle-over-a-surface
Convention: `M` is an oriented smooth `I`-bundle over the Hausdorff smooth surface `F`, possibly with boundary, with zero section `s`: the source's two kinds of `M`; links of `F` are read in `M` through `s`; a framing of a class frames one of its multicurves; framings are claimed to exist.
First proved or stated (we believe): Przytycki (1999), Fundamentals of Kauffman bracket skein modules; Przytycki (1991), Skein modules of 3-manifolds [case of handlebodies]. -/
theorem skeinModule_iBundle_basis
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) :
    (∃ L : Surface.SmoothMulticurveClass F → FramedLink I M,
        ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) ∧
      ∀ L : Surface.SmoothMulticurveClass F → FramedLink I M,
        (∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) →
        ∃ b : Module.Basis (Surface.SmoothMulticurveClass F) R (SkeinModule o R A),
          ∀ c, b c = SkeinModule.mk o R A (L c) :=
  sorry

end Skein
