/-
The skein subspace of the complex vector space on framed links.
-/
import Canon.Skein.Module
import Mathlib.Analysis.Complex.Basic

/-!
# The skein subspace of the Kauffman bracket skein relations

Let `M` be an oriented 3-manifold and `t` a nonzero complex number.  In the complex vector space
whose basis is the set of isotopy classes of framed links of `M`, the Kauffman bracket skein
relations are the crossing relations `L× - t L₀ - t⁻¹ L∞` of a crossing and its two smoothings
and the trivial circle relations `(D ⊔ O) + t² D + t⁻² D`.  The skein subspace is the smallest
linear subspace containing them.

The definition writes the two kinds of relations out.  The skein subspace is the submodule of
skein relations `Skein.skeinSubmodule` over the complex numbers at `t`, by which the Kauffman
bracket skein module is the quotient.

## Main definitions

* `Skein.skeinSubspace o t`: the skein subspace `S(M)` at the nonzero complex number `t`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **skein subspace** `S(M)` of the oriented manifold `M` at the nonzero complex number `t`:
the smallest linear subspace, of the complex vector space with basis the isotopy classes of
framed links of `M`, which contains the Kauffman bracket skein relations of both kinds:

* the crossing relations `L× - t L₀ - t⁻¹ L∞`, for framed links `L×`, `L₀`, `L∞` which coincide
  outside an oriented coordinate ball where `L×` is a crossing and `L₀`, `L∞` are its two
  smoothings (`Skein.IsSkeinTriple`);
* the trivial circle relations `(D ⊔ O) + t² D + t⁻² D`, for a framed link `D` and its union
  `D ⊔ O` with a flat annulus `O` in an oriented coordinate ball disjoint from `D`
  (`Skein.IsTrivialUnion`).

A framed link stands here for the basis element of its isotopy class.

See more: frohman-gelca-lofaro-a-polynomial p.7
See more: frohman-gelca-lofaro-a-polynomial p.6
Convention: the nonzero complex number is given as a unit `t` of `ℂ`; the manifold is any oriented smooth manifold in Mathlib's sense, with or without boundary, and framed links lie in its interior; skein relations exist only in dimension three, and in other dimensions the skein subspace is zero. -/
def skeinSubspace (o : Manifold.Orientation I M) (t : ℂˣ) : Submodule ℂ (LinkClass I M →₀ ℂ) :=
  Submodule.span ℂ
    ({x | ∃ L L₀ Li : FramedLink I M, IsSkeinTriple o L L₀ Li ∧
        x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1 -
          (t : ℂ) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L₀) 1 -
          ((t⁻¹ : ℂˣ) : ℂ) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1} ∪
      {x | ∃ D D' : FramedLink I M, IsTrivialUnion o D D' ∧
        x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) D') 1 +
          (t : ℂ) ^ 2 • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) D) 1 +
          ((t⁻¹ : ℂˣ) : ℂ) ^ 2 • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) D) 1})

end Skein
