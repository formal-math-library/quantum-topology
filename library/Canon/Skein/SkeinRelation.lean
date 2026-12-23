/-
Kauffman bracket skein relations in the free module on framed links.
-/
import Canon.Skein.Module

/-!
# Kauffman bracket skein relations

Let `M` be an oriented 3-manifold, `R` a commutative ring and `A` a unit of `R`.  In the free
`R`-module on the isotopy classes of framed links of `M`, a Kauffman bracket skein relation is
an element of one of two kinds: the skein expression `L₊ - A L₀ - A⁻¹ L∞` of a skein triple, or
the expression `L ⊔ O + (A² + A⁻²) L` of a framed link `L` and its union with a trivial framed
knot.  The skein relations generate the submodule `Skein.skeinSubmodule`, by which the Kauffman
bracket skein module is the quotient.

## Main definitions

* `Skein.IsSkeinRelation o R A x`: the element `x` of the free module is a Kauffman bracket
  skein relation.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The element `x` of the free `R`-module on the isotopy classes of framed links of the oriented
manifold `M` is a **Kauffman bracket skein relation** at the unit `A` of `R`.  There are two
kinds.  Either `x = L₊ - A L₀ - A⁻¹ L∞` for three framed links forming a skein triple
`(L₊, L₀, L∞)`: they coincide outside a coordinate ball, in which they are a crossing and its
two smoothings.  Or `x = L' + (A² + A⁻²) L` for a framed link `L` and a framed link `L'` which
is the union of `L` with a trivial framed knot: a flat annulus in a coordinate ball disjoint
from `L`.  A framed link stands here for the basis element of its isotopy class.

See more: przytycki-skein-modules-handbook p.21
See more: przytycki-fundamentals-kbsm p.4
See more: detcherry-kalfagianni-sikora-small-manifolds p.6
Convention: the manifold is any oriented smooth manifold in Mathlib's sense, with or without boundary, compact or not, and framed links lie in its interior; coordinate balls, hence skein relations, exist only in dimension three. -/
def IsSkeinRelation (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    (x : LinkClass I M →₀ R) : Prop :=
  (∃ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li ∧
    x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lp) 1 -
      (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L0) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1) ∨
  ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
    x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 +
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1

end Skein
