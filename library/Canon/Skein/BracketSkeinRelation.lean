/-
The Kauffman bracket skein relation of an ordered skein triple.
-/
import Canon.Skein.Module

/-!
# The Kauffman bracket skein relation

Let `M` be an oriented 3-manifold, `R` a commutative ring and `A` a unit of `R`.  In the free
`R`-module on the isotopy classes of framed links of `M`, the Kauffman bracket skein relation of
an ordered skein triple `(L, L₀, L∞)`, a crossing and its two smoothings, is the element
`L - A L₀ - A⁻¹ L∞`.

## Main definitions

* `Skein.IsBracketSkeinRelation o R A x`: the element `x` of the free module is the Kauffman
  bracket skein relation of some skein triple.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The element `x` of the free `R`-module on the isotopy classes of framed links of the oriented
manifold `M` is a **Kauffman bracket skein relation** at the unit `A` of `R`: it is
`L - A L₀ - A⁻¹ L∞` for three framed links forming a skein triple `(L, L₀, L∞)`, in this order.
The three links coincide outside an oriented coordinate ball, in which `L` is a crossing, `L₀`
is its smoothing joining the two corners which the upper strand sweeps out when turned
counterclockwise, and `L∞` is its other smoothing.  A framed link stands here for the basis
element of its isotopy class.

See more: bullock-characters p.2
See more: bullock-characters p.3
See more: przytycki-skein-modules-handbook p.21
Convention: the manifold is any oriented smooth manifold in Mathlib's sense, compact or not, with or without boundary, and framed links lie in its interior; skein triples, hence skein relations, exist only in dimension three. -/
def IsBracketSkeinRelation (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    (x : LinkClass I M →₀ R) : Prop :=
  ∃ L L₀ Li : FramedLink I M, IsSkeinTriple o L L₀ Li ∧
    x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1 -
      (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L₀) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1

end Skein
