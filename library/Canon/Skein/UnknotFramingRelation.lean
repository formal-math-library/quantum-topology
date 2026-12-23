/-
The framing relation of the Kauffman bracket skein module.
-/
import Canon.Skein.Module

/-!
# The framing relation

Let `M` be a 3-manifold, `R` a commutative ring and `A` a unit of `R`.  In the free `R`-module
on the isotopy classes of framed links of `M`, the framing relation of a framed link `L` is the
element `L ⊔ O + (A² + A⁻²) L`, where `L ⊔ O` is `L` together with an unknot with framing zero
lying in a ball disjoint from `L`.  No orientation of `M` is needed.

## Main definitions

* `Skein.IsUnknotUnion L L'`: the framed link `L'` is `L` together with a flat annulus in a
  coordinate ball disjoint from `L`.
* `Skein.IsFramingRelation R A x`: the element `x` of the free module is a framing relation.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed link `L'` is the union of the framed link `L` and an unknot with framing zero
unlinked from `L`: there is a coordinate ball of `M`, a smooth map `φ` of `ℝ³` into `M` whose
differential is invertible at every point and which is injective on the standard ball, such that
the image of the standard ball misses `L` and `L'` is the union of `L` and the image of the
standard flat annulus. -/
def IsUnknotUnion (L L' : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
    (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
    Set.InjOn φ standardBall ∧ Disjoint (φ '' standardBall) (L : Set M) ∧
    (L' : Set M) = (L : Set M) ∪ φ '' standardAnnulus

/-- The element `x` of the free `R`-module on the isotopy classes of framed links of the
manifold `M` is a **framing relation** at the unit `A` of `R`: it is `L ⊔ O + (A² + A⁻²) L` for
a framed link `L` and a framed link `L ⊔ O` obtained from `L` by adding an unknot with framing
zero in a coordinate ball disjoint from `L`, a flat annulus of the ball.  A framed link stands
here for the basis element of its isotopy class.

See more: bullock-characters p.3
See more: bullock-characters p.2
See more: przytycki-skein-modules-handbook p.21
Convention: the manifold is any smooth manifold in Mathlib's sense, orientable or not, compact or not, with or without boundary, and framed links lie in its interior; coordinate balls, hence framing relations, exist only in dimension three; every coordinate ball disjoint from `L` gives one. -/
def IsFramingRelation (R : Type*) [CommRing R] (A : Rˣ) (x : LinkClass I M →₀ R) : Prop :=
  ∃ L L' : FramedLink I M, IsUnknotUnion L L' ∧
    x = Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 +
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1

end Skein
