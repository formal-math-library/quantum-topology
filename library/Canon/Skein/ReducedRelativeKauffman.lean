/-
The reduced relative Kauffman skein module: trivial components removed from every link.
-/
import Canon.Skein.RelativeKauffman

/-!
# The reduced relative Kauffman skein module

Let `M` be an oriented 3-manifold with framed points on its boundary.  In the skein theory of the
Kauffman polynomial a trivial component is removed from a link at the cost of the factor
`(a + a⁻¹) x⁻¹ - 1`, the value of the trivial framed knot.  The reduced relative Kauffman skein
module is the relative Kauffman skein module divided by these relations, one for each relative
framed link: the module of the isotopy classes of relative framed links modulo the Kauffman
skein relation `L₊ + L₋ = x (L₀ + L∞)`, the framing relation `L⁽¹⁾ = a L` and the relation
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L`.

In the relative Kauffman skein module itself only the empty link is tied to the trivial framed
knot.  In `ℝ³` this is enough: a trivial component beside a nonempty link is removed there by
the Kauffman skein relation and the framing relation, and nothing is divided out.  In a region
in several pieces it is not: the relation for a trivial component in a piece that the rest of
the link does not meet is a new one.

For the cylinder `D² × I` nothing is divided out either.  With `2n` directed framed points on its
lateral surface the module is free of rank `(2n - 1)!!`, by the theorem of Birman–Wenzl, Murakami
and Morton–Traczyk, and stacking of tangles makes it the Birman–Murakami–Wenzl algebra.

## Main definitions

* `Skein.ReducedRelKauffmanSkeinModule o N ξ R a x directed`: the reduced relative Kauffman skein
  module, an `R`-module.  By default the framed points have no directions.
* `Skein.ReducedRelKauffmanSkeinModule.mk o N ξ R a x L`: the class of the relative framed link
  `L` in it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ)

/-- The reduced relative Kauffman skein module of the region `N` of the oriented manifold `W`
with the framed points `ξ` on its boundary, over the commutative ring `R` at the units `a` and
`x`: the quotient of the relative Kauffman skein module by the submodule spanned by the elements
`[L ⊔ T₁] - ((a + a⁻¹) x⁻¹ - 1) [L]`, one for each relative framed link `L` and each union
`L ⊔ T₁` of `L` with a trivial framed knot.  It is the module of the isotopy classes of relative
framed links modulo three relations: the Kauffman skein relation `L₊ + L₋ = x (L₀ + L∞)`, the
framing relation `L⁽¹⁾ = a L`, and the relation `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a
trivial component.  If the framed points are `directed`, all links respect their directions, as in
the relative Kauffman skein module.

See more: standard textbooks
Convention: relative Kauffman skein module with skein, framing and free loop relation `L ⊔ O = ((a + a⁻¹)/x - 1) L` for all `L`, as in Kauffman tangle algebras (Goodman–Hauschild 2.6(3)); Przytycki's IX.10 gives the loop value only for `L = ∅`, the same in convex regions; region `N`, any ring with units `a`, `x`.
-/
def ReducedRelKauffmanSkeinModule (directed : Prop := False) : Type _ :=
  RelKauffmanSkeinModule o N ξ R a x directed ⧸
    Submodule.span R {r | ∃ L L' : RelLinkOf I N ξ directed, IsRelTrivialUnion o N ξ L.1 L'.1 ∧
      r = RelKauffmanSkeinModule.mk o N ξ R a x L' -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
          RelKauffmanSkeinModule.mk o N ξ R a x L}
deriving AddCommGroup, Module R

/-- The class `[L]` of the relative framed link `L`, one that respects the directions of the framed
points if they are `directed`, in the reduced relative Kauffman skein module: the image of its class
in the relative Kauffman skein module.

See more: standard textbooks
-/
def ReducedRelKauffmanSkeinModule.mk {directed : Prop} (L : RelLinkOf I N ξ directed) :
    ReducedRelKauffmanSkeinModule o N ξ R a x directed :=
  Submodule.Quotient.mk (RelKauffmanSkeinModule.mk o N ξ R a x L)

end Skein
