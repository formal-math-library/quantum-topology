/-
The empty skein of an oriented 3-manifold.
-/
import Canon.Skein.Module

/-!
# The empty skein

The link with no component is a framed link of every oriented 3-manifold.  Its class in the
Kauffman bracket skein module is the empty skein: the generator of the module for the ball and the
3-sphere, and the identity of the skein algebra of a surface.

## Main definitions

* `Published2.emptySkein o R A`: the empty skein.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The **empty skein** of the oriented manifold `M`: the class of the empty link `∅`, the link
with no component, in the Kauffman bracket skein module of `M` over the commutative ring `R` at
the unit `A`.

See more: przytycki-fundamentals-kbsm p.7
See more: frohman-gelca-lofaro-a-polynomial p.11 -/
def emptySkein (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.SkeinModule o R A :=
  Skein.SkeinModule.mk o R A ∅

end Published2
