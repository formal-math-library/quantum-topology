/-
The map of skein modules from the boundary torus of a knot complement.
-/
import Canon.Skein.CollarAction
import Canon.Surface.Torus

/-!
# The skein module of a boundary torus and that of the 3-manifold

A 3-manifold with a torus in its boundary, such as the complement of a knot, becomes no larger
when the thickened torus is glued to it along that torus.  So every skein of the thickened torus
gives a skein of the 3-manifold.

## Main definitions

* `Published3.peripheralMap h R A`: this map of skein modules.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] {o : Manifold.Orientation I X} {e : (Circle × Circle) × ℝ → X}

/-- The map `r̂ : K_t(T² × I) → K_t(X)` from the Kauffman bracket skein algebra of the torus to the
skein module of an oriented 3-manifold `X` with a boundary torus, such as the complement of a knot:
the thickened torus is glued to `X` along that boundary torus, and a skein of the thickened torus
becomes a skein of `X`.  Gluing along the boundary makes the skein module of `X` a module over the
skein algebra of the torus (`Skein.collarAction`), and the value at `x` is `x` applied to the class
of the empty link.  For a framed link `L` of the thickened torus it is the class of the framed link
`e(L)`, where the collar `e` embeds the thickened torus next to the boundary of `X`.  The map is
linear over the skein algebra of the torus; its kernel is the peripheral ideal of a knot with the
complement `X`.

See more: frohman-gelca-lofaro-a-polynomial p.9
Convention: `X` has no boundary: its boundary torus is given by an end collar `e`, heights increasing towards it, which for a knot complement takes the circles of the torus to the longitude and the meridian; a commutative ring `R` and a unit `A` stand for `ℂ` and `t`. -/
def peripheralMap (h : Skein.IsCollarOfEnd Surface.torusOrientation o e) (R : Type*) [CommRing R]
    (A : Rˣ) : Skein.SkeinAlgebra Surface.torusOrientation R A →ₗ[R] Skein.SkeinModule o R A :=
  (Skein.collarAction h R A).toLinearMap.flip (Skein.SkeinModule.mk o R A ∅)

end Published3
