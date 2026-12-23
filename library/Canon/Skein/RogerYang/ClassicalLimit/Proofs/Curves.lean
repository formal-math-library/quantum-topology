/-
The classical limit of a punctured surface is the algebra of curves.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.FurtherTheory.RogerYang.Curves

/-!
# The classical limit is the algebra of curves

On a punctured surface with a hyperbolic structure the reduced links span, so the classical limit
of the skein algebra of arcs and links is the algebra of Roger and Yang: it has generalized curves
up to regular isotopy for generators, union for product and the four relations for curves.  The
class of a link goes to its projection.

## Main results

* `FurtherTheory.RogerYang.exists_algEquiv_curveAlgebra_of_isPuncturedSurface`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang

noncomputable section

universe u

namespace FurtherTheory.RogerYang

/-- **The classical limit of a punctured surface is the algebra of curves**, over every ring with a
unit for each puncture; the class of a link goes to its projection. -/
theorem exists_algEquiv_curveAlgebra_of_isPuncturedSurface {Sbar : Type u} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) {R : Type*} [CommRing R]
    (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ) :
    ∃ e : ClassicalLimit o R u ≃ₐ[R] CurveAlgebra o R u,
      ∀ L, e (ClassicalLimit.mk o R u L) = CurveAlgebra.mk o R u L :=
  let ⟨w, hw⟩ := exists_punctureUnits (range (Subtype.val : U → Sbar))ᶜ
  exists_algEquiv_curveAlgebra_of_span o hU hn hgn hw
    (Span.span_reduced_of_isPuncturedSurface o _ 1 w hU) u

end FurtherTheory.RogerYang
