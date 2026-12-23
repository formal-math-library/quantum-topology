/-
Multicurves on a punctured surface have classes in the classical limit.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneSpan

/-!
# Multicurves and the classical limit of a punctured surface

On a punctured surface of negative Euler characteristic the reduced links span.  So links with
vertical framing over the same loops and arcs have one class in the classical limit, and the
classes of multicurves span it.

## Main results

* `FurtherTheory.RogerYang.forgetsHeights_of_isPuncturedSurface`
* `FurtherTheory.RogerYang.span_multicurve_of_isPuncturedSurface`
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang

noncomputable section

universe u

namespace FurtherTheory.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
  {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
  (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
  (hgn : 2 < 2 * g + n) {R : Type*} [CommRing R] (w : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ)

include hU hn hgn

/-- **Links over the same curves have one class in the classical limit of a punctured surface.** -/
theorem forgetsHeights_of_isPuncturedSurface : ForgetsHeights o R w :=
  let ⟨_, h⟩ := exists_punctureUnits (range (Subtype.val : U → Sbar))ᶜ
  forgetsHeights_of_span o hU hn hgn h (Span.span_reduced_of_isPuncturedSurface o _ 1 _ hU) w

/-- **The classes of multicurves span the classical limit of a punctured surface.** -/
theorem span_multicurve_of_isPuncturedSurface :
    Submodule.span R (range fun γ : Multicurve (range (Subtype.val : U → Sbar))ᶜ =>
      ClassicalLimit.mk o R w γ.link) = ⊤ :=
  (forgetsHeights_of_isPuncturedSurface o hU hn hgn w).span_eq_top (RingHom.id R) (fun _ => rfl)
    (Span.span_reduced_of_isPuncturedSurface o R 1 w hU)

end FurtherTheory.RogerYang
