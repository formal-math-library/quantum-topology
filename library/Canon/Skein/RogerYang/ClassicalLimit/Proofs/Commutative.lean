/-
The classical limit of a punctured surface is commutative.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.FurtherTheory.RogerYang.Commutative

/-!
# Commutativity of the classical limit

With the spanning by reduced links the classical limit of a punctured surface with a hyperbolic
structure is commutative over every ring with a unit for each puncture, and the class of a
crossingless link depends on its projected cores alone.

## Main results

* `FurtherTheory.RogerYang.classicalLimit_mul_comm`.
* `FurtherTheory.RogerYang.mk_eq_of_cores_eq`.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang

noncomputable section

universe u

namespace FurtherTheory.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
  {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
  (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
  (hgn : 2 < 2 * g + n) {R : Type*} [CommRing R]
  (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ)

include hU hn hgn in
/-- The classical limit of a punctured surface with a hyperbolic structure is commutative. -/
theorem classicalLimit_mul_comm (a b : ClassicalLimit o R u) : a * b = b * a :=
  let ⟨w, hw⟩ := exists_punctureUnits (range (Subtype.val : U → Sbar))ᶜ
  classicalLimit_mul_comm_of_span o hU hn hgn hw
    (Span.span_reduced_of_isPuncturedSurface o _ 1 w hU) u a b

include hU hn hgn in
/-- Crossingless links with the same projected cores have the same class. -/
theorem mk_eq_of_cores_eq {L L' : Link (range (Subtype.val : U → Sbar))ᶜ} {p q : ℕ}
    {c c' : Fin p → ℝ × ℝ → Sbar × ℝ} {d d' : Fin q → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless c d) (hL' : L'.IsCrossingless c' d')
    (hc : ∀ i s, (c i (s, 0)).1 = (c' i (s, 0)).1) (hd : ∀ i s, (d i (s, 0)).1 = (d' i (s, 0)).1) :
    ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' :=
  let ⟨w, hw⟩ := exists_punctureUnits (range (Subtype.val : U → Sbar))ᶜ
  mk_eq_of_cores_eq_of_span o hU hn hgn hw
    (Span.span_reduced_of_isPuncturedSurface o _ 1 w hU) u hL hL' hc hd

end FurtherTheory.RogerYang
