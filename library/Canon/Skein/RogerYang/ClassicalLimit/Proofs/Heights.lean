/-
The projection onto the classical limit of a punctured surface forgets heights.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.FurtherTheory.RogerYang.Heights
import Canon.Lemmas.FurtherTheory.RogerYang.Projection

/-!
# The projection forgets heights

With the spanning by reduced links, two links with vertical framing over the same curves of a
punctured surface with a hyperbolic structure have the same class in the classical limit, over
every ring with a unit for each puncture.  Crossings may be changed and ends at one puncture may be
put at other heights.  So the map of Roger and Yang onto the classical limit depends on the
projection of a link alone.

## Main results

* `FurtherTheory.RogerYang.mk_eq_of_projection`: the classes.
* `FurtherTheory.RogerYang.projection_mk_eq_of_projection`: the images under the map.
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
  (hgn : 2 < 2 * g + n) {R : Type*} [CommRing R]
  {L L' : Link (range (Subtype.val : U → Sbar))ᶜ} {p q : ℕ}
  {c c' : Fin p → ℝ × ℝ → Sbar × ℝ} {a a' : Fin q → ℝ × ℝ → Sbar × ℝ}
  (h : IsLinkParam (range (Subtype.val : U → Sbar))ᶜ c a) (e : L.1 = bandSystemSet c a)
  (h' : IsLinkParam (range (Subtype.val : U → Sbar))ᶜ c' a') (e' : L'.1 = bandSystemSet c' a')
  (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c' i (s, 0)).1 ∧ (c' i (s, t)).1 = (c' i (s, 0)).1)
  (ha : ∀ i, ∀ p ∈ bandRect, (a i p).1 = (a' i (p.1, 0)).1 ∧ (a' i p).1 = (a' i (p.1, 0)).1)

include hU hn hgn h e h' e' hc ha

/-- **The class forgets heights.**  Two links with vertical framing over the same curves have the
same class. -/
theorem mk_eq_of_projection (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ) :
    ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' :=
  let ⟨w, hw⟩ := exists_punctureUnits (range (Subtype.val : U → Sbar))ᶜ
  mk_eq_of_projection_of_span o hU hn hgn hw
    (Span.span_reduced_of_isPuncturedSurface o _ 1 w hU) u h e h' e' hc ha

/-- **The map onto the classical limit forgets heights.**  Two links with vertical framing over the
same curves have the same image. -/
theorem projection_mk_eq_of_projection {R' : Type*} [CommRing R'] (f : R' →+* R) {s : R'ˣ}
    {u' : ↥(range (Subtype.val : U → Sbar))ᶜ → R'ˣ} {u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ}
    (hs : f s = 1) (hu : ∀ v, f (u' v) = u v) :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L) =
      ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L') := by
  rw [projection_mk, projection_mk]
  exact mk_eq_of_projection o hU hn hgn h e h' e' hc ha u

end FurtherTheory.RogerYang
