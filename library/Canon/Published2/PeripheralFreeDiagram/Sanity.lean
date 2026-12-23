/-
Tests for diagrams without peripheral components.
-/
import Canon.Lemmas.Links2.Surface.HalfPlanePeripheral
import Canon.Lemmas.Links2.Surface.ThreePunctures
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Published2.PeripheralFreeDiagram

/-!
# Tests for diagrams without peripheral components

On a compact surface, which has no punctures, every diagram is without peripheral components; on the
open half-plane without the point `(2, 0)`, the circle of radius `1` about this point is not.  On
the open half-plane without three points, a circle round two of them is without peripheral
components.  The property is the same for isotopic diagrams.
-/

namespace Published2.PeripheralFreeDiagramSanity

open Skein Skein.SurfaceDiagram
open scoped Manifold ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The empty diagram has no peripheral component. -/
theorem isPeripheralFree_of_n_eq_zero (w : ThreadedDiagram F) (h : w.n = 0) : IsPeripheralFree w :=
  fun i => (Fin.cast h i).elim0

/-- A compact surface has no punctures. -/
theorem isPeripheralFree_of_compactSpace [CompactSpace F] (w : ThreadedDiagram F) :
    IsPeripheralFree w := by
  rintro i ⟨f, hf, -⟩
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- Isotopic diagrams are without peripheral components at the same time. -/
theorem isPeripheralFree_iff_of_isotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    IsPeripheralFree w ↔ IsPeripheralFree w' := by
  suffices H : ∀ {w w' : ThreadedDiagram F}, w.IsotopicB w' → IsPeripheralFree w' →
      IsPeripheralFree w from ⟨H h.symm, H h⟩
  intro w w' h h' i hi
  obtain ⟨φ, σ, hφ⟩ := h.exists_diffeomorph
  have h1 := hi.image_homeomorph φ.toHomeomorph
  exact h' (σ i) ((hφ i).1 ▸ h1)

/-- On the open half-plane without the point `(2, 0)`, a sphere with two punctures, the circle of
radius `1` about this point is peripheral. -/
theorem not_isPeripheralFree_circle (w : ThreadedDiagram OpenPuncturedPlane.surface) (hn : w.n = 1)
    (h : w.curves.carrier = {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1}) :
    ¬ IsPeripheralFree w := by
  refine fun hw => hw (Fin.cast hn.symm 0) ?_
  rw [w.range_eq_carrier hn, h]
  exact PuncturedHalfPlane.isPeripheralLoop_circle

/-- On the open half-plane without three points, a sphere with four punctures, the circle of radius
`1` about `(2, 0)` goes round two of the points and is not peripheral. -/
theorem exists_isPeripheralFree (k : ℕ) : ∃ w : ThreadedDiagram ThreePunctures.surface,
    w.n = 1 ∧ w.curves.carrier = Subtype.val ⁻¹' Circle.circle 0 ∧ (∀ i, w.colour i = k) ∧
      IsPeripheralFree w := by
  obtain ⟨w, hn, hc, hk⟩ := ThreePunctures.exists_diagram k
  refine ⟨w, hn, hc, hk, fun i hi => ThreePunctures.not_isPeripheralLoop_circle ?_⟩
  rwa [← hc, ← w.range_eq_carrier hn i]

end Published2.PeripheralFreeDiagramSanity
