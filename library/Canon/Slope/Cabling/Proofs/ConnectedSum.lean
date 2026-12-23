/-
The slope conjecture for connected sums: proof.
-/
import Canon.Bridge.Proofs.Slope.ConnectedSum
import Canon.Slope.Cabling.Statements

/-!
# The slope conjecture for connected sums: proof

Jones slopes of a connected sum are sums of Jones slopes of the summands, and so are boundary
slopes.
-/

open scoped Manifold

namespace Slope

/-- The slope conjecture passes to connected sums.

Route: Motegi and Takata's Theorem 1.2 with its two lemmas. By the product formula for coloured
Jones polynomials (`Canon.Knot.IsConnectedSum.coloredJones_mul`) a Jones slope of the sum is a sum
of Jones slopes of the summands (`Knot.IsSphereConnectedSum.exists_add_of_mem_jonesSlopes`);
departures: without assuming the degrees quasi-polynomial, cluster points are split by subsequences,
and the lower slopes are split like the upper ones, without the mirror images of their Claim 2.6.
For their Lemma 2.2 (`Knot.IsSphereConnectedSum.add_isBoundarySlope`) a component of each essential
surface, or of its two-sided double, is a connected two-sided surface of the same slope, as in the
convention of the statement; parallel copies of these surfaces are glued along the annulus that
splits the exterior of the sum. Departure: the copies have alternating normals, so the glued surface
needs no double, and injectivity on fundamental groups replaces cutting discs. -/
theorem slope_conjecture_connectedSum_proved
    (K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsSphereConnectedSum K₁ K₂ K)
    (D₁ : Diagram.PD) (o₁ : D₁.Orientation) (hD₁ : D₁.IsDiagramOfSphere o₁ K₁)
    (D₂ : Diagram.PD) (o₂ : D₂.Orientation) (hD₂ : D₂.IsDiagramOfSphere o₂ K₂)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K)
    (h₁ : ∀ x ∈ jonesSlopes D₁ o₁ ∪ lowerJonesSlopes D₁ o₁,
      ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K₁ a b)
    (h₂ : ∀ x ∈ jonesSlopes D₂ o₂ ∪ lowerJonesSlopes D₂ o₂,
      ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K₂ a b) :
    ∀ x ∈ jonesSlopes D o ∪ lowerJonesSlopes D o,
      ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  intro x hx
  obtain ⟨hupper, hlower⟩ := hK.exists_add_of_mem_jonesSlopes hD₁ hD₂ hD
  obtain ⟨y, hy, z, hz, rfl⟩ : ∃ y ∈ jonesSlopes D₁ o₁ ∪ lowerJonesSlopes D₁ o₁,
      ∃ z ∈ jonesSlopes D₂ o₂ ∪ lowerJonesSlopes D₂ o₂, x = y + z := by
    rcases hx with hx | hx
    · obtain ⟨y, hy, z, hz, e⟩ := hupper x hx
      exact ⟨y, Or.inl hy, z, Or.inl hz, e⟩
    · obtain ⟨y, hy, z, hz, e⟩ := hlower x hx
      exact ⟨y, Or.inr hy, z, Or.inr hz, e⟩
  obtain ⟨a₁, b₁, hb₁, rfl, hs₁⟩ := h₁ y hy
  obtain ⟨a₂, b₂, hb₂, rfl, hs₂⟩ := h₂ z hz
  set r : ℚ := a₁ / b₁ + a₂ / b₂ with hr
  refine ⟨r.num, r.den, by exact_mod_cast r.den_nz, ?_, hK.add_isBoundarySlope hb₁ hb₂ hs₁ hs₂⟩
  rw [Int.cast_natCast, ← Rat.cast_def, hr]
  push_cast
  rfl

end Slope
