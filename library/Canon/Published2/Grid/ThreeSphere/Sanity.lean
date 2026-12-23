/-
Tests for the circles of a grid diagram in the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.Grid.CliffordDiagram
import Canon.Published2.Grid.ThreeSphere
import Canon.Published3.Topology.CliffordTorus.Sanity

/-!
# Tests for the circles of a grid diagram in the three-sphere

* With the white dots as basepoints the circles are a pointed Heegaard diagram of the three-sphere
  of genus one.
* Example: the second circles of the grid of grid number two in coordinates.
-/

namespace Published2.ToroidalGrid.Sanity

open HeegaardFloer Manifold3 Metric

/-- The circles of a grid of grid number `n`, with the white dots as basepoints, are a pointed
Heegaard diagram of genus one of the three-sphere; the circles `α` bound discs in the solid torus
`x₀² + x₁² ≤ x₂² + x₃²` and the circles `β` in the other one. -/
theorem isPointedHeegaardDiagram {n : ℕ} [NeZero n] (G : Grid.Diagram n) :
    IsPointedHeegaardDiagram 1 n
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2}
      (fun j => alphaCircle n (Fin.cast (Nat.add_sub_cancel_left 1 n) j))
      (fun i => betaCircle n (Fin.cast (Nat.add_sub_cancel_left 1 n) i))
      fun m => Published3.cliffordTorusMap (whiteDot G m) := by
  have h (p : AngleTorus) :
      FloerAnalysis.Grid.cliffordInclusion p = Published3.cliffordTorusMap p :=
    Subtype.ext (Published3.CliffordTorusSanity.coe_torusMap p.1 p.2).symm
  have hG := FloerAnalysis.Grid.isPointedHeegaardDiagram_cliffordGrid G (NeZero.ne n)
  unfold FloerAnalysis.Grid.lowerGridCircle FloerAnalysis.Grid.upperGridCircle at hG
  rwa [funext h] at hG

/-- Example. The second circles of the grid of grid number two run in the planes `x₂ = -1/√2`,
`x₃ = 0` and `x₀ = -1/√2`, `x₁ = 0`. -/
theorem circles_two_threeSphere (u : Circle) :
    (alphaCircle 2 1 u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] ∧
      (betaCircle 2 1 u : EuclideanSpace ℝ (Fin 4)) =
        !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := by
  constructor <;> ext k <;> fin_cases k <;>
    simp [alphaCircle, betaCircle, horizontal, vertical, AngleTorus.mk,
      Published3.CliffordTorusSanity.coe_torusMap, Circle.coe_exp]

end Published2.ToroidalGrid.Sanity
