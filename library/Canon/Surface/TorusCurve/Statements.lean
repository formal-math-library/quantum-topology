/-
Statements about loops and simple closed curves on the torus.
-/
import Canon.Surface.TorusCurve

/-!
# Loops and curves on the torus

Every loop is freely homotopic to a linear one, and every essential simple closed curve has a
slope.
-/

namespace Surface

/-- Every loop on the torus is freely homotopic to one of the loops `z ↦ (z ^ p, z ^ q)`, the
`(p, q)`-curves, for integers `p` and `q`.

Catalogue: qt-thm-w-port-exists-homotopic-toruscurve -/
theorem exists_homotopic_torusCurve (γ : C(Circle, Circle × Circle)) :
    ∃ p q : ℤ, γ.Homotopic
      ⟨fun z : Circle => (z ^ p, z ^ q), (continuous_zpow p).prodMk (continuous_zpow q)⟩ := sorry

/-- A simple closed curve on the torus which is not null-homotopic has a slope.

Catalogue: qt-thm-w-port-exists-ofrat-isrepresentedby -/
theorem exists_hasTorusSlope {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C)
    (hess : ¬ IsContractibleCurve C) : ∃ r : OnePoint ℚ, HasTorusSlope C r := sorry

end Surface
