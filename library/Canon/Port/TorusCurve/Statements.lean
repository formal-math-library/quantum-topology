/-
Simple closed curves on the torus: statement of their classification up to ambient isotopy.
-/
import Canon.Knot.Ambient
import Canon.Skein.Torus
import Canon.Surface.Curve

/-!
# Essential simple closed curves on the torus

The torus is `Circle × Circle`, that is `ℝ² / ℤ²` through `t ↦ exp (2π i t)` in each factor, so
that the linear curve `t ↦ (p t, q t)` becomes `z ↦ (z ^ p, z ^ q)`.
-/

namespace Port

/-- A simple closed curve on the torus that is not null-homotopic is ambient isotopic in the
torus to the curve of slope `(p, q)` for some coprime integers `p` and `q`.

Catalogue: qt-thm-w-port-exists-areambientisotopic-toruscurve -/
theorem exists_ambientIsotopic_torusSlopeCurve (C : Set (Circle × Circle))
    (hC : Surface.IsSimpleClosedCurve C) (hessential : ¬ Surface.IsContractibleCurve C) :
    ∃ (p q : ℤ) (h : IsCoprime p q),
      Knot.AmbientIsotopic C (Set.range (Skein.torusSlopeCurve p q h)) :=
  sorry

end Port
