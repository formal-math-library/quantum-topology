import Mathlib.Analysis.Complex.Circle

/-!
# The solid torus

The standard solid torus `S¹ × D²`, with `D²` the closed unit disc of `ℂ`, its core circle, its
boundary torus `S¹ × S¹` and the meridian and longitude circles on the boundary.
-/

noncomputable section

namespace Canon

/-- The closed unit disc `D²`, in `ℂ`. -/
abbrev ClosedDisc : Type := ↥(Metric.closedBall (0 : ℂ) 1)

/-- The standard torus `S¹ × S¹`.
-/
abbrev Torus : Type := Circle × Circle

/-- The standard solid torus `S¹ × D²`.

-/
abbrev SolidTorus : Type := Circle × ClosedDisc

namespace SolidTorus

/-- The core circle `S¹ × {0}`, as a map.
-/
def core (z : Circle) : SolidTorus := (z, ⟨0, by simp⟩)

/-- The inclusion of the torus `S¹ × S¹` as the boundary `S¹ × ∂D²` of the solid torus.
-/
def boundaryMap (p : Torus) : SolidTorus :=
  (p.1, ⟨p.2, by simp [Circle.norm_coe]⟩)

/-- The boundary torus `S¹ × ∂D²` as a subset of the solid torus. -/
def boundary : Set SolidTorus := Set.range boundaryMap

/-- The open solid torus `S¹ × (D² ∖ ∂D²)`. -/
def openPart : Set SolidTorus := {p | ‖(p.2 : ℂ)‖ < 1}

/-- The meridian circle `{1} × ∂D²` of the boundary torus, which bounds the meridian disc.

-/
def meridian : Set Torus := {p | p.1 = 1}

/-- The longitude, or parallel, `S¹ × {1}` of the boundary torus given by the product structure;
a framing of a solid torus carries it to a longitude of that torus.

-/
def longitude : Set Torus := {p | p.2 = 1}

lemma boundaryMap_injective : Function.Injective boundaryMap := fun p q h => by
  simp only [boundaryMap, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext h.1 (Subtype.ext h.2)

lemma boundaryMap_notMem_openPart (p : Torus) : boundaryMap p ∉ openPart := by
  simp [openPart, boundaryMap, Circle.norm_coe]

lemma continuous_boundaryMap : Continuous boundaryMap := by
  unfold boundaryMap; fun_prop

end SolidTorus

end Canon
