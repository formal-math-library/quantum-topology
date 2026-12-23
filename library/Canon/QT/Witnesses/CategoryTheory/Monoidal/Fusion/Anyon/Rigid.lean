import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Rigid
import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Rigid.Sanity

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.FusionAnyonRigidSanity

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Anyon.Rigid

/-- Normalised cups and caps of the `ℤ/3` anyon `1` and its antiparticle `2`, of phase `i`,
in the dagger category of `ℤ/3`-graded complex lines (`Vec_{ℤ/3}`).
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (190), §E.2.2, p. 76. -/
def zmod3CupCap : NormalizedCupCap (L (1 : ZMod 3)) (L 2) :=
  ncc (g := (1 : ZMod 3)) (h := 2) (by decide) (by decide) Complex.I conj_I_mul_I

/-- The cup of `zmod3CupCap` is the nonzero scalar `i`. -/
theorem zmod3CupCap_cup : v zmod3CupCap.cup = Complex.I := rfl

/-- The cup of `zmod3CupCap` is nonzero. -/
theorem zmod3CupCap_cup_ne_zero : v zmod3CupCap.cup ≠ 0 := by
  rw [zmod3CupCap_cup]; exact Complex.I_ne_zero

/-- A layer of an oriented planar graph over the `ℤ/3` anyons: the vertex `1 ∈ V^{2}_{2}`
between side edges `1` on the left and on the right.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.4, conditions 1-3. -/
def zmod3Layer : PlanarLayer (C := Ln (ZMod 3)) [L 1, L 2, L 1] [L 1, L 2, L 1] :=
  layer 1

/-- The vertex of `zmod3Layer` is the nonzero scalar `1`. -/
theorem zmod3Layer_vertex : v zmod3Layer.vertex = 1 := rfl

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Anyon.Rigid
