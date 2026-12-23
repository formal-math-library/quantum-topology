/-
Tests for the meridians of the cores of disjoint solid tori.
-/
import Canon.Published2.SurgeryTori.Meridian
import Canon.Published2.SolidTori.Meridian
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Links2.SurgeryTori.Tube

/-!
# Tests for `Published2.SurgeryTori.meridianPath`

The example is the meridian of a solid torus of revolution.  In three-space the meridian of a core
links this core once and no other core, so that it cannot be contracted in the complement of the
link.  In the 3-sphere it represents a meridian of the link in the sense of the library, and it is
the meridian of the solid torus as a map of the circle.
-/

noncomputable section

namespace Published2.SurgeryTori.MeridianSanity

open scoped Manifold
open Metric
open FoamCat.KirbyColour.HandledUnknot

variable {n : ℕ}

/-- The meridian of the solid torus of revolution `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)`
around the unit circle. -/
theorem meridianPath_revolution (hν : IsSolidTori unknotTube.toFun) (s : unitInterval) :
    (meridianPath hν 0 s : EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.exp (Real.cos (2 * Real.pi * s)), 0, Real.sin (2 * Real.pi * s)] := by
  have h : Complex.exp (2 * Real.pi * s * Complex.I) =
      Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
    push_cast
    rfl
  show unknotTube 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) = _
  rw [h, unknotTube_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

/-- The meridian of a core represents the meridian class of the solid tori, as a tube of the link.
-/
theorem class_meridianPath {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ν : Fin n → ℝ × ℂ → M} (hν : IsSolidTori ν)
    (i : Fin n) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (meridianPath hν i)) =
      (tube hν).meridianClass i := by
  have h : meridianPath hν i = (tube hν).torusLoop i 1 0 := by
    ext s
    show ν i _ = ν i _
    simp
  rw [h]
  rfl

/-- In three-space the meridian of a core has linking number `1` with this core if the derivatives
of `ν i` along the core and in the two directions of the meridian disc form a positive basis, and
`-1` otherwise. -/
theorem linking_meridianPath {ν : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hν : IsSolidTori ν)
    (i : Fin n) :
    ((((coreLink hν).componentLinkingHom i _ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (meridianPath hν i)))).toAdd : ℤ) : ℝ) =
      Real.sign (Matrix.det (Matrix.of ![(fderiv ℝ (ν i) (0, 0) (1, 0)).ofLp,
        (fderiv ℝ (ν i) (0, 0) (0, 1)).ofLp, (fderiv ℝ (ν i) (0, 0) (0, Complex.I)).ofLp])) := by
  rw [class_meridianPath]
  refine (Knot.Link.toAdd_componentLinkingHom_meridianClass (tube hν) i).trans ?_
  congr 1
  rw [Matrix.det_fin_three]
  show fderiv ℝ (ν i) (0, 0) (1, 0) 0 * (fderiv ℝ (ν i) (0, 0) (0, 1) 1 *
      fderiv ℝ (ν i) (0, 0) (0, Complex.I) 2 - fderiv ℝ (ν i) (0, 0) (0, 1) 2 *
      fderiv ℝ (ν i) (0, 0) (0, Complex.I) 1) - fderiv ℝ (ν i) (0, 0) (1, 0) 1 *
      (fderiv ℝ (ν i) (0, 0) (0, 1) 0 * fderiv ℝ (ν i) (0, 0) (0, Complex.I) 2 -
      fderiv ℝ (ν i) (0, 0) (0, 1) 2 * fderiv ℝ (ν i) (0, 0) (0, Complex.I) 0) +
      fderiv ℝ (ν i) (0, 0) (1, 0) 2 * (fderiv ℝ (ν i) (0, 0) (0, 1) 0 *
      fderiv ℝ (ν i) (0, 0) (0, Complex.I) 1 - fderiv ℝ (ν i) (0, 0) (0, 1) 1 *
      fderiv ℝ (ν i) (0, 0) (0, Complex.I) 0) = _
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- In three-space the meridian of a core has linking number `0` with the other cores. -/
theorem linking_meridianPath_of_ne {ν : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hν : IsSolidTori ν) {i j : Fin n} (h : i ≠ j) :
    (coreLink hν).componentLinkingHom j _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (meridianPath hν i))) = 1 := by
  rw [class_meridianPath]
  have h1 := Knot.Link.componentLinkingHom_meridianClass_of_ne (tube hν) h
    (Path.refl ((tube hν).basePoint i))
  rwa [Knot.Link.componentLinkingHom_mulEquivOfPath] at h1

/-- In three-space the meridian of a core cannot be contracted in the complement of the link. -/
theorem not_nullhomotopic {ν : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hν : IsSolidTori ν)
    (i : Fin n) : ¬ (meridianPath hν i).Homotopic (Path.refl _) := by
  intro h
  have h1 := Knot.Link.componentLinkingHom_meridianClass_self (tube hν) i
    (Path.refl ((tube hν).basePoint i))
  have h2 : (tube hν).meridianClass i = 1 := by
    rw [← class_meridianPath, Path.Homotopic.Quotient.eq.2 h]
    rfl
  rw [h2, map_one, map_one] at h1
  rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)

/-- In the 3-sphere the meridian of a core represents a meridian of the link, if the parametrization
of the solid tori preserves orientation. -/
theorem isMeridian_meridianPath {ν : Fin n → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : IsSolidTori ν) (ho : (tube hν).PreservesOrientation (Manifold.sphereOrientation 3))
    (i : Fin n) :
    (coreLink hν).IsMeridian i (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (meridianPath hν i))) := by
  refine ⟨tube hν, ho, Path.refl _, ?_⟩
  rw [class_meridianPath]
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _

/-- The meridian of a core is the meridian of the solid torus over the point `1` of the core, read
as a path. -/
theorem meridianPath_apply {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ν : Fin n → ℝ × ℂ → M} (hν : IsSolidTori ν)
    (h : SolidTori.IsDisjointFamily fun i (p : Circle × closedBall (0 : ℂ) 1) =>
      ν i (Complex.arg p.1, p.2)) (i : Fin n) (s : unitInterval) :
    (meridianPath hν i s : M) = SolidTori.meridian h i 1 (Circle.exp (2 * Real.pi * s)) := by
  show ν i _ = ν i _
  simp

end Published2.SurgeryTori.MeridianSanity

end
