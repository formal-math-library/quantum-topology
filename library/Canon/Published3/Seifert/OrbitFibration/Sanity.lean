/-
Tests for the Seifert fibration by the orbits of a circle action.
-/
import Canon.Published3.Seifert.OrbitFibration
import Canon.Published3.Seifert.Presentation.Sanity

/-!
# Tests for `Published3.SeifertPresentation.fibration`

* The fibres in the circle bundle are the circles over the points of the base
  (`fibration_bundle_iff`).
* Link: the `i`-th solid torus is the fibred solid torus of the library with the numbers `b_i` and
  `-β_i` (`fibration_tube_iff`).
* The core of the `i`-th solid torus has multiplicity `|β_i|`: every other fibre in this solid torus
  meets a meridian disc in `|β_i|` points (`ncard_fibration_tube`).
* Example: the three-sphere has such a fibration with fibres of multiplicity 2 and 3
  (`exists_threeSphere_fibration`).
-/

namespace Published3.SeifertPresentation

open Set Topology Manifold3 Metric
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}
  (P : SeifertPresentation o α β) (hβ : ∀ i, β i ≠ 0)

/-- Value. Two points of the circle bundle lie on one fibre when they lie over one point of the
base. -/
theorem fibration_bundle_iff (x y : holedAnnulus n × Circle) :
    (P.fibration hβ).fibres (P.bundle x) (P.bundle y) ↔ x.1 = y.1 := by
  let := P.circleAction
  refine (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨θ, h⟩
    exact (congrArg Prod.fst (P.bundle_injective
      ((P.circleAction_bundle θ y.1 y.2).symm.trans h))).symm
  · refine ⟨x.2 * y.2⁻¹, (P.circleAction_bundle _ y.1 y.2).trans (congrArg P.bundle ?_)⟩
    exact Prod.ext h.symm (inv_mul_cancel_right _ _)

/-- Link. The `i`-th solid torus is the fibred solid torus in which a fibre winds `b_i` times around
the core while it runs `-β_i` times along it. -/
theorem fibration_tube_iff (i : Fin (n + 2)) (x y : closedBall (0 : ℂ) 1 × Circle) :
    (P.fibration hβ).fibres (P.tube i x) (P.tube i y) ↔ fibredSolidTorus (P.b i) (-β i) x y := by
  let := P.circleAction
  exact IsLinearTube.orbitRel_iff ⟨P.isDehnFillingGluing.2.1 i,
    ⟨α i, P.a i, by linarith [P.det_eq_one i]⟩, neg_ne_zero.2 (hβ i),
    fun θ z w => P.circleAction_tube θ i z w⟩ x y

/-- Value. A fibre in the `i`-th solid torus other than the core meets every meridian disc in
`|β_i|` points. -/
theorem ncard_fibration_tube (i : Fin (n + 2)) {x : closedBall (0 : ℂ) 1 × Circle}
    (hx : (x.1 : ℂ) ≠ 0) (w : Circle) :
    {z : closedBall (0 : ℂ) 1 | (P.fibration hβ).fibres (P.tube i (z, w)) (P.tube i x)}.ncard =
      (β i).natAbs := by
  simp only [fibration_tube_iff]
  rw [← Int.natAbs_neg]
  exact ncard_fibredSolidTorus_disc (c := {y | fibredSolidTorus (P.b i) (-β i) y x})
    ⟨α i, P.a i, by linarith [P.det_eq_one i]⟩ (neg_ne_zero.2 (hβ i)) ⟨x, rfl⟩
    (fun h => hx ((Set.ext_iff.1 h x).1 ((fibredSolidTorus _ _).refl x))) w

/-- Example. The three-sphere is fibred over the sphere by the orbits of a circle action, with
fibres of multiplicity 2 and 3. -/
theorem exists_threeSphere_fibration :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (P : SeifertPresentation o ![1, -1] ![2, 3]) (hβ : ∀ i, ![(2 : ℤ), 3] i ≠ 0),
      ∀ w w' : Circle,
        {z : closedBall (0 : ℂ) 1 |
          (P.fibration hβ).fibres (P.tube 0 (z, w)) (P.tube 0 (1, w'))}.ncard = 2 ∧
        {z : closedBall (0 : ℂ) 1 |
          (P.fibration hβ).fibres (P.tube 1 (z, w)) (P.tube 1 (1, w'))}.ncard = 3 := by
  obtain ⟨o, ⟨P⟩⟩ := exists_threeSphere
  have hβ : ∀ i, ![(2 : ℤ), 3] i ≠ 0 := fun i => by fin_cases i <;> norm_num
  exact ⟨o, P, hβ, fun w w' => ⟨P.ncard_fibration_tube hβ 0 one_ne_zero w,
    P.ncard_fibration_tube hβ 1 one_ne_zero w⟩⟩

end Published3.SeifertPresentation
