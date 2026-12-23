/-
Tests for the solid tori of a tube.
-/
import Canon.Published3.Knot.SolidTorusMap
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeClosedCircle

/-!
# Tests for `Published3.solidTorusMap`

* Example: for the standard tube of the great circle of the 3-sphere it is the map
  `(z, w) ↦ (z, w) / √(1 + |w|²)`.
* The solid torus of a component is a closed tubular neighbourhood of it in the sense of
  `Knot.IsTube`, and the solid tori fill the closed tubular neighbourhood of the link.
* The boundary circles go to the parallel and to the meridian of the tube.
-/

namespace Published3

namespace SolidTorusMapSanity

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- Value: the centre of the disc over `e^{it}` goes to the point `L i t` of the component. -/
theorem solidTorusMap_core (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    solidTorusMap T i (Circle.exp t, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = L i t :=
  (T.apply_arg_exp i t 0).trans (T.core i t)

/-- Property of the source: the solid torus is embedded, its core circle `S¹ × {0}` goes onto the
component, and its image is a neighbourhood of the component. -/
theorem isTube_solidTorusMap (T : Knot.Tube L) (i : Fin n) :
    Knot.IsTube (Set.range (L i)) (solidTorusMap T i) := by
  have := L.t2Space
  refine Knot.IsTube.of_isEmbedding
    (((T.continuous_solidTorusMap i).comp continuous_swap).isClosedEmbedding
    ((T.injective_solidTorusMap i).comp Prod.swap_injective)).isEmbedding ?_
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨Complex.arg (z : ℂ), (T.core i _).symm.trans
      (congrArg (fun v : ℂ => T i (Complex.arg (z : ℂ), v)) (show (w : ℂ) = 0 from hw).symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(Circle.exp t, ⟨0, Metric.mem_closedBall_self zero_le_one⟩), rfl,
      solidTorusMap_core T i t⟩

/-- Property: the solid tori of the components fill the closed tubular neighbourhood. -/
theorem iUnion_range_solidTorusMap (T : Knot.Tube L) :
    ⋃ i, Set.range (solidTorusMap T i) = T.closedTube := by
  rw [← T.iUnion_range_solidTorusMap]
  refine Set.iUnion_congr fun i => ?_
  exact (Equiv.prodComm _ _).surjective.range_comp (T.solidTorusMap i)

/-- Property: for a tube that preserves orientation, of a link in the 3-sphere, the solid tori are
positive tubes in the sense of `Knot.IsPositiveTube`. -/
theorem isPositiveTube_solidTorusMap
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) :
    Knot.IsPositiveTube (Set.range (L i)) (solidTorusMap T i) :=
  T.isPositiveTube_closedCircleTube hT i

/-- Value: the circle `S¹ × {1}` on the boundary of the solid torus goes to the parallel. -/
theorem solidTorusMap_exp_one (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    solidTorusMap T i (Knot.torusInclusion (Circle.exp t, 1)) = T.parallel i 0 t :=
  T.apply_arg_exp i t 1

/-- Value: the boundary circle `{1} × S¹` of the disc over `1` goes to the meridian. -/
theorem solidTorusMap_one_exp (T : Knot.Tube L) (i : Fin n) (θ : ℝ) :
    solidTorusMap T i (Knot.torusInclusion (1, Circle.exp θ)) = T.meridian i 0 θ := by
  show T i (Complex.arg ((1 : Circle) : ℂ), (Circle.exp θ : ℂ)) = T i (0, _)
  rw [Circle.coe_one, Complex.arg_one, Circle.coe_exp]

/-- Example: the standard tube of the great circle in the 3-sphere carries the point `(e^{it}, w)`
of the solid torus to `(e^{it}, w) / √(1 + |w|²)`. -/
theorem solidTorusMap_greatCircle (t : ℝ) (w : Metric.closedBall (0 : ℂ) 1) :
    (solidTorusMap (Knot.SphereTube.tube 0) 0 (Circle.exp t, w)).1 =
      (√(1 + ‖(w : ℂ)‖ ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, (w : ℂ).re, (w : ℂ).im] := by
  refine (congrArg Subtype.val ((Knot.SphereTube.tube 0).apply_arg_exp 0 t w)).trans ?_
  show (Knot.SphereTube.rho (t, (w : ℂ)))⁻¹ • _ = _
  rw [Knot.SphereTube.rho, Knot.SphereTube.twist]
  simp

end SolidTorusMapSanity

end Published3
