/-
Tests for push-offs of links and for the curves parallel to the core of a solid torus.
-/
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Published2.PushOff
import Canon.Published2.SolidTori.Core
import Canon.Published2.TubeLongitude

/-!
# Tests for push-offs

The example is the round circle of `ℝ³`, pushed off to circles of other radii and heights.  Pushing
off to the point `0` changes nothing, pushing off to `1` gives the parallel of the library, and
push-offs to different points are disjoint and isotopic.  The closed curves along a solid torus
agree with the push-offs of a smooth link, and with the core and the longitude of the library.
-/

namespace Published2.PushOff.Sanity

open Metric Topology
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-! ### Links -/

/-- The tube `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)` of the unit circle in the plane
`z = 0` of `ℝ³`. -/
noncomputable def unknotTube : Knot.Tube Knot.unknot where
  toFun _ := Knot.ExpTube.tubeFun
  contMDiff' _ := Knot.ExpTube.contMDiff_tubeFun
  periodic' _ := Knot.ExpTube.tubeFun_add_two_pi
  mfderiv_injective' _ := Knot.ExpTube.mfderiv_tubeFun_injective
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, Knot.ExpTube.tubeFun_injective h⟩
  core' _ := Knot.ExpTube.tubeFun_zero

/-- The unit circle pushed off to the point `log r + i h` of the normal plane is the horizontal
circle of radius `r` at the height `h`. -/
theorem pushOff_unknot {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    pushOff unknotTube (fun _ => ⟨Real.log r, h⟩) 0 t = !₂[r * Real.cos t, r * Real.sin t, h] := by
  show Knot.ExpTube.tubeFun (t, ⟨Real.log r, h⟩) = _
  rw [Knot.ExpTube.tubeFun, Real.exp_log hr]

/-- Pushing off to the point `0` leaves a link in place. -/
theorem pushOff_zero (T : Knot.Tube L) : pushOff T 0 = L :=
  Knot.Link.ext T.core

/-- Pushing off to the point `1` gives the parallels of the components. -/
theorem component_pushOff_one (T : Knot.Tube L) (i : Fin n) :
    (pushOff T 1).component i = T.parallel i :=
  rfl

/-- A component pushed off to a point of the unit circle lies on the boundary torus. -/
theorem pushOff_mem_boundaryTorus (T : Knot.Tube L) {w : Fin n → ℂ} {i : Fin n} (hw : ‖w i‖ = 1)
    (t : ℝ) : pushOff T w i t ∈ T.boundaryTorus i :=
  ⟨(t, w i), ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩

/-- Push-offs to different points have no point in common; in particular a link and its push-off to
points other than `0` are disjoint. -/
theorem disjoint_carrier_pushOff (T : Knot.Tube L) {w w' : Fin n → ℂ} (h : ∀ i, w i ≠ w' i) :
    Disjoint (pushOff T w).carrier (pushOff T w').carrier := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j, t, ht⟩ := Set.mem_iUnion.1 hx'
  obtain ⟨rfl, hw, -⟩ := T.injective ht
  exact h _ hw.symm

/-- All push-offs of a link are isotopic; in particular a link is isotopic to its push-offs. -/
theorem isotopicB_pushOff (T : Knot.Tube L) (w w' : Fin n → ℂ) :
    (pushOff T w).IsotopicB (pushOff T w') := by
  refine ⟨fun u => pushOff T fun i => w i + u * (w' i - w i), fun i => ?_, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun u : ℝ => w i + (u : ℂ) * (w' i - w i) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact (T.contMDiff i).comp (contMDiff_snd.prodMk (h.contMDiff.comp contMDiff_fst))
  · simp
  · simp

/-! ### Closed curves along a solid torus -/

variable {X : Type*} [TopologicalSpace X] (f : C(Circle × closedBall (0 : ℂ) 1, X))

/-- In the solid torus itself the curve at the point `w` is the circle `S¹ × {w}`. -/
theorem parallelCurve_id (w : closedBall (0 : ℂ) 1) :
    Set.range (parallelCurve (.id _) w) = Set.univ ×ˢ {w} := by
  ext p
  simp [parallelCurve, Prod.ext_iff, eq_comm]

/-- The curve at the point `0` runs through the core. -/
theorem range_parallelCurve_zero : Set.range (parallelCurve f 0) = SolidTori.core f :=
  rfl

/-- The curve at the point `1` of a tube of a knot is the longitude of the tube. -/
theorem parallelCurve_one {K : Set X} (h : Knot.IsTube K f) (z : Circle) :
    parallelCurve f 1 z = TubeLongitude.longitude h z :=
  rfl

/-- The curves at different points of an embedded solid torus are disjoint. -/
theorem disjoint_range_parallelCurve (hf : Function.Injective f) {w w' : closedBall (0 : ℂ) 1}
    (h : w ≠ w') : Disjoint (Set.range (parallelCurve f w)) (Set.range (parallelCurve f w')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
  exact h (congrArg Prod.snd (hf hz)).symm

/-- The curves at all points of the disc are homotopic. -/
theorem homotopic_parallelCurve (w w' : closedBall (0 : ℂ) 1) :
    (parallelCurve f w).Homotopic (parallelCurve f w') := by
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨γ⟩ := PathConnectedSpace.joined w w'
  exact ⟨⟨⟨fun p => f (p.2, γ p.1), by fun_prop⟩, fun z => by simp [parallelCurve],
    fun z => by simp [parallelCurve]⟩⟩

/-- The push-offs of a smooth link are curves along the solid tori of the tube. -/
theorem pushOff_eq_parallelCurve (T : Knot.Tube L) (w : Fin n → ℂ) (i : Fin n) (hw : ‖w i‖ ≤ 1)
    (t : ℝ) :
    pushOff T w i t = parallelCurve ⟨fun p => T.solidTorusMap i (p.2, p.1),
      (T.continuous_solidTorusMap i).comp continuous_swap⟩ ⟨w i, mem_closedBall_zero_iff.2 hw⟩
        (Circle.exp t) :=
  (T.solidTorusMap_exp i ⟨w i, mem_closedBall_zero_iff.2 hw⟩ t).symm

end Published2.PushOff.Sanity
