/-
Tests for the meridional angle near the boundary of a link exterior.
-/
import Canon.Lemmas.Links2.LinkExterior.GreatCircle
import Canon.Manifold3.OpenBook.Sanity
import Canon.Published2.LinkExterior.MeridionalAngle

/-!
# Tests for the meridional angle near the boundary of a link exterior

* Example: the direction of `z₂` on the exterior of the great circle of the 3-sphere.
* Non-examples: a constant map; every map, if the tube of the great circle has a framing `k ≠ 0`.
* Properties: the map turns once around each meridian, and it is constant on the parallels.
* Link: the angle of an open book is the meridional angle near its binding.
* Degenerate case: for the empty link every continuous map qualifies.
-/

namespace Published2.LinkExterior.Sanity

open Knot Knot.OpenBook Knot.SphereTube Metric
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {θ : T.exterior → Circle}

/-- Example.  On the exterior of the untwisted tube of the great circle the direction of `z₂` is the
meridional angle near the boundary. -/
theorem isMeridionalAngle_angle : IsMeridionalAngle (tube 0) (angle 0) :=
  ⟨continuous_angle 0, 2, one_lt_two, fun _ _ _ _ hx _ => eq_norm_mul_angle hx⟩

/-- Property.  The map is the identity on each meridian, so it turns once around it. -/
theorem apply_meridian (h : IsMeridionalAngle T θ) (i : Fin n) (t : ℝ) (u : Circle)
    (hu : T i (t, u) ∈ T.exterior) : θ ⟨T i (t, u), hu⟩ = u := by
  obtain ⟨-, r, hr, h⟩ := h
  have := h ⟨T i (t, u), hu⟩ i t u rfl (by rwa [Circle.norm_coe])
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  exact Subtype.ext this.symm

/-- Property.  The parallels of the components lie on the level `1`. -/
theorem apply_parallel (h : IsMeridionalAngle T θ) (i : Fin n) (t : ℝ)
    (ht : T.parallel i 0 t ∈ T.exterior) : θ ⟨T.parallel i 0 t, ht⟩ = 1 :=
  apply_meridian h i t 1 ht

/-- Non-example.  A constant map is not the meridional angle near the boundary of the exterior of a
link with at least one component. -/
theorem not_isMeridionalAngle_const (i : Fin n) (c : Circle) :
    ¬ IsMeridionalAngle T fun _ => c := fun h => by
  have hu : ∀ u : Circle, T i (0, u) ∈ T.exterior := fun u =>
    T.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge
  have h1 := apply_meridian h i 0 1 (hu 1)
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) :=
    congrArg _ (h1.symm.trans (apply_meridian h i 0 (-1) (hu (-1))))
  norm_num [Circle.coe_neg] at h2

/-- Non-example.  The direction of `z₂`, turned by a positive angle near the great circle, is not
the meridional angle near the boundary, although it is the meridional angle farther away. -/
theorem not_isMeridionalAngle_turnedAngle : ¬ IsMeridionalAngle (tube 0) turnedAngle := fun h => by
  have hu : tube 0 0 (0, (1 : Circle)) ∈ (tube 0).exterior :=
    Tube.apply_mem_exterior_iff _ |>.2 (Circle.norm_coe 1).ge
  have h1 := apply_meridian h 0 0 1 hu
  rw [turnedAngle_eq (i := 0) rfl, apply_meridian isMeridionalAngle_angle 0 0 1 hu, one_mul,
    Circle.norm_coe] at h1
  exact exp_turn_ne_one h1

/-- Non-example.  If the tube of the great circle turns `k ≠ 0` times, no map is the meridional
angle near the boundary, as the great circle bounds a disc in the exterior. -/
theorem eq_zero_of_isMeridionalAngle_tube {k : ℤ} {θ : (tube k).exterior → Circle}
    (h : IsMeridionalAngle (tube k) θ) : k = 0 := by
  refine neg_eq_zero.1 (Circle.zpow_not_factors_through_ball (E := ℂ) (n := -k)
    (fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩) (by fun_prop)
    (fun z => θ (disc k z)) (h.1.comp (continuous_disc k)) fun z => ?_)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have h1 : ((Circle.exp t ^ (-k) : Circle) : ℂ) = Complex.exp (-(k * t * Complex.I)) := by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp]
    push_cast
    ring_nf
  have h2 := tube_eq_disc k t (mem_closedBall_zero_iff.2 (Circle.norm_coe (Circle.exp t)).le)
  rw [← h1] at h2
  rw [← apply_meridian h 0 t (Circle.exp t ^ (-k)) (by rw [h2]; exact (disc k _).2)]
  exact congrArg θ (Subtype.ext h2.symm)

/-- Link.  The angle of an open book is the meridional angle near the boundary of the exterior of
its binding, for some tube. -/
theorem exists_isMeridionalAngle_openBook [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (B : Manifold3.OpenBook o) :
    ∃ (T : Knot.Tube B.binding) (θ : T.exterior → Circle),
      IsMeridionalAngle T θ ∧ ∀ x, (θ x : ℂ) = B.proj x := by
  obtain ⟨h1, -, T, -, h2⟩ := B.isOpenBook
  have hx : ∀ x : T.exterior, (x : M) ∉ ⋃ i, Set.range (B.binding i) := fun x hx => by
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hx
    have := x.2
    rw [← ht, ← T.core i t, T.apply_mem_exterior_iff, norm_zero] at this
    linarith
  have hc : Continuous fun x : T.exterior => B.proj x := continuous_iff_continuousAt.2 fun x =>
    (h1 x (hx x)).1.continuousAt.comp continuousAt_subtype_val
  refine ⟨T, fun x => ⟨B.proj x, mem_sphere_zero_iff_norm.2 (h1 x (hx x)).2.1⟩,
    ⟨hc.subtype_mk _, 2, one_lt_two, fun x i t w hxw _ => ?_⟩, fun _ => rfl⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact hx x (hxw ▸ Set.mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)
  show w = ‖w‖ * B.proj x
  rw [← hxw, h2 i t w hw, mul_div_cancel₀]
  exact_mod_cast norm_ne_zero_iff.2 hw

/-- Degenerate case.  On the exterior of the empty link every continuous map qualifies. -/
theorem isMeridionalAngle_of_isEmpty {L : Knot.Link (𝓡 3) M 0} {T : Knot.Tube L}
    {θ : T.exterior → Circle} (hθ : Continuous θ) : IsMeridionalAngle T θ :=
  ⟨hθ, 2, one_lt_two, fun _ i => i.elim0⟩

end Published2.LinkExterior.Sanity
