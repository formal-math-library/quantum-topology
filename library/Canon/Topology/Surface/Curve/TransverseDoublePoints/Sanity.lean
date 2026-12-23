import Canon.Lemmas.Surface.PlaneUnitCircle
import Canon.Topology.Surface.Curve.TransverseDoublePoints

/-!
# Tests for curves meeting transversely in double points

The notion is read back in two independent ways (the determinant of the two velocities; the
numbers of preimages under each curve), its consequence stated by the source is proved (common
points are simple points of both curves), and it is evaluated on circles in the plane: two
circles crossing at two points, two tangent circles, two disjoint circles, and a circle run
through twice or four times next to a disjoint circle.
-/

namespace ClosedCurve

open scoped Manifold ContDiff Real

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Characterisation: `α` and `β` intersect transversely in double points exactly when the
velocities of `α` at `s` and of `β` at `t` are linearly independent (their determinant is not
zero) wherever `α s = β t`, and the numbers of preimages of each point of the surface under `α`
and under `β` add up to at most two. -/
theorem intersectTransverselyInDoublePoints_iff_velocityDet (α β : ClosedCurve S) :
    α.IntersectTransverselyInDoublePoints β ↔
      (∀ s t, α s = β t → α.velocityDet β s t ≠ 0) ∧
        ∀ p : S, (α ⁻¹' {p}).encard + (β ⁻¹' {p}).encard ≤ 2 := by
  unfold IntersectTransverselyInDoublePoints
  exact and_congr (forall₃_congr fun s t _ => range_sup_range_eq_top_iff α β s t)
    (forall_congr' fun p => by rw [encard_preimage_sumElim])

/-- The property the source states: every point where the two curves meet is a simple point of
`α` and a simple point of `β`. -/
theorem IntersectTransverselyInDoublePoints.isSimplePoint {α β : ClosedCurve S}
    (h : α.IntersectTransverselyInDoublePoints β) {s t : Circle} (hst : α s = β t) :
    α.IsSimplePoint (α s) ∧ β.IsSimplePoint (α s) := by
  have h2 := ((intersectTransverselyInDoublePoints_iff_velocityDet α β).1 h).2 (α s)
  have key : ∀ a b : ℕ∞, a + b ≤ 2 → b ≠ 0 → a ≤ 1 := fun a b hab hb =>
    (ENat.add_le_add_iff_right ENat.one_ne_top).1
      ((add_le_add_right (Order.one_le_iff_ne_zero.2 hb) a).trans
        (hab.trans_eq one_add_one_eq_two.symm))
  have hα : (α ⁻¹' {α s}).encard ≤ 1 :=
    key _ _ h2 (Set.encard_ne_zero_of_mem (a := t) hst.symm)
  have hβ : (β ⁻¹' {α s}).encard ≤ 1 :=
    key _ _ ((add_comm _ _).trans_le h2) (Set.encard_ne_zero_of_mem (a := s) rfl)
  exact ⟨⟨s, rfl, fun s' hs' => Set.encard_le_one_iff.1 hα s' s hs' rfl⟩,
    ⟨t, hst.symm, fun t' ht' => Set.encard_le_one_iff.1 hβ t' t ht' hst.symm⟩⟩

/-- The notion is symmetric in the two curves. -/
theorem IntersectTransverselyInDoublePoints.symm {α β : ClosedCurve S}
    (h : α.IntersectTransverselyInDoublePoints β) : β.IntersectTransverselyInDoublePoints α := by
  rw [intersectTransverselyInDoublePoints_iff_velocityDet] at h ⊢
  refine ⟨fun t s hts hdet => h.1 s t hts.symm ?_, fun p => by rw [add_comm]; exact h.2 p⟩
  simp only [velocityDet] at hdet ⊢
  linarith

/-- A curve does not intersect itself transversely in double points: at `α 1 = α 1` the two
differentials have the same image, a line at most. -/
theorem not_intersectTransverselyInDoublePoints_self (α : ClosedCurve S) :
    ¬ α.IntersectTransverselyInDoublePoints α := fun h =>
  ((intersectTransverselyInDoublePoints_iff_velocityDet α α).1 h).1 1 1 rfl
    (by simp only [velocityDet]; ring)

end General

/-- Example: the unit circles with centres `0` and `1 + i` in the plane intersect transversely in
double points. They meet at `1` and at `i`; at `1` the first runs upwards and the second to the
right, at `i` the first runs to the left and the second downwards. -/
theorem intersectTransverselyInDoublePoints_unitCircleAt_zero_one_add_I :
    (unitCircleAt 0).IntersectTransverselyInDoublePoints (unitCircleAt (1 + Complex.I)) := by
  rw [intersectTransverselyInDoublePoints_iff_velocityDet]
  refine ⟨fun s t hst => ?_, fun p => ?_⟩
  · rw [velocityDet_unitCircleAt]
    rcases (unitCircleAt_zero_eq_one_add_I_iff s t).1 hst with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
      simp [hs, ht]
  · calc _ ≤ (1 : ℕ∞) + 1 := add_le_add (encard_preimage_unitCircleAt_le 0 p)
          (encard_preimage_unitCircleAt_le _ p)
      _ = 2 := one_add_one_eq_two

/-- The two circles of the example do meet: the point `1` of the plane lies on both, with exactly
one preimage under each, so the example is not vacuous and the bound `2` is attained. -/
theorem encard_preimage_unitCircleAt_zero_one_add_I :
    (Sum.elim (unitCircleAt 0) (unitCircleAt (1 + Complex.I)) ⁻¹' {unitCircleAt 0 1}).encard =
      2 := by
  rw [encard_preimage_sumElim]
  refine le_antisymm ?_ ?_
  · calc _ ≤ (1 : ℕ∞) + 1 := add_le_add (encard_preimage_unitCircleAt_le 0 _)
          (encard_preimage_unitCircleAt_le _ _)
      _ = 2 := one_add_one_eq_two
  · calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ _ := add_le_add
          (Order.one_le_iff_ne_zero.2 (Set.encard_ne_zero_of_mem
            (s := unitCircleAt 0 ⁻¹' {unitCircleAt 0 1}) (a := 1) rfl))
          (Order.one_le_iff_ne_zero.2 (Set.encard_ne_zero_of_mem
            (s := unitCircleAt (1 + Complex.I) ⁻¹' {unitCircleAt 0 1})
            unitCircleAt_zero_one_eq.symm))

/-- Non-example: the unit circles with centres `0` and `2` are tangent at the point `1`, where
both run vertically; they do not intersect transversely in double points, although every point
of the plane has at most two preimages. -/
theorem not_intersectTransverselyInDoublePoints_unitCircleAt_zero_two :
    ¬ (unitCircleAt 0).IntersectTransverselyInDoublePoints (unitCircleAt 2) := fun h => by
  have hπ : ((Circle.exp π : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  refine ((intersectTransverselyInDoublePoints_iff_velocityDet _ _).1 h).1 1 (Circle.exp π)
    ((unitCircleAt_eq_iff _ _ _ _).2 ?_) ?_
  · rw [hπ, Circle.coe_one]; norm_num
  · rw [velocityDet_unitCircleAt, hπ]; simp

/-- Example: the unit circles with centres `0` and `3` do not meet, and they intersect
transversely in double points. -/
theorem intersectTransverselyInDoublePoints_unitCircleAt_zero_three :
    (unitCircleAt 0).IntersectTransverselyInDoublePoints (unitCircleAt 3) := by
  rw [intersectTransverselyInDoublePoints_iff_velocityDet]
  refine ⟨fun s t hst => absurd hst (unitCircleAt_zero_ne_three s t), fun p => ?_⟩
  calc _ ≤ (1 : ℕ∞) + 1 := add_le_add (encard_preimage_unitCircleAt_le 0 p)
        (encard_preimage_unitCircleAt_le _ p)
    _ = 2 := one_add_one_eq_two

/-- The bound is two, counted over the whole surface: the unit circle run through twice and a
disjoint circle intersect transversely in double points, since every point has at most two
preimages. -/
theorem intersectTransverselyInDoublePoints_unitCirclePow_two :
    (unitCirclePow 2).IntersectTransverselyInDoublePoints (unitCircleAt 3) := by
  rw [intersectTransverselyInDoublePoints_iff_velocityDet]
  refine ⟨fun s t hst => absurd hst (unitCirclePow_ne_unitCircleAt_three 2 s t), fun p => ?_⟩
  rcases (unitCircleAt 3 ⁻¹' {p}).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · rw [he, Set.encard_empty, add_zero]
    exact encard_preimage_unitCirclePow_two_le p
  · have h0 : unitCirclePow 2 ⁻¹' {p} = ∅ := Set.eq_empty_of_forall_notMem fun s hs =>
      unitCirclePow_ne_unitCircleAt_three 2 s t ((show unitCirclePow 2 s = p from hs).trans
        (show unitCircleAt 3 t = p from ht).symm)
    rw [h0, Set.encard_empty, zero_add]
    exact (encard_preimage_unitCircleAt_le 3 p).trans one_le_two

/-- Non-example, telling the source's condition (2) from a condition at the common points only:
the unit circle run through four times and a disjoint circle do not intersect transversely in
double points, because the point `1` has more than two preimages; yet the curves do not meet,
so that transversality and every condition at common points hold. -/
theorem not_intersectTransverselyInDoublePoints_unitCirclePow_four :
    ¬ (unitCirclePow 4).IntersectTransverselyInDoublePoints (unitCircleAt 3) ∧
      ∀ s t, unitCirclePow 4 s ≠ unitCircleAt 3 t :=
  ⟨fun h => absurd (((intersectTransverselyInDoublePoints_iff_velocityDet _ _).1 h).2
      (planeEquiv 1)) (not_le.2 (two_lt_encard_preimage_unitCirclePow_four.trans_le le_self_add)),
    unitCirclePow_ne_unitCircleAt_three 4⟩

end ClosedCurve
