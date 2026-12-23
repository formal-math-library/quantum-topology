import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Balls
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Inclusion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Pants

/-!
# The large ball as two balls and the pants

The two unit balls and the pants fill the ball of radius four, and their parts of the arch, with
the coupon, make up its graph.

## Main results

* `Canon.SpanningArch.range_incl_union`, `Canon.SpanningArch.image_outerBall`,
  `Canon.SpanningArch.strandsAlong_outerBall`, `Canon.SpanningArch.couponsAlong_outerBall`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (planePoint couponPoint leftCentre rightCentre)
open CollaredDomain (incl val_incl range_incl)

theorem planePoint_zero_zero : planePoint 0 0 = (0 : EuclideanSpace ℝ (Fin 3)) := by
  ext i; fin_cases i <;> simp [planePoint]

theorem carrier_outerBall :
    outerBall.piece.domain.carrier = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4 :=
  congrArg (closedBall · (4 : ℝ)) planePoint_zero_zero

theorem carrier_leftBall :
    leftBall.piece.domain.carrier = closedBall leftCentre 1 := rfl

theorem carrier_rightBall :
    rightBall.piece.domain.carrier = closedBall rightCentre 1 := rfl

theorem carrier_pants : pantsPiece.domain.carrier = RoundPants.region := rfl

/-- The three parts fill the large ball. -/
theorem carrier_eq_union : outerBall.piece.domain.carrier =
    (leftBall.piece.domain.carrier ∪ rightBall.piece.domain.carrier) ∪
      pantsPiece.domain.carrier := by
  rw [carrier_outerBall, carrier_leftBall, carrier_rightBall, carrier_pants]
  ext v
  simp only [mem_union, mem_closedBall, dist_eq_norm, sub_zero]
  rw [RoundPants.mem_region]
  have hl := norm_le_insert' v leftCentre
  have hr := norm_le_insert' v rightCentre
  have := RoundPants.norm_leftCentre
  have := RoundPants.norm_rightCentre
  constructor
  · intro h
    by_cases h1 : ‖v - leftCentre‖ ≤ 1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ‖v - rightCentre‖ ≤ 1
    · exact Or.inl (Or.inr h2)
    exact Or.inr ⟨h, (not_le.1 h1).le, (not_le.1 h2).le⟩
  · rintro ((h | h) | ⟨h, -, -⟩) <;> linarith

theorem left_subset : leftBall.piece.domain.carrier ⊆ outerBall.piece.domain.carrier :=
  carrier_eq_union ▸ subset_union_left.trans subset_union_left

theorem right_subset : rightBall.piece.domain.carrier ⊆ outerBall.piece.domain.carrier :=
  carrier_eq_union ▸ subset_union_right.trans subset_union_left

theorem pants_subset : pantsPiece.domain.carrier ⊆ outerBall.piece.domain.carrier :=
  carrier_eq_union ▸ subset_union_right

/-- The two small balls are apart. -/
theorem disjoint_left_right :
    Disjoint leftBall.piece.domain.carrier rightBall.piece.domain.carrier := by
  rw [carrier_leftBall, carrier_rightBall]
  exact closedBall_disjoint_closedBall (by
    rw [dist_eq_norm]
    linarith [RoundPants.four_le_dist_centres])

theorem not_couponPoint_mem_small {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    couponPoint q ∉ leftBall.piece.domain.carrier ∧
      couponPoint q ∉ rightBall.piece.domain.carrier := by
  obtain ⟨hl, hr, -⟩ := coupon_off_spheres hq
  obtain ⟨-, hl', hr'⟩ := RoundPants.mem_region.1 (RoundPants.couponPoint_mem_region q)
  rw [carrier_leftBall, carrier_rightBall, mem_closedBall, mem_closedBall, dist_eq_norm,
    dist_eq_norm]
  exact ⟨fun h ↦ hl (le_antisymm h hl'), fun h ↦ hr (le_antisymm h hr')⟩

theorem range_incl_union :
    range (incl left_subset) ∪ range (incl right_subset) ∪ range (incl pants_subset) = univ := by
  rw [range_incl, range_incl, range_incl, ← preimage_union, ← preimage_union, ← carrier_eq_union]
  exact eq_univ_of_forall fun z ↦ outerBall.piece.domain.val_mem z

variable (r : ℕ) [r.AtLeastTwo]

theorem left_mem_image {z : leftBall.piece.domain.Space} :
    incl left_subset z ∈ (outerBall.piece.graph r).image ↔
      z ∈ (leftBall.piece.graph r).image :=
  leftBall.piece.incl_mem_image _ r left_subset (Nat.zero_le _)
    fun _ _ hq h ↦ absurd h (not_couponPoint_mem_small hq).1

theorem right_mem_image {z : rightBall.piece.domain.Space} :
    incl right_subset z ∈ (outerBall.piece.graph r).image ↔
      z ∈ (rightBall.piece.graph r).image :=
  rightBall.piece.incl_mem_image _ r right_subset (Nat.zero_le _)
    fun _ _ hq h ↦ absurd h (not_couponPoint_mem_small hq).2

theorem pants_mem_image {z : pantsPiece.domain.Space} :
    incl pants_subset z ∈ (outerBall.piece.graph r).image ↔ z ∈ (pantsPiece.graph r).image :=
  pantsPiece.incl_mem_image _ r pants_subset le_rfl fun h _ _ _ ↦ h

/-- The graph of the large ball consists of the three graphs. -/
theorem image_outerBall : (outerBall.piece.graph r).image =
    incl left_subset '' (leftBall.piece.graph r).image ∪
      incl right_subset '' (rightBall.piece.graph r).image ∪
        incl pants_subset '' (pantsPiece.graph r).image := by
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · rcases range_incl_union.ge (mem_univ w) with (⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩
    · exact Or.inl (Or.inl ⟨z, (left_mem_image r).1 hw, rfl⟩)
    · exact Or.inl (Or.inr ⟨z, (right_mem_image r).1 hw, rfl⟩)
    · exact Or.inr ⟨z, (pants_mem_image r).1 hw, rfl⟩
  · rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    exacts [(left_mem_image r).2 hz, (right_mem_image r).2 hz, (pants_mem_image r).2 hz]

/-- Its strands are those of the three. -/
theorem strandsAlong_outerBall : (outerBall.piece.graph r).strandsAlong (collarModel 2) id univ =
    (leftBall.piece.graph r).strandsAlong (collarModel 2) (incl left_subset) univ ∪
      (rightBall.piece.graph r).strandsAlong (collarModel 2) (incl right_subset) univ ∪
        (pantsPiece.graph r).strandsAlong (collarModel 2) (incl pants_subset) univ := by
  rw [← outerBall.piece.incl_refl, Piece.strandsAlong_incl, Piece.strandsAlong_incl,
    Piece.strandsAlong_incl, Piece.strandsAlong_incl, ← image_union, ← image_union,
    carrier_eq_union]
  rfl

/-- Its coupons are those of the three. -/
theorem couponsAlong_outerBall : (outerBall.piece.graph r).couponsAlong id =
    (leftBall.piece.graph r).couponsAlong (incl left_subset) ∪
      (rightBall.piece.graph r).couponsAlong (incl right_subset) ∪
        (pantsPiece.graph r).couponsAlong (incl pants_subset) := by
  rw [← outerBall.piece.incl_refl, Piece.couponsAlong_incl, Piece.couponsAlong_incl,
    Piece.couponsAlong_incl, Piece.couponsAlong_incl]
  have h1 : IsEmpty (Fin leftBall.piece.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
  have h2 : IsEmpty (Fin rightBall.piece.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
  rw [range_eq_empty (ι := Fin leftBall.piece.numCoupons),
    range_eq_empty (ι := Fin rightBall.piece.numCoupons), empty_union, empty_union]
  rfl

end Canon.SpanningArch

end
