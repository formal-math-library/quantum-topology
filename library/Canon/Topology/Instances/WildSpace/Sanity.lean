import Canon.Topology.Instances.WildSpace
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

open Set Filter Topology HouseWithTwoRooms AlexanderHornedSphere

/-- The point `(3/2, 5/2, 3/2)` of the upper room's support wall lies in the house. Catches a house
without support walls and one whose support wall for the roof tunnel stands in the lower room.
Catalogue: ht-con-house-with-two-rooms. -/
theorem supportWall_mem_houseWithTwoRooms :
    ((3 / 2 : ℝ), (5 / 2 : ℝ), (3 / 2 : ℝ)) ∈ houseWithTwoRooms := by
  norm_num [houseWithTwoRooms, floors, outerWalls, tunnelWalls, supportWalls, lowerRoomHole,
    upperRoomHole]

/-- The point `(3/2, 3/2, 2)` above the roof tunnel is not in the house: the roof is punched open.
Catches a house whose tunnel into the lower room does not break through the roof.
Catalogue: ht-con-house-with-two-rooms. -/
theorem roofHole_not_mem_houseWithTwoRooms :
    ((3 / 2 : ℝ), (3 / 2 : ℝ), (2 : ℝ)) ∉ houseWithTwoRooms := by
  norm_num [houseWithTwoRooms, floors, outerWalls, tunnelWalls, supportWalls, lowerRoomHole,
    upperRoomHole]

/-- The point `(9/2, 3/2, 1)` of the middle floor over the ground tunnel is not in the house: the
tunnel from the ground opens into the upper room. Catches a middle floor with only one hole.
Catalogue: ht-con-house-with-two-rooms. -/
theorem middleHole_not_mem_houseWithTwoRooms :
    ((9 / 2 : ℝ), (3 / 2 : ℝ), (1 : ℝ)) ∉ houseWithTwoRooms := by
  norm_num [houseWithTwoRooms, floors, outerWalls, tunnelWalls, supportWalls, lowerRoomHole,
    upperRoomHole]

/-- The house with two rooms is compact (a finite 2-complex in `ℝ³`). Catches holes punched as
closed squares, which leave the tunnel walls' ends unattached and the house not closed.
Catalogue: ht-con-house-with-two-rooms. -/
theorem isCompact_houseWithTwoRooms : IsCompact houseWithTwoRooms := by
  have hK : IsCompact (Icc (0 : ℝ) 6 ×ˢ Icc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 2) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hK.of_isClosed_subset ?_ ?_
  · simp only [houseWithTwoRooms, floors, outerWalls, tunnelWalls, supportWalls, lowerRoomHole,
      upperRoomHole]
    repeat' first
      | apply IsClosed.union
      | apply IsClosed.sdiff
      | apply IsClosed.prod
      | apply IsOpen.union
      | apply IsOpen.prod
      | exact isClosed_Icc
      | exact isClosed_singleton
      | exact (Set.toFinite _).isClosed
      | exact isOpen_Ioo
      | exact isOpen_univ
  · rintro ⟨x, y, z⟩ h
    simp only [houseWithTwoRooms, floors, outerWalls, tunnelWalls, supportWalls, mem_union,
      Set.mem_sdiff, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff] at h ⊢
    casesm* _ ∨ _, _ ∧ _ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem horns_subset_handle : horns ⊆ handle := by
  rintro ⟨x, y, z⟩ h
  simp only [horns, handle, mem_union, mem_prod, mem_Icc] at h ⊢
  casesm* _ ∨ _, _ ∧ _ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_hornedBall_of_mem {p : ℝ × ℝ × ℝ} (h : p ∈ baseBall ∨ p ∈ horns) :
    p ∈ hornedBall := by
  refine mem_iInter.2 fun n => ?_
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (mem_iUnion₂.2 ⟨[], rfl, p, horns_subset_handle h, rfl⟩)
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨[], hn, p, h, rfl⟩))

theorem stage_one_subset :
    stage 1 ⊆ baseBall ∪ horns ∪ step false '' handle ∪ step true '' handle := by
  intro p hp
  simp only [stage, mem_union, mem_iUnion, exists_prop] at hp
  rcases hp with (hp | ⟨w, hw, hp⟩) | ⟨w, hw, hp⟩
  · exact Or.inl (Or.inl (Or.inl hp))
  · rcases w with _ | ⟨b, w⟩
    · obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inl (Or.inl (Or.inr hq))
    · simp only [List.length_cons] at hw
      omega
  · rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
    · simp only [List.length_nil] at hw
      omega
    · obtain ⟨q, hq, rfl⟩ := hp
      cases b
      · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
      · exact Or.inr ⟨q, hq, rfl⟩
    · simp only [List.length_cons] at hw
      omega

theorem step_image_handle (b : Bool) :
    step b '' handle ⊆ Icc (-5 / 8) (5 / 8) ×ˢ Icc (-1 / 8) (1 / 8) ×ˢ Icc (-1 / 8) (1 / 8) := by
  rintro _ ⟨⟨x, y, z⟩, h, rfl⟩
  simp only [handle, mem_prod, mem_Icc] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  cases b <;> simp only [step, mem_prod, mem_Icc] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem step_false_image_handle :
    step false '' handle ⊆ Icc (3 / 8) (5 / 8) ×ˢ univ := by
  rintro _ ⟨⟨x, y, z⟩, h, rfl⟩
  simp only [handle, mem_prod, mem_Icc] at h
  simp only [step, mem_prod, mem_Icc, mem_univ, and_true]
  constructor <;> linarith [h.2.1.1, h.2.1.2]

theorem step_true_image_handle :
    step true '' handle ⊆ Icc (-5 / 8) (-3 / 8) ×ˢ univ := by
  rintro _ ⟨⟨x, y, z⟩, h, rfl⟩
  simp only [handle, mem_prod, mem_Icc] at h
  simp only [step, mem_prod, mem_Icc, mem_univ, and_true]
  constructor <;> linarith [h.2.1.1, h.2.1.2]

theorem mem_frontier_of_ray {s t : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (v : ℝ × ℝ × ℝ)
    (hp : p ∈ s) (hst : s ⊆ t)
    (hv : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
      (p.1 + δ * v.1, p.2.1 + δ * v.2.1, p.2.2 + δ * v.2.2) ∉ t) :
    p ∈ frontier s := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp, ?_⟩
  have hc : Continuous fun δ : ℝ => (p.1 + δ * v.1, p.2.1 + δ * v.2.1, p.2.2 + δ * v.2.2) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))
  have h0 : Tendsto (fun δ : ℝ => (p.1 + δ * v.1, p.2.1 + δ * v.2.1, p.2.2 + δ * v.2.2))
      (𝓝 0) (𝓝 p) := by
    convert hc.tendsto 0 using 2
    simp only [zero_mul, add_zero]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (h0.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)] with δ hδ
  exact fun h => hv δ hδ.1 hδ.2 (hst h)

/-- The centre `(0,0,0)` of the handle of `X₀` is not in the horned ball: the short handle is
(partly) deleted at the first stage. Catches a ball that keeps the whole handle (`B = X₀`, a solid
torus) and grown horns that fill the handle.
Catalogue: ht-con-alexander-horned-sphere. -/
theorem zero_not_mem_hornedBall : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ hornedBall := by
  intro h
  have h1 := stage_one_subset (mem_iInter.1 h 1)
  rcases h1 with ((h1 | h1) | h1) | h1
  · norm_num [baseBall] at h1
  · norm_num [horns] at h1
  · have := step_false_image_handle h1
    norm_num at this
  · have := step_true_image_handle h1
    norm_num at this

/-- The fixed point `(-256/511, -4/511, -32/511)` of `step true`, the point of the Cantor set of
wild points along the word `true, true, …`, lies in the horned ball. Catches a construction that
never subdivides the gap of the second horn (both steps into the same gap).
Catalogue: ht-con-alexander-horned-sphere. -/
theorem fixedPoint_mem_hornedBall :
    ((-256 / 511 : ℝ), (-4 / 511 : ℝ), (-32 / 511 : ℝ)) ∈ hornedBall := by
  set c : ℝ × ℝ × ℝ := ((-256 / 511 : ℝ), (-4 / 511 : ℝ), (-32 / 511 : ℝ)) with hc
  have hfix : ∀ n : ℕ, wordMap (List.replicate n true) c = c := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show step true (wordMap (List.replicate n true) c) = c
      rw [ih, hc]
      simp only [step, Prod.mk.injEq]
      norm_num
  refine mem_iInter.2 fun n => Or.inr (mem_iUnion₂.2 ⟨List.replicate n true, by simp, c, ?_, hfix n⟩)
  rw [hc]
  norm_num [handle]

/-- The point `(-1, 9/10, 9/10)` of the end face of the first horn of `X₀`, away from where the
next horn is attached, lies on the horned sphere. Catches a ball that keeps the whole handle (the
point is then interior) and horns attached along the whole end face.
Catalogue: ht-con-alexander-horned-sphere. -/
theorem hornEnd_mem_alexanderHornedSphere :
    ((-1 : ℝ), (9 / 10 : ℝ), (9 / 10 : ℝ)) ∈ alexanderHornedSphere := by
  refine mem_frontier_of_ray ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    (mem_hornedBall_of_mem (Or.inl (by norm_num [baseBall]))) (iInter_subset _ 1) ?_
  intro δ h0 h1 h
  simp only [mul_one, mul_zero, add_zero] at h
  rcases stage_one_subset h with ((h | h) | h) | h
  · simp only [baseBall, mem_union, mem_prod, mem_Icc] at h
    casesm* _ ∨ _, _ ∧ _ <;> linarith
  · simp only [horns, mem_union, mem_prod, mem_Icc] at h
    casesm* _ ∨ _, _ ∧ _ <;> linarith
  · have := (step_image_handle false h).2.2
    norm_num at this
  · have := (step_image_handle true h).2.2
    norm_num at this

/-- The point `(-1/2, 1/8, 1/2)` on the outer face `y = 1/8` of the second grown horn (the C in
the slab `|y| ≤ 1/8`) lies on the horned sphere. Catches a second horn not lying in the plane
`y = 0` through the hole of the first (the unlinked configuration).
Catalogue: ht-con-alexander-horned-sphere. -/
theorem hornFace_mem_alexanderHornedSphere :
    ((-1 / 2 : ℝ), (1 / 8 : ℝ), (1 / 2 : ℝ)) ∈ alexanderHornedSphere := by
  refine mem_frontier_of_ray ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    (mem_hornedBall_of_mem (Or.inr (by norm_num [horns]))) (iInter_subset _ 1) ?_
  intro δ h0 h1 h
  simp only [mul_one, mul_zero, add_zero] at h
  rcases stage_one_subset h with ((h | h) | h) | h
  · simp only [baseBall, mem_union, mem_prod, mem_Icc] at h
    casesm* _ ∨ _, _ ∧ _ <;> linarith
  · simp only [horns, mem_union, mem_prod, mem_Icc] at h
    casesm* _ ∨ _, _ ∧ _ <;> linarith
  · have := (step_image_handle false h).2.2
    norm_num at this
  · have := (step_image_handle true h).2.2
    norm_num at this
