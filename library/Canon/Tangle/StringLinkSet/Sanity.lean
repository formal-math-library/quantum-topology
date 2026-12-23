/-
Tests of `TangleB.IsStringLinkSet`: the trivial string link in any box of unit width, a long
knot, a pure braid, a string run through upwards; the half twist and a box of width two; the
points of a string link on the two faces, which determine the points under it; its box; the
numbering of the strings; translations; and the string links that are parametrised downwards.
-/
import Canon.Tangle.StringLinkSet
import Canon.Tangle.StringLink
import Canon.Lemmas.Tangle.StringLinkSet
import Canon.Lemmas.Tangle.StringProduct

namespace TangleB

open Set

/-! ### Examples -/

/-- The trivial string link: in a box of unit width placed anywhere, the vertical segments over
`n` distinct points of the open upper edge form a string link on `n` strings. -/
theorem isStringLinkSet_vertical {n : ℕ} (w₀ h₀ h₁ : ℝ) (hh : h₀ < h₁) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hxw : ∀ i, x i ∈ Ioo w₀ (w₀ + 1)) :
    IsStringLinkSet w₀ (w₀ + 1) h₀ h₁ x
      {q | ∃ i, q.1 = x i ∧ q.2.1 = 0 ∧ h₀ ≤ q.2.2 ∧ q.2.2 ≤ h₁} := by
  have hinj : Function.Injective fun i => x i - w₀ := fun i j hij => hx (by simpa using hij)
  have hmem : ∀ i, x i - w₀ ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by linarith [(hxw i).1], by linarith [(hxw i).2]⟩
  refine ⟨by ring, verticalStrands 1 (h₁ - h₀) one_pos (sub_pos.2 hh) _ hinj hmem, ?_, rfl, ?_,
    fun i => ?_⟩
  · rw [verticalStrands_width]; ring
  · rw [carrier_verticalStrands, image_add_verticalSegments]
    simp
  · simp [verticalStrands_arc]

/-- A long knot: the strand with a hump in the plane `y = 0`, which runs upwards on a part of
its way, is a string link on one string over the point `1/2`. -/
theorem isStringLinkSet_hump (h : ℝ) (hh : 0 < h) :
    IsStringLinkSet 0 1 0 h ![1 / 2]
      ((fun t : ℝ => ((1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  refine ⟨by norm_num, humpKnot h hh, by rw [humpKnot_width]; norm_num,
    by rw [humpKnot_height]; ring, ?_, fun i => ?_⟩
  · rw [carrier_eq_iUnion_arc]
    simp only [humpKnot_arc, iUnion_const, Prod.mk_zero_zero, add_zero, image_id']
    rfl
  · fin_cases i
    simp [humpKnot_arc, humpStrand_zero, humpStrand_one]

/-- A pure braid: the full twist of two strands, which wind once around the axis `x = 1/2`,
`y = 0` at distance `1/4` while they descend, is a string link on two strings over the points
`1/4` and `3/4`. -/
theorem isStringLinkSet_fullTwist (h : ℝ) (hh : 0 < h) :
    IsStringLinkSet 0 1 0 h ![1 / 4, 3 / 4]
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (2 * Real.pi * t),
          -(1 / 4) * Real.sin (2 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
          1 / 4 * Real.sin (2 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  refine ⟨by norm_num, twoHelix h hh (2 * Real.pi) Real.sin_two_pi,
    by rw [twoHelix_width]; norm_num, by rw [twoHelix_height]; ring, ?_, fun i => ?_⟩
  · rw [carrier_twoHelix]
    simp only [Prod.mk_zero_zero, add_zero, image_id']
    rfl
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num

/-- The orientation is disregarded: the vertical segment over the point `1/2`, run through from
the bottom to the top, is a string link on one string. -/
theorem isStringLinkSet_rising (h : ℝ) (hh : 0 < h) :
    IsStringLinkSet 0 1 0 h ![1 / 2]
      ((fun t : ℝ => ((1 / 2, 0, h * t) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  refine ⟨by norm_num, risingStrand h hh, (sub_zero (1 : ℝ)).symm, (sub_zero h).symm, ?_,
    fun i => ?_⟩
  · have harc : ∀ i, (risingStrand h hh).arc i = fun t : ℝ => ((1 / 2, 0, h * t) : ℝ × ℝ × ℝ) :=
      fun i => funext fun t => risingStrand_arc h hh i t
    rw [carrier_eq_iUnion_arc]
    simp only [harc, iUnion_const, Prod.mk_zero_zero, add_zero, image_id']
  · fin_cases i
    simp [risingStrand_arc, pair_comm]

/-! ### Sets that are not string links -/

/-- The half twist of two strands, which exchanges the two positions, is not a string link,
whatever the points: no interval with this image joins a point of the upper face with the point
below it. -/
theorem not_isStringLinkSet_halfTwist (h : ℝ) (hh : 0 < h) (x : Fin 2 → ℝ) :
    ¬ IsStringLinkSet 0 1 0 h x
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (Real.pi * t),
          -(1 / 4) * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
          1 / 4 * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  rintro ⟨-, T, -, hT, hK, hends⟩
  have hz : ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 := rfl
  simp only [hz, add_zero, image_id', sub_zero] at hK hends hT
  refine not_vertical_ends_of_carrier_eq_halfTwist h hh T ?_ 0 (x 0) (hends 0)
  rw [carrier_twoHelix, ← hK]
  rfl

/-- The box of a string link has unit width: in a box of width two no set is a string link. -/
theorem not_isStringLinkSet_width_two {n : ℕ} (h₀ h₁ : ℝ) (x : Fin n → ℝ)
    (K : Set (ℝ × ℝ × ℝ)) : ¬ IsStringLinkSet 0 2 h₀ h₁ x K := by
  rintro ⟨hw, -⟩
  norm_num at hw

/-! ### The points of a string link on the faces of its box -/

/-- The box of a string link has positive height. -/
theorem IsStringLinkSet.lt {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) : h₀ < h₁ := by
  obtain ⟨-, T, -, hT, -, -⟩ := hK
  have := T.height_pos
  rw [hT] at this
  linarith

/-- A string link meets the upper face of its box exactly in the points `pᵢ`. -/
theorem IsStringLinkSet.setOf_height_eq_top {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) :
    {q | q ∈ K ∧ q.2.2 = h₁} = range fun i => ((x i, 0, h₁) : ℝ × ℝ × ℝ) := by
  have hlt := hK.lt
  obtain ⟨-, T, -, hT, rfl, hends⟩ := hK
  ext q
  simp only [mem_ofPred_eq, mem_image, mem_range]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hz⟩
    have hz' : c.2.2 = T.height := by
      have : c.2.2 + h₀ = h₁ := hz
      rw [hT]; linarith
    obtain ⟨i, hi⟩ := T.exists_eq_arc_end_of_mem_carrier hc (Or.inr hz')
    refine ⟨i, ?_⟩
    have hmem : c + (w₀, 0, h₀) ∈ ({(x i, 0, h₁), (x i, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
      rw [← hends i]
      rcases hi with hi | hi
      · rw [hi]; exact mem_insert _ _
      · rw [hi]; exact mem_insert_of_mem _ rfl
    rcases hmem with hmem | hmem
    · exact hmem.symm
    · have : (c + (w₀, 0, h₀)).2.2 = h₀ := by rw [hmem]
      rw [hz] at this
      exact absurd this hlt.ne'
  · rintro ⟨i, rfl⟩
    refine ⟨?_, rfl⟩
    have hmem : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ∈
        ({T.arc i 0 + (w₀, 0, h₀), T.arc i 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
      rw [hends i]; exact mem_insert _ _
    rcases hmem with hmem | hmem
    · exact ⟨T.arc i 0, T.arc_mem_carrier i (by simp), hmem.symm⟩
    · exact ⟨T.arc i 1, T.arc_mem_carrier i (by simp), hmem.symm⟩

/-- A string link meets the lower face of its box exactly in the points `qᵢ` below the points
`pᵢ`. -/
theorem IsStringLinkSet.setOf_height_eq_bottom {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) :
    {q | q ∈ K ∧ q.2.2 = h₀} = range fun i => ((x i, 0, h₀) : ℝ × ℝ × ℝ) := by
  have hlt := hK.lt
  obtain ⟨-, T, -, hT, rfl, hends⟩ := hK
  ext q
  simp only [mem_ofPred_eq, mem_image, mem_range]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hz⟩
    have hz' : c.2.2 = 0 := by
      have : c.2.2 + h₀ = h₀ := hz
      linarith
    obtain ⟨i, hi⟩ := T.exists_eq_arc_end_of_mem_carrier hc (Or.inl hz')
    refine ⟨i, ?_⟩
    have hmem : c + (w₀, 0, h₀) ∈ ({(x i, 0, h₁), (x i, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
      rw [← hends i]
      rcases hi with hi | hi
      · rw [hi]; exact mem_insert _ _
      · rw [hi]; exact mem_insert_of_mem _ rfl
    rcases hmem with hmem | hmem
    · have : (c + (w₀, 0, h₀)).2.2 = h₁ := by rw [hmem]
      rw [hz] at this
      exact absurd this hlt.ne
    · exact hmem.symm
  · rintro ⟨i, rfl⟩
    refine ⟨?_, rfl⟩
    have hmem : ((x i, 0, h₀) : ℝ × ℝ × ℝ) ∈
        ({T.arc i 0 + (w₀, 0, h₀), T.arc i 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
      rw [hends i]; exact mem_insert_of_mem _ rfl
    rcases hmem with hmem | hmem
    · exact ⟨T.arc i 0, T.arc_mem_carrier i (by simp), hmem.symm⟩
    · exact ⟨T.arc i 1, T.arc_mem_carrier i (by simp), hmem.symm⟩

/-- The set of points under a string link is determined by the string link: two families of
points under one string link in one box have the same points. -/
theorem IsStringLinkSet.range_eq {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x x' : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K)
    (hK' : IsStringLinkSet w₀ w₁ h₀ h₁ x' K) : range x = range x' := by
  have h := hK.setOf_height_eq_top.symm.trans hK'.setOf_height_eq_top
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    have : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ∈ range fun i => ((x' i, 0, h₁) : ℝ × ℝ × ℝ) := by
      rw [← h]; exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨j, congrArg Prod.fst hj⟩
  · rintro ⟨i, rfl⟩
    have : ((x' i, 0, h₁) : ℝ × ℝ × ℝ) ∈ range fun i => ((x i, 0, h₁) : ℝ × ℝ × ℝ) := by
      rw [h]; exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨j, congrArg Prod.fst hj⟩

/-- The points under a string link are pairwise different. -/
theorem IsStringLinkSet.injective {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) : Function.Injective x := by
  obtain ⟨-, T, -, -, -, hends⟩ := hK
  intro i j hij
  have hi : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ∈
      ({T.arc i 0 + (w₀, 0, h₀), T.arc i 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
    rw [hends i]; exact mem_insert _ _
  have hj : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ∈
      ({T.arc j 0 + (w₀, 0, h₀), T.arc j 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
    rw [hends j, hij]; exact mem_insert _ _
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (x i, 0, h₁) = T.arc i s + (w₀, 0, h₀) → (x i, 0, h₁) = T.arc j s' + (w₀, 0, h₀) → i = j :=
    fun s hs s' hs' e e' => (T.arc_injective i j s hs s' hs' (add_right_cancel (e.symm.trans e'))).1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact key 0 (by simp) 0 (by simp) hi hj
  · exact key 0 (by simp) 1 (by simp) hi hj
  · exact key 1 (by simp) 0 (by simp) hi hj
  · exact key 1 (by simp) 1 (by simp) hi hj

/-- The points under a string link lie on the open upper edge of its box. -/
theorem IsStringLinkSet.mem_Ioo {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) (i : Fin n) :
    x i ∈ Ioo w₀ w₁ := by
  obtain ⟨-, T, hw, -, -, hends⟩ := hK
  have hi : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ∈
      ({T.arc i 0 + (w₀, 0, h₀), T.arc i 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) := by
    rw [hends i]; exact mem_insert _ _
  have key : ∀ c ∈ endLines T.width T.height, (x i, 0, h₁) = c + (w₀, 0, h₀) →
      x i ∈ Ioo w₀ w₁ := by
    rintro c ⟨h1, h2, -, -⟩ e
    have hx : x i = c.1 + w₀ := congrArg Prod.fst e
    rw [hw] at h2
    exact ⟨by linarith, by linarith⟩
  rcases hi with hi | hi
  · exact key _ (T.arc_zero_mem i) hi
  · exact key _ (T.arc_one_mem i) hi

/-- A string link lies in its box. -/
theorem IsStringLinkSet.subset_box {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) :
    K ⊆ Icc w₀ w₁ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc h₀ h₁ := by
  obtain ⟨-, T, hw, hT, rfl, -⟩ := hK
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := T.mem_closedBox_of_mem_carrier hc
  rw [hw] at a2
  rw [hT] at c2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

/-! ### The numbering of the strings, translations -/

/-- The strings of a string link are numbered by their points: a string link over the points
`x` is a string link over the same points numbered in another way. -/
theorem IsStringLinkSet.comp_perm {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) (σ : Equiv.Perm (Fin n)) :
    IsStringLinkSet w₀ w₁ h₀ h₁ (x ∘ σ) K := by
  obtain ⟨h1, T, hw, hT, rfl, hends⟩ := hK
  refine ⟨h1, T.permArcs σ, hw, hT, ?_, fun i => hends (σ i)⟩
  congr 1
  rw [carrier_eq_iUnion_arc, carrier_eq_iUnion_arc]
  exact (σ.surjective.iUnion_comp fun i => T.arc i '' Icc (0 : ℝ) 1).symm

/-- A translate of a string link, along the plane `y = 0`, is a string link in the translated
box over the translated points. -/
theorem IsStringLinkSet.translate {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsStringLinkSet w₀ w₁ h₀ h₁ x K) (a b : ℝ) :
    IsStringLinkSet (w₀ + a) (w₁ + a) (h₀ + b) (h₁ + b) (fun i => x i + a)
      ((fun q : ℝ × ℝ × ℝ => q + (a, 0, b)) '' K) := by
  obtain ⟨h1, T, hw, hT, rfl, hends⟩ := hK
  have hv : ((w₀ + a, 0, h₀ + b) : ℝ × ℝ × ℝ) = (w₀, 0, h₀) + (a, 0, b) := by simp
  refine ⟨by linarith, T, by linarith, by linarith, ?_, fun i => ?_⟩
  · rw [image_image, hv]
    simp only [add_assoc]
  · rw [hv, ← add_assoc, ← add_assoc, ← image_pair (fun q : ℝ × ℝ × ℝ => q + (a, 0, b)), hends i,
      image_pair]
    simp

/-! ### String links parametrised downwards -/

/-- In the box with a corner at the origin, the string links over the points `x` are the images
of the parametrised tangles that are string links over `x` in the sense of
`TangleB.IsStringLink`, whose strings all run from the top to the bottom. -/
theorem isStringLinkSet_iff_exists_isStringLink {n : ℕ} (h : ℝ) (x : Fin n → ℝ)
    (K : Set (ℝ × ℝ × ℝ)) :
    IsStringLinkSet 0 1 0 h x K ↔
      ∃ T : TangleB n 0, T.IsStringLink x ∧ T.height = h ∧ T.carrier = K := by
  have hz : ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 := rfl
  constructor
  · rintro ⟨-, T, hw, hT, rfl, hends⟩
    simp only [hz, add_zero, image_id', sub_zero] at hends hw hT ⊢
    obtain ⟨T', hw', hh', hc', he'⟩ := exists_descending_carrier_eq T x
      (fun i => by rw [hends i, hT])
    exact ⟨T', ⟨hw'.trans hw, fun i => by rw [hh']; exact he' i⟩, hh'.trans hT, hc'⟩
  · rintro ⟨T, ⟨hw, he⟩, rfl, rfl⟩
    refine ⟨by norm_num, T, by rw [hw]; norm_num, by ring, ?_, fun i => ?_⟩
    · simp only [hz, add_zero, image_id']
    · rw [(he i).1, (he i).2]
      simp only [hz, add_zero]

end TangleB
