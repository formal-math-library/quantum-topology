/-
Tests of `TangleB.IsPureBraidSet`: the trivial braid in any box of unit width and the full twist
of two strands are pure braids; a long knot with a hump, a string that leaves the upper face
tangentially and the half twist are not; a horizontal plane of the box meets a pure braid on `n`
strands in `n` points; the tangent condition does not depend on the parametrisation.
-/
import Canon.Tangle.PureBraidSet
import Canon.Tangle.StringLinkSet.Sanity
import Canon.Lemmas.Tangle.PureBraidSet

namespace TangleB

open Set

/-! ### Examples -/

/-- The trivial braid: in a box of unit width placed anywhere, the vertical segments over `n`
distinct points of the open upper edge form a pure braid on `n` strands. -/
theorem isPureBraidSet_vertical {n : ℕ} (w₀ h₀ h₁ : ℝ) (hh : h₀ < h₁) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hxw : ∀ i, x i ∈ Ioo w₀ (w₀ + 1)) :
    IsPureBraidSet w₀ (w₀ + 1) h₀ h₁ x
      {q | ∃ i, q.1 = x i ∧ q.2.1 = 0 ∧ h₀ ≤ q.2.2 ∧ q.2.2 ≤ h₁} := by
  have hinj : Function.Injective fun i => x i - w₀ := fun i j hij => hx (by simpa using hij)
  have hmem : ∀ i, x i - w₀ ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by linarith [(hxw i).1], by linarith [(hxw i).2]⟩
  refine ⟨isStringLinkSet_vertical w₀ h₀ h₁ hh x hx hxw,
    verticalStrands 1 (h₁ - h₀) one_pos (sub_pos.2 hh) _ hinj hmem, ?_, rfl, ?_, fun i t _ => ?_⟩
  · rw [verticalStrands_width]; ring
  · rw [carrier_verticalStrands, image_add_verticalSegments]
    simp
  · have harc : (verticalStrands 1 (h₁ - h₀) one_pos (sub_pos.2 hh) _ hinj hmem).arc i =
        helixStrand (x i - w₀) 0 (h₁ - h₀) 0 := rfl
    rw [harc, deriv_helixStrand]
    exact neg_ne_zero.2 (sub_pos.2 hh).ne'

/-- The full twist of two strands, which wind once around the axis `x = 1/2`, `y = 0` at
distance `1/4` while they descend, is a pure braid on two strands over the points `1/4` and
`3/4`. -/
theorem isPureBraidSet_fullTwist (h : ℝ) (hh : 0 < h) :
    IsPureBraidSet 0 1 0 h ![1 / 4, 3 / 4]
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (2 * Real.pi * t),
          -(1 / 4) * Real.sin (2 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
          1 / 4 * Real.sin (2 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  have hz : ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 := rfl
  refine ⟨isStringLinkSet_fullTwist h hh, twoHelix h hh (2 * Real.pi) Real.sin_two_pi,
    by rw [twoHelix_width]; norm_num, by rw [twoHelix_height]; ring, ?_, fun i t _ => ?_⟩
  · rw [carrier_twoHelix]
    simp only [hz, add_zero, image_id']
    rfl
  · have harc : (twoHelix h hh (2 * Real.pi) Real.sin_two_pi).arc i =
        helixStrand (1 / 2) (twoHelixRadius i) h (2 * Real.pi) := rfl
    rw [harc, deriv_helixStrand]
    simpa using hh.ne'

/-! ### String links and braids that are not pure braids -/

/-- The long knot with a hump is a string link on one string but not a pure braid: the strand
meets the horizontal plane at two thirds of the height of the box in two points. -/
theorem not_isPureBraidSet_hump (h : ℝ) :
    ¬ IsPureBraidSet 0 1 0 h ![1 / 2]
      ((fun t : ℝ => ((1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  rintro ⟨-, T, -, -, hK, hd⟩
  have hz : ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 := rfl
  simp only [hz, add_zero, image_id'] at hK
  have hs1 : Real.sin (2 * Real.pi * (1 / 12)) = 1 / 2 := by
    rw [show 2 * Real.pi * (1 / 12) = Real.pi / 6 by ring]
    exact Real.sin_pi_div_six
  have hs2 : Real.sin (2 * Real.pi * (7 / 12)) = -(1 / 2) := by
    rw [show 2 * Real.pi * (7 / 12) = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi]
    rw [Real.sin_pi_div_six]
  have hP : (((5 : ℝ) / 8, 0, 2 / 3 * h) : ℝ × ℝ × ℝ) ∈ T.carrier := by
    rw [← hK]
    refine ⟨1 / 12, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [hs1]
    ext <;> simp <;> ring
  have hQ : (((3 : ℝ) / 8, 0, 2 / 3 * h) : ℝ × ℝ × ℝ) ∈ T.carrier := by
    rw [← hK]
    refine ⟨7 / 12, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [hs2]
    ext <;> simp <;> ring
  rw [carrier_eq_iUnion_arc] at hP hQ
  obtain ⟨i, s, hs, hPs⟩ := mem_iUnion.1 hP
  obtain ⟨j, s', hs', hQs⟩ := mem_iUnion.1 hQ
  obtain rfl : i = j := Subsingleton.elim i j
  have hss : s = s' := T.arc_height_injOn i (hd i) hs hs' (by
    show (T.arc i s).2.2 = (T.arc i s').2.2
    rw [hPs, hQs])
  rw [hss, hQs] at hPs
  have := congrArg Prod.fst hPs
  norm_num at this

/-- The string that leaves the point `(1/2, 0, h)` of the upper face in a horizontal direction
and descends from there on is a string link on one string. -/
theorem isStringLinkSet_grazing (h : ℝ) (hh : 0 < h) :
    IsStringLinkSet 0 1 0 h ![1 / 2]
      ((fun t : ℝ => ((1 / 2 + 1 / 4 * Real.sin (Real.pi * t), 0, h * (1 - t ^ 2)) :
        ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  refine ⟨by norm_num, grazingKnot h hh, by rw [grazingKnot_width]; norm_num,
    by rw [grazingKnot_height]; ring, ?_, fun i => ?_⟩
  · rw [carrier_grazingKnot]
    simp only [Prod.mk_zero_zero, add_zero, image_id']
    rfl
  · fin_cases i
    simp [grazingKnot_arc, grazingStrand_zero, grazingStrand_one]

/-- The end points count: that string link is not a pure braid, since its tangent vector at the
upper end point is horizontal, although it is horizontal at no other point. -/
theorem not_isPureBraidSet_grazing (h : ℝ) (hh : 0 < h) :
    ¬ IsPureBraidSet 0 1 0 h ![1 / 2]
      ((fun t : ℝ => ((1 / 2 + 1 / 4 * Real.sin (Real.pi * t), 0, h * (1 - t ^ 2)) :
        ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  rintro ⟨-, T, hw, hT, hK, hd⟩
  simp only [Prod.mk_zero_zero, add_zero, image_id'] at hK
  have hc : T.carrier = (grazingKnot h hh).carrier := by
    rw [carrier_grazingKnot, ← hK]
    rfl
  have h0 := deriv_height_ne_zero_of_carrier_eq (T' := grazingKnot h hh)
    (by rw [hw, grazingKnot_width]; norm_num) (by rw [hT, grazingKnot_height]; ring) hc hd 0 0
    ⟨le_rfl, zero_le_one⟩
  rw [grazingKnot_arc, deriv_grazingStrand] at h0
  simp at h0

/-- The half twist of two strands is a braid whose tangent vector is nowhere horizontal, but it
is not a pure braid: it exchanges the two positions. -/
theorem not_isPureBraidSet_halfTwist (h : ℝ) (hh : 0 < h) (x : Fin 2 → ℝ) :
    ¬ IsPureBraidSet 0 1 0 h x
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (Real.pi * t),
          -(1 / 4) * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
          1 / 4 * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) :=
  fun hK => not_isStringLinkSet_halfTwist h hh x hK.1

/-! ### Horizontal planes, and the choice of the parametrisation -/

/-- Every strand of a pure braid crosses every horizontal plane of the box once: such a plane
meets a pure braid on `n` strands in exactly `n` points. -/
theorem IsPureBraidSet.ncard_level {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsPureBraidSet w₀ w₁ h₀ h₁ x K) {c : ℝ} (hc : c ∈ Icc h₀ h₁) :
    {q | q ∈ K ∧ q.2.2 = c}.ncard = n := by
  obtain ⟨-, T, -, hT, rfl, hd⟩ := hK
  have hset : {q | q ∈ (fun q : ℝ × ℝ × ℝ => q + (w₀, 0, h₀)) '' T.carrier ∧ q.2.2 = c} =
      (fun q : ℝ × ℝ × ℝ => q + (w₀, 0, h₀)) '' {q | q ∈ T.carrier ∧ q.2.2 = c - h₀} := by
    ext q
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨q', hq', rfl⟩, hz⟩
      have hz' : q'.2.2 + h₀ = c := hz
      exact ⟨q', ⟨hq', by linarith⟩, rfl⟩
    · rintro ⟨q', ⟨hq', hz⟩, rfl⟩
      refine ⟨⟨q', hq', rfl⟩, ?_⟩
      show q'.2.2 + h₀ = c
      linarith
  rw [hset, ncard_image_of_injective _ (add_left_injective _)]
  exact T.ncard_carrier_level hd ⟨by linarith [hc.1], by rw [hT]; linarith [hc.2]⟩

/-- The tangent condition does not depend on the parametrisation: a set is a pure braid exactly
when it is a string link and every parametrisation of it by a tangle in the box has a velocity
that is nowhere horizontal. -/
theorem isPureBraidSet_iff_forall {n : ℕ} (w₀ w₁ h₀ h₁ : ℝ) (x : Fin n → ℝ)
    (K : Set (ℝ × ℝ × ℝ)) :
    IsPureBraidSet w₀ w₁ h₀ h₁ x K ↔ IsStringLinkSet w₀ w₁ h₀ h₁ x K ∧
      ∀ T : TangleB n 0, T.width = w₁ - w₀ → T.height = h₁ - h₀ →
        K = (fun q => q + (w₀, 0, h₀)) '' T.carrier →
        ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0 := by
  constructor
  · rintro ⟨hS, T₀, hw₀, hh₀, rfl, hd⟩
    refine ⟨hS, fun T hw hh hT => ?_⟩
    have hc : T₀.carrier = T.carrier := (add_left_injective _).image_injective hT
    exact deriv_height_ne_zero_of_carrier_eq (hw₀.trans hw.symm) (hh₀.trans hh.symm) hc hd
  · rintro ⟨hS, hall⟩
    obtain ⟨-, T, hw, hh, hT, -⟩ := id hS
    exact ⟨hS, T, hw, hh, hT, hall T hw hh hT⟩

end TangleB
