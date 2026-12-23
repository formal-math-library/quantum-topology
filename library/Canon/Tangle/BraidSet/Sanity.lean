/-
Tests of `TangleB.IsBraidSet`: the trivial braid in any box of unit width; a braid for every
permutation of given points; the half twist and three half twists of two strands; the full twist;
a long knot with a hump, a string that leaves the upper face tangentially and a box of width two;
the points under a braid and its permutation, which the braid determines; the horizontal planes;
the pure braids and the string links among the braids; and the numbering of the strands.
-/
import Canon.Tangle.BraidSet
import Canon.Tangle.PureBraidSet.Sanity
import Canon.Lemmas.Tangle.BraidSet
import Canon.Lemmas.Tangle.StringProduct

namespace TangleB

open Set

/-! ### Examples -/

/-- The trivial braid: in a box of unit width placed anywhere, the vertical segments over `n`
distinct points of the open upper edge form a braid on `n` strands with the identity
permutation. -/
theorem isBraidSet_vertical {n : ℕ} (w₀ h₀ h₁ : ℝ) (hh : h₀ < h₁) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hxw : ∀ i, x i ∈ Ioo w₀ (w₀ + 1)) :
    IsBraidSet w₀ (w₀ + 1) h₀ h₁ x 1
      {q | ∃ i, q.1 = x i ∧ q.2.1 = 0 ∧ h₀ ≤ q.2.2 ∧ q.2.2 ≤ h₁} := by
  have hinj : Function.Injective fun i => x i - w₀ := fun i j hij => hx (by simpa using hij)
  have hmem : ∀ i, x i - w₀ ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by linarith [(hxw i).1], by linarith [(hxw i).2]⟩
  refine ⟨by ring, verticalStrands 1 (h₁ - h₀) one_pos (sub_pos.2 hh) _ hinj hmem, ?_, rfl, ?_,
    fun i => ?_, fun i t _ => ?_⟩
  · rw [verticalStrands_width]; ring
  · rw [carrier_verticalStrands, image_add_verticalSegments]
    simp
  · simp [verticalStrands_arc]
  · have harc : (verticalStrands 1 (h₁ - h₀) one_pos (sub_pos.2 hh) _ hinj hmem).arc i =
        helixStrand (x i - w₀) 0 (h₁ - h₀) 0 := rfl
    rw [harc, deriv_helixStrand]
    exact neg_ne_zero.2 (sub_pos.2 hh).ne'

/-- Every permutation is the permutation of a braid: for distinct points `x i` of the open unit
interval and a permutation `σ`, the strands that run at constant speed from `(x i, 0, h)` to
`(x (σ i), 0, 0)`, the `i`-th one swinging out of the plane `y = 0` by `x i sin (π t)`, form a
braid with permutation `σ`. -/
theorem isBraidSet_swing {n : ℕ} (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hx01 : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    IsBraidSet 0 1 0 h x σ
      (⋃ i, (fun t : ℝ => (((1 - t) * x i + t * x (σ i), x i * Real.sin (Real.pi * t),
        h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  refine ⟨by norm_num, swingBraid h hh x hx hx01 σ, by rw [swingBraid_width]; norm_num,
    by rw [swingBraid_height]; ring, ?_, fun i => ?_, fun i t _ => ?_⟩
  · rw [carrier_swingBraid]
    simp only [Prod.mk_zero_zero, add_zero, image_id']
    rfl
  · rw [swingBraid_arc, swingStrand_zero, swingStrand_one]
    simp
  · rw [swingBraid_arc, deriv_swingStrand]
    exact neg_ne_zero.2 hh.ne'

/-- The half twist of two strands, which exchange their positions while they descend, is a braid
on two strands over the points `1/4` and `3/4` whose permutation is the transposition. -/
theorem isBraidSet_halfTwist (h : ℝ) (hh : 0 < h) :
    IsBraidSet 0 1 0 h ![1 / 4, 3 / 4] (Equiv.swap 0 1)
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (Real.pi * t),
          -(1 / 4) * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
          1 / 4 * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  refine ⟨by norm_num, twoHelix h hh Real.pi Real.sin_pi, by rw [twoHelix_width]; norm_num,
    by rw [twoHelix_height]; ring, ?_, fun i => ?_, fun i t _ => ?_⟩
  · rw [carrier_twoHelix]
    simp only [Prod.mk_zero_zero, add_zero, image_id']
    rfl
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · have harc : (twoHelix h hh Real.pi Real.sin_pi).arc i =
        helixStrand (1 / 2) (twoHelixRadius i) h Real.pi := rfl
    rw [harc, deriv_helixStrand]
    simpa using hh.ne'

/-- Three half twists of two strands, the braid whose closure is a trefoil, form a braid on two
strands whose permutation is the transposition. -/
theorem isBraidSet_threeHalfTwists (h : ℝ) (hh : 0 < h) :
    IsBraidSet 0 1 0 h ![1 / 4, 3 / 4] (Equiv.swap 0 1)
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (3 * Real.pi * t),
          -(1 / 4) * Real.sin (3 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (3 * Real.pi * t),
          1 / 4 * Real.sin (3 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  have hs : Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  have hc : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  refine ⟨by norm_num, twoHelix h hh (3 * Real.pi) hs, by rw [twoHelix_width]; norm_num,
    by rw [twoHelix_height]; ring, ?_, fun i => ?_, fun i t _ => ?_⟩
  · rw [carrier_twoHelix]
    simp only [Prod.mk_zero_zero, add_zero, image_id']
    rfl
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius, hs, hc] <;> norm_num
  · have harc : (twoHelix h hh (3 * Real.pi) hs).arc i =
        helixStrand (1 / 2) (twoHelixRadius i) h (3 * Real.pi) := rfl
    rw [harc, deriv_helixStrand]
    simpa using hh.ne'

/-! ### The points and the permutation of a braid -/

/-- The box of a braid has positive height. -/
theorem IsBraidSet.lt {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K) : h₀ < h₁ := by
  obtain ⟨-, T, -, hT, -, -, -⟩ := hK
  have := T.height_pos
  rw [hT] at this
  linarith

/-- The points over a braid are pairwise different. -/
theorem IsBraidSet.injective {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K) :
    Function.Injective x := by
  obtain ⟨-, T, -, -, -, hends, -⟩ := hK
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

/-- The points over a braid lie on the open upper edge of its box. -/
theorem IsBraidSet.mem_Ioo {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K) (i : Fin n) :
    x i ∈ Ioo w₀ w₁ := by
  obtain ⟨-, T, hw, -, -, hends, -⟩ := hK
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

/-- The permutation of a braid is determined by the braid and the numbering of the points: a set
is not a braid over the same points with two different permutations. -/
theorem IsBraidSet.perm_unique {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {σ σ' : Equiv.Perm (Fin n)} {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K)
    (hK' : IsBraidSet w₀ w₁ h₀ h₁ x σ' K) : σ = σ' := by
  have hlt := hK.lt
  have hinj := hK.injective
  obtain ⟨-, T, hw, hT, rfl, hends, -⟩ := hK
  obtain ⟨-, T', hw', hT', hc, hends', -⟩ := hK'
  have hcar : T.carrier = T'.carrier := (add_left_injective _).image_injective hc
  ext i
  have hne : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ≠ (x (σ i), 0, h₀) := fun e =>
    hlt.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e)
  have e := arc_other_end_eq_of_carrier_eq (hw.trans hw'.symm) (hT.trans hT'.symm) hcar
    (hends i) (hends' i) hne
  exact congrArg Fin.val (hinj (congrArg Prod.fst e))

/-- The half twist is not a braid with the identity permutation. -/
theorem not_isBraidSet_halfTwist_one (h : ℝ) (hh : 0 < h) :
    ¬ IsBraidSet 0 1 0 h ![1 / 4, 3 / 4] 1
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (Real.pi * t),
          -(1 / 4) * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
          1 / 4 * Real.sin (Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  intro hK
  have e := hK.perm_unique (isBraidSet_halfTwist h hh)
  exact absurd e (by decide)

/-- Every strand of a braid crosses every horizontal plane of the box once: such a plane meets a
braid on `n` strands in exactly `n` points. -/
theorem IsBraidSet.ncard_level {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K) {c : ℝ}
    (hc : c ∈ Icc h₀ h₁) : {q | q ∈ K ∧ q.2.2 = c}.ncard = n := by
  obtain ⟨-, T, -, hT, rfl, -, hd⟩ := hK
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

/-! ### Pure braids and string links among the braids -/

/-- The braids with the identity permutation are the pure braids. -/
theorem isBraidSet_one_iff {n : ℕ} (w₀ w₁ h₀ h₁ : ℝ) (x : Fin n → ℝ) (K : Set (ℝ × ℝ × ℝ)) :
    IsBraidSet w₀ w₁ h₀ h₁ x 1 K ↔ IsPureBraidSet w₀ w₁ h₀ h₁ x K := by
  constructor
  · rintro ⟨h1, T, hw, hT, rfl, hends, hd⟩
    exact ⟨⟨h1, T, hw, hT, rfl, fun i => by simpa using hends i⟩, T, hw, hT, rfl, hd⟩
  · rintro ⟨⟨h1, T, hw, hT, rfl, hends⟩, T', hw', hT', hc, hd⟩
    have hcar : T'.carrier = T.carrier := ((add_left_injective _).image_injective hc).symm
    exact ⟨h1, T, hw, hT, rfl, fun i => by simpa using hends i,
      deriv_height_ne_zero_of_carrier_eq (hw'.trans hw.symm) (hT'.trans hT.symm) hcar hd⟩

/-- A braid is a string link exactly when its permutation is the identity. -/
theorem IsBraidSet.isStringLinkSet_iff {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K) :
    IsStringLinkSet w₀ w₁ h₀ h₁ x K ↔ σ = 1 := by
  constructor
  · intro hS
    have hlt := hK.lt
    have hinj := hK.injective
    obtain ⟨-, T, hw, hT, rfl, hends, -⟩ := hK
    obtain ⟨-, T', hw', hT', hc, hends'⟩ := hS
    have hcar : T.carrier = T'.carrier := (add_left_injective _).image_injective hc
    ext i
    have hne : ((x i, 0, h₁) : ℝ × ℝ × ℝ) ≠ (x (σ i), 0, h₀) := fun e =>
      hlt.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e)
    have e := arc_other_end_eq_of_carrier_eq (hw.trans hw'.symm) (hT.trans hT'.symm) hcar
      (hends i) (hends' i) hne
    exact congrArg Fin.val (hinj (congrArg Prod.fst e))
  · rintro rfl
    exact ((isBraidSet_one_iff w₀ w₁ h₀ h₁ x K).1 hK).1

/-- The full twist of two strands is a braid on two strands with the identity permutation. -/
theorem isBraidSet_fullTwist (h : ℝ) (hh : 0 < h) :
    IsBraidSet 0 1 0 h ![1 / 4, 3 / 4] 1
      ((fun t : ℝ => ((1 / 2 + -(1 / 4) * Real.cos (2 * Real.pi * t),
          -(1 / 4) * Real.sin (2 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1 ∪
        (fun t : ℝ => ((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
          1 / 4 * Real.sin (2 * Real.pi * t), h * (1 - t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) :=
  (isBraidSet_one_iff _ _ _ _ _ _).2 (isPureBraidSet_fullTwist h hh)

/-! ### Tangles that are not braids -/

/-- The long knot with a hump, whose strand runs upwards on a part of its way, is not a braid. -/
theorem not_isBraidSet_hump (h : ℝ) (σ : Equiv.Perm (Fin 1)) :
    ¬ IsBraidSet 0 1 0 h ![1 / 2] σ
      ((fun t : ℝ => ((1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t)) : ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  exact fun hK => not_isPureBraidSet_hump h ((isBraidSet_one_iff _ _ _ _ _ _).1 hK)

/-- The end points count: the string that leaves the point `(1/2, 0, h)` of the upper face in a
horizontal direction and descends from there on is not a braid. -/
theorem not_isBraidSet_grazing (h : ℝ) (hh : 0 < h) (σ : Equiv.Perm (Fin 1)) :
    ¬ IsBraidSet 0 1 0 h ![1 / 2] σ
      ((fun t : ℝ => ((1 / 2 + 1 / 4 * Real.sin (Real.pi * t), 0, h * (1 - t ^ 2)) :
        ℝ × ℝ × ℝ)) '' Icc 0 1) := by
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  exact fun hK => not_isPureBraidSet_grazing h hh ((isBraidSet_one_iff _ _ _ _ _ _).1 hK)

/-- The box of a braid has unit width: in a box of width two no set is a braid. -/
theorem not_isBraidSet_width_two {n : ℕ} (h₀ h₁ : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (K : Set (ℝ × ℝ × ℝ)) : ¬ IsBraidSet 0 2 h₀ h₁ x σ K := by
  rintro ⟨hw, -⟩
  norm_num at hw

/-! ### The numbering of the strands -/

/-- Numbering the points in another way conjugates the permutation: a braid over the points `x`
with permutation `σ` is a braid over the points `x ∘ τ` with permutation `τ⁻¹ σ τ`. -/
theorem IsBraidSet.comp_perm {n : ℕ} {w₀ w₁ h₀ h₁ : ℝ} {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} {K : Set (ℝ × ℝ × ℝ)} (hK : IsBraidSet w₀ w₁ h₀ h₁ x σ K)
    (τ : Equiv.Perm (Fin n)) : IsBraidSet w₀ w₁ h₀ h₁ (x ∘ τ) (τ⁻¹ * σ * τ) K := by
  obtain ⟨h1, T, hw, hT, rfl, hends, hd⟩ := hK
  refine ⟨h1, T.permArcs τ, hw, hT, ?_, fun i => ?_, fun i => hd (τ i)⟩
  · congr 1
    rw [carrier_eq_iUnion_arc, carrier_eq_iUnion_arc]
    exact (τ.surjective.iUnion_comp fun i => T.arc i '' Icc (0 : ℝ) 1).symm
  · show ({T.arc (τ i) 0 + (w₀, 0, h₀), T.arc (τ i) 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) = _
    rw [hends (τ i)]
    simp [Equiv.Perm.mul_apply]

end TangleB
