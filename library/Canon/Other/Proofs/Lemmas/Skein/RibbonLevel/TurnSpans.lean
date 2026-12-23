import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabStrands

/-!
# Spans of a minimum and of a maximum

One arc with one turn spans a slab between two ends on one of its faces and none on the other, and
shows a minimum or a maximum.

## Main results

* `Canon.Skein.RibbonLevel.exists_span_cup`, `Canon.Skein.RibbonLevel.exists_span_cap`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)

/-- The arrangement of one arc with one turn. -/
def turnArrangement (col : κ) (x₀ x₁ h K : ℝ) : RibbonArrangement κ Coupon (𝓡 3) Space where
  Loop := Empty
  Arc := Unit
  Square := Empty
  finite_loop := inferInstance
  finite_arc := inferInstance
  finite_square := inferInstance
  loop := Empty.elim
  arc _ := turnBand x₀ x₁ h K
  square := Empty.elim
  loopColour := Empty.elim
  arcColour _ := col
  label := Empty.elim

variable {Coupon} {col : κ} {x₀ x₁ h K : ℝ}

/-- One arc with one turn is joinable. -/
lemma isJoinable_turnArrangement (hx : x₀ ≠ x₁) (hK : K ≠ 0) :
    (turnArrangement Coupon col x₀ x₁ h K).IsJoinable where
  loop_regular i := i.elim
  loop_periodic i := i.elim
  loop_injective i := i.elim
  arc_regular _ := isRegularBand_turnBand hx hK
  arc_meet _ _ _ hu _ hv he := .inl ⟨rfl, injOn_turnPoint hx hK hu hv he⟩
  loop_ne_arc i := i.elim
  smooth_square c := c.elim
  immersed_square c := c.elim
  injOn_square c := c.elim
  loop_notMem_square i := i.elim
  arc_notMem_square _ _ _ c := c.elim
  end_notMem_square _ _ c := c.elim
  port_used x := x.1.elim
  attached _ _ c := c.elim

/-- A point of an arc with one turn lies between its ends and no further than the turn. -/
lemma turnPoint_mem {xl xr : ℝ} (hx₀ : x₀ ∈ Icc xl xr) (hx₁ : x₁ ∈ Icc xl xr) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    turnPoint x₀ x₁ h K u 0 ∈ Icc xl xr ∧ turnPoint x₀ x₁ h K u 2 = 0 ∧
      turnPoint x₀ x₁ h K u 1 ∈ uIcc h (h + K / 2) := by
  obtain ⟨s0, s1⟩ := turnStep_mem u
  obtain ⟨g0, g1⟩ := turnHeight_mem hu
  refine ⟨?_, by simp [turnPoint], ?_⟩
  · simp [turnPoint]
    constructor <;> nlinarith [mul_nonneg s0 (sub_nonneg.2 hx₁.1), mul_nonneg s0
      (sub_nonneg.2 hx₁.2), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 hx₀.1),
      mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 hx₀.2)]
  · simp [turnPoint]
    rcases le_total 0 K with hK | hK
    · rw [uIcc_of_le (by linarith)]
      constructor <;> nlinarith
    · rw [uIcc_of_ge (by linarith)]
      constructor <;> nlinarith

/-- An arc with one turn is two strands meeting in the turn: for ends at `xl` and `xr` with
`e` at the left one, it has the stated points, line ends and branches. -/
theorem exists_turn (e : TangleEnd κ) {xl xr : ℝ} (hlr : xl < xr) (hK : K ≠ 0) :
    ∃ x₀ x₁ : ℝ, x₀ ≠ x₁ ∧ x₀ ∈ Icc xl xr ∧ x₁ ∈ Icc xl xr ∧
      (IsLineEnd (turnBand x₀ x₁ h K) e.1 e xl h
          (bif decide (0 < K) then bottomEnd e else topEnd e) ∧
        IsLineEnd (turnBand x₀ x₁ h K) e.1 e.flip xr h
          (bif decide (0 < K) then bottomEnd e.flip else topEnd e.flip)) ∧
      ∃ γ : Fin 2 → ℝ → Space,
        IsStrands (turnArrangement Coupon e.1 x₀ x₁ h K).picture ![e, e.flip]
          (fun _ => min h (h + K / 2)) (fun _ => max h (h + K / 2)) γ ∧
        γ 0 (h + K / 2) = γ 1 (h + K / 2) ∧
        ∀ y ∈ uIcc h (h + K / 2), y ≠ h + K / 2 → γ 0 y 0 < γ 1 y 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = (e.2 == decide (0 < K)) := ⟨_, rfl⟩
  obtain ⟨τ, hτc, hτm, hτh, hτu⟩ := exists_turnTime
  set x₀ : ℝ := bif c then xl else xr with hx0
  set x₁ : ℝ := bif c then xr else xl with hx1
  have hne : x₀ ≠ x₁ := by cases c <;> simp [hx0, hx1, hlr.ne, hlr.ne']
  refine ⟨x₀, x₁, hne, by cases c <;> simp [hx0, hlr.le], by cases c <;> simp [hx1, hlr.le],
    ?_, ?_⟩
  · have hle : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1 / 4 := eventually_lt_nhds (by norm_num)
    have hge : ∀ᶠ u in 𝓝 (1 : ℝ), 3 / 4 < u := eventually_gt_nhds (by norm_num)
    have h0 : ∀ (f : TangleEnd κ) (p : ℝ) (d : Fin 2), f.1 = e.1 → d = 0 → p = x₀ →
        f.2 = decide (0 < K) → IsLineEnd (turnBand x₀ x₁ h K) e.1 f p h d := by
      rintro f p d hf rfl rfl hup
      refine ⟨hf.symm, |K|, abs_pos.2 hK, ?_⟩
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
      filter_upwards [nhdsWithin_le_nhds hle] with u hu
      rw [turnBand_of_le hK hu, hup]
      by_cases hpos : 0 < K
      · simp [hpos, lineFraming, abs_of_pos hpos]
      · simp [hpos, lineFraming, abs_of_nonpos (not_lt.1 hpos)]
    have h1 : ∀ (f : TangleEnd κ) (p : ℝ) (d : Fin 2), f.1 = e.1 → d = 1 → p = x₁ →
        f.2 = !decide (0 < K) → IsLineEnd (turnBand x₀ x₁ h K) e.1 f p h d := by
      rintro f p d hf rfl rfl hup
      refine ⟨hf.symm, |K|, abs_pos.2 hK, ?_⟩
      simp only [Fin.val_one, Nat.cast_one]
      filter_upwards [nhdsWithin_le_nhds hge] with u hu
      rw [turnBand_of_ge hK hu, hup]
      by_cases hpos : 0 < K
      · simp [hpos, lineFraming, abs_of_pos hpos]
        ring_nf
      · simp [hpos, lineFraming, abs_of_nonpos (not_lt.1 hpos)]
        ring_nf
    by_cases hpos : 0 < K <;> cases he : e.2 <;>
      simp [hpos, he] at hc <;> subst hc <;> constructor
    all_goals first
      | (refine h0 _ _ _ rfl ?_ ?_ ?_ <;> simp [hpos, he, bottomEnd, topEnd, TangleEnd.flip, hx0])
        done
      | (refine h1 _ _ _ rfl ?_ ?_ ?_ <;> simp [hpos, he, bottomEnd, topEnd, TangleEnd.flip, hx1])
  set m := h + K / 2 with hm
  have hmem : ∀ y ∈ uIcc h m, (y - h) / K ∈ Icc (0 : ℝ) (1 / 2) := fun y hy => by
    rcases lt_or_gt_of_ne hK with hneg | hpos
    · rw [uIcc_of_ge (by linarith)] at hy
      rw [mem_Icc, le_div_iff_of_neg hneg, div_le_iff_of_neg hneg]
      constructor <;> linarith [hy.1, hy.2]
    · rw [uIcc_of_le (by linarith)] at hy
      rw [mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
      constructor <;> linarith [hy.1, hy.2]
  let v : Fin 2 → ℝ → ℝ := fun i y =>
    bif ((i == 0) == c) then τ ((y - h) / K) else 1 - τ ((y - h) / K)
  have hvI : ∀ i y, v i y ∈ Icc (0 : ℝ) 1 := fun i y => by
    obtain ⟨t0, t1⟩ := hτm ((y - h) / K)
    simp only [v]
    cases ((i == 0) == c) <;> simp <;> constructor <;> linarith
  have hvh : ∀ i, ∀ y ∈ uIcc h m, h + K * turnHeight (v i y) = y := fun i y hy => by
    have e' : turnHeight (v i y) = (y - h) / K := by
      simp only [v]
      cases ((i == 0) == c) <;> simp [turnHeight_one_sub, hτh _ (hmem y hy)]
    rw [e', mul_div_cancel₀ _ hK]
    ring
  have hcov : ∀ u ∈ Icc (0 : ℝ) 1, ∃ i, v i (h + K * turnHeight u) = u := fun u hu => by
    have e' : (h + K * turnHeight u - h) / K = turnHeight u := by field_simp; ring
    rcases le_total u (1 / 2) with hle | hge
    · exact ⟨bif c then 0 else 1, by simp only [v, e', hτu u ⟨hu.1, hle⟩]; cases c <;> simp⟩
    · refine ⟨bif c then 1 else 0, ?_⟩
      have := hτu (1 - u) ⟨by linarith [hu.2], by linarith⟩
      rw [turnHeight_one_sub] at this
      simp only [v, e', this]
      cases c <;> simp
  have hu1 : ∀ i : Fin 2, ∀ u ∈ Icc (0 : ℝ) 1, turnPoint x₀ x₁ h K u 1 ∈ uIcc h m := fun _ u hu =>
    (turnPoint_mem (xl := min x₀ x₁) (xr := max x₀ x₁) ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hu).2.2
  refine ⟨fun i y => turnPoint x₀ x₁ h K (v i y), ⟨fun i => ?_, fun i y hy => ?_, ?_, ?_⟩, ?_,
    fun y hy hym => ?_⟩
  · refine (contDiff_turnPoint.continuous.comp ?_).continuousOn
    simp only [v]
    cases ((i == 0) == c) <;> simp <;> fun_prop
  · simpa [turnPoint] using hvh i y hy
  · refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨d, hd | hd, rfl⟩
      · obtain ⟨k, -⟩ := mem_iUnion.1 hd
        exact k.elim
      · obtain ⟨_, hk⟩ := mem_iUnion.1 hd
        obtain ⟨u, hu, e'⟩ := exists_of_mem_framedPoints hk
        obtain ⟨i, hi⟩ := hcov u hu
        refine mem_iUnion.2 ⟨i, h + K * turnHeight u, ?_, ?_⟩
        · simpa [turnPoint, uIcc] using hu1 i u hu
        · show turnPoint x₀ x₁ h K (v i (h + K * turnHeight u)) = d.framed.proj
          rw [hi, ← e']
          rfl
    · rintro _ ⟨y, -, rfl⟩
      exact ⟨_, .inr (mem_iUnion.2 ⟨(), mem_framedPoints (hvI i y)⟩), rfl⟩
  · rintro d (hd | hd)
    · obtain ⟨k, -⟩ := mem_iUnion.1 hd
      exact k.elim
    obtain ⟨_, u, hu, r, hr, rfl⟩ := mem_iUnion.1 hd
    refine ⟨⟨?_, ?_⟩, fun i y hy hp => ?_⟩
    · show (turnNormal x₀ x₁ K u : Space) 2 = 0
      simp [turnNormal]
    · show 0 < (r • (velocityIn (turnBand x₀ x₁ h K) (Icc 0 1) u : Space)) 0 *
          turnNormal x₀ x₁ K u 1 -
        (r • (velocityIn (turnBand x₀ x₁ h K) (Icc 0 1) u : Space)) 1 * turnNormal x₀ x₁ K u 0
      rw [velocityIn_turnBand hu]
      have := mul_pos hr (turnNormal_cross hne hK u)
      simp
      linarith
    · have hy' : y ∈ uIcc h m := Ioo_subset_Icc_self hy
      change turnPoint x₀ x₁ h K u = turnPoint x₀ x₁ h K (v i y) at hp
      obtain rfl : u = v i y := injOn_turnPoint hne hK hu (hvI i y) hp
      refine ⟨by fin_cases i <;> rfl, ?_⟩
      show bif (![e, e.flip] i).2 then
          0 < (r • (velocityIn (turnBand x₀ x₁ h K) (Icc 0 1) (v i y) : Space)) 1 else
        (r • (velocityIn (turnBand x₀ x₁ h K) (Icc 0 1) (v i y) : Space)) 1 < 0
      rw [velocityIn_turnBand hu]
      have hlt : τ ((y - h) / K) < 1 / 2 := by
        refine (hτm _).2.lt_of_ne fun e' => ?_
        have h' := hτh _ (hmem y hy')
        rw [e', turnHeight_zero_half.2.2, eq_div_iff hK] at h'
        obtain ⟨h₁, h₂⟩ := hy
        rcases le_total h m with hle | hle
        · rw [max_eq_right hle] at h₂; linarith
        · rw [min_eq_right hle] at h₁; linarith
      have hp1 := mul_pos hr (deriv_turnHeight_pos hlt)
      have hp2 := mul_neg_of_pos_of_neg hr
        (deriv_turnHeight_neg (show 1 / 2 < 1 - τ ((y - h) / K) by linarith))
      by_cases hpos : 0 < K <;> cases he : e.2 <;> simp [hpos, he] at hc <;> subst hc <;>
        fin_cases i <;> simp [v, turnVelocity, TangleEnd.flip, he]
      all_goals
        rcases lt_or_gt_of_ne hK with hK' | hK'
        all_goals nlinarith
  · have e' : (m - h) / K = 1 / 2 := by rw [hm]; field_simp; ring
    have ht : τ (1 / 2) = 1 / 2 := by
      have := hτu (1 / 2) ⟨by norm_num, le_rfl⟩
      rwa [turnHeight_zero_half.2.2] at this
    have e1 : ∀ i, v i m = 1 / 2 := fun i => by
      simp only [v, e', ht]
      cases ((i == 0) == c) <;> norm_num
    simp only [e1]
  · have hlt : τ ((y - h) / K) < 1 / 2 := by
      refine (hτm _).2.lt_of_ne fun e' => hym ?_
      have h' := hτh _ (hmem y hy)
      rw [e', turnHeight_zero_half.2.2, eq_div_iff hK] at h'
      rw [hm]
      linarith
    have s0 := turnStep_lt_half hlt
    cases c <;> simp [turnPoint, v, hx0, hx1, turnStep_one_sub] <;>
      nlinarith [mul_pos (sub_pos.2 hlr) (sub_pos.2 s0)]

variable {a b : ℝ}

/-- The turn between two ends on the top face shows a minimum. -/
theorem exists_span_cup (e : TangleEnd κ) {R : Fin [e, e.flip].length → ℝ}
    {P : Fin ([] : List (TangleEnd κ)).length → ℝ} (hab : a < b)
    (hR : R ⟨0, by simp⟩ < R ⟨1, by simp⟩) (hR1 : ∀ i, |R i| < 1) :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A [] [e, e.flip] P R a b ∧
      IsElementary A.picture a b (.cup e) ∧ ∀ z ∈ A.picture.points,
        z 0 ∈ Icc (R ⟨0, by simp⟩) (R ⟨1, by simp⟩) ∧ a + 7 * (b - a) / 8 ≤ z 1 := by
  obtain ⟨x₀, x₁, hne, hx₀, hx₁, ⟨hl, hr⟩, γ, hγ, hm, hlt⟩ :=
    exists_turn (Coupon := Coupon) (h := b) (K := -((b - a) / 4)) e hR (by linarith)
  set K : ℝ := -((b - a) / 4) with hK
  have hKn : ¬0 < K := by linarith
  simp only [hKn, decide_false, cond_false] at hl hr
  rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hγ
  have hmem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → turnPoint x₀ x₁ b K u 0 ∈
      Icc (R ⟨0, by simp⟩) (R ⟨1, by simp⟩) ∧ turnPoint x₀ x₁ b K u 2 = 0 ∧
        turnPoint x₀ x₁ b K u 1 ∈ Icc (b + K / 2) b := fun hu => by
    obtain ⟨h1, h2, h3⟩ := turnPoint_mem (h := b) (K := K) hx₀ hx₁ hu
    rw [uIcc_of_ge (by linarith)] at h3
    exact ⟨h1, h2, h3⟩
  have hends : ∀ u ∈ Icc (0 : ℝ) 1, turnPoint x₀ x₁ b K u 1 = b → u = 0 ∨ u = 1 :=
    fun u hu he => eq_of_turnHeight_eq_zero hu (by
      simpa [turnPoint, show K ≠ 0 by linarith] using he)
  refine ⟨turnArrangement Coupon e.1 x₀ x₁ b K, ⟨inferInstanceAs (IsEmpty Empty),
    isJoinable_turnArrangement hne (by linarith), fun _ u hu => ?_, fun c => c.elim,
    fun _ u hu he => ?_, fun i => (Nat.not_lt_zero _ i.2).elim, fun _ u hu he => ?_, ?_,
    fun _ => ⟨fun _ hmem' => ?_, fun _ hmem' => ?_⟩⟩, ⟨?_, γ, b + K / 2, ⟨by linarith, by linarith⟩,
      hγ, hm, fun y hy => hlt y ?_ hy.1.ne'⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hmem hu
    show |turnPoint x₀ x₁ b K u 0| < 1 ∧ turnPoint x₀ x₁ b K u 1 ∈ Icc a b ∧
      |turnPoint x₀ x₁ b K u 2| < 1
    refine ⟨abs_lt.2 ⟨(neg_lt_of_abs_lt (hR1 _)).trans_le h1.1,
      h1.2.trans_lt (lt_of_abs_lt (hR1 _))⟩, ⟨by linarith [h3.1], h3.2⟩, by simp [h2]⟩
  · have h3 := (hmem hu).2.2
    change turnPoint x₀ x₁ b K u 1 = a at he
    linarith [h3.1]
  · have he' := hends u hu he
    cases hup : e.2 <;> rcases he' with rfl | rfl <;>
      first
        | (refine ⟨⟨0, by simp⟩, ?_, hl⟩; simp [topEnd, hup]; done)
        | (refine ⟨⟨1, by simp⟩, ?_, hr⟩; simp [topEnd, hup, TangleEnd.flip])
  · rintro ⟨_ | _ | i, hi⟩
    exacts [⟨(), hl⟩, ⟨(), hr⟩, absurd hi (by simp)]
  · simp [RibbonArrangement.endPoint, turnArrangement, turnBand, turnPoint,
      turnHeight_zero_half.2.1] at hmem'
  · simp [RibbonArrangement.endPoint, turnArrangement, turnBand, turnPoint,
      turnHeight_zero_half.1] at hmem'
  · exact eq_empty_iff_forall_notMem.2 fun c ⟨j, _⟩ => j.elim
  · rw [uIcc_of_ge (by linarith)]
    exact ⟨hy.1.le, hy.2⟩
  · rintro z (⟨d, hd | hd, rfl⟩ | hz)
    · obtain ⟨k, -⟩ := mem_iUnion.1 hd
      exact k.elim
    · obtain ⟨_, hk⟩ := mem_iUnion.1 hd
      obtain ⟨u, hu, e'⟩ := exists_of_mem_framedPoints hk
      obtain ⟨h1, -, h3⟩ := hmem hu
      show d.framed.proj 0 ∈ _ ∧ _ ≤ d.framed.proj 1
      rw [← e']
      exact ⟨h1, le_trans (by linarith) h3.1⟩
    · obtain ⟨c, ⟨j, _⟩, _⟩ := mem_iUnion₂.1 hz
      exact j.elim

/-- The turn between two ends on the bottom face shows a maximum. -/
theorem exists_span_cap (e : TangleEnd κ) {P : Fin [e, e.flip].length → ℝ}
    {R : Fin ([] : List (TangleEnd κ)).length → ℝ} (hab : a < b)
    (hP : P ⟨0, by simp⟩ < P ⟨1, by simp⟩) (hP1 : ∀ i, |P i| < 1) :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A [e, e.flip] [] P R a b ∧
      IsElementary A.picture a b (.cap e) ∧ ∀ z ∈ A.picture.points,
        z 0 ∈ Icc (P ⟨0, by simp⟩) (P ⟨1, by simp⟩) ∧ z 1 ≤ a + (b - a) / 8 := by
  obtain ⟨x₀, x₁, hne, hx₀, hx₁, ⟨hl, hr⟩, γ, hγ, hm, hlt⟩ :=
    exists_turn (Coupon := Coupon) (h := a) (K := (b - a) / 4) e hP (by linarith)
  set K : ℝ := (b - a) / 4 with hK
  have hKp : 0 < K := by linarith
  simp only [hKp, decide_true, cond_true] at hl hr
  rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hγ
  have hmem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → turnPoint x₀ x₁ a K u 0 ∈
      Icc (P ⟨0, by simp⟩) (P ⟨1, by simp⟩) ∧ turnPoint x₀ x₁ a K u 2 = 0 ∧
        turnPoint x₀ x₁ a K u 1 ∈ Icc a (a + K / 2) := fun hu => by
    obtain ⟨h1, h2, h3⟩ := turnPoint_mem (h := a) (K := K) hx₀ hx₁ hu
    rw [uIcc_of_le (by linarith)] at h3
    exact ⟨h1, h2, h3⟩
  have hends : ∀ u ∈ Icc (0 : ℝ) 1, turnPoint x₀ x₁ a K u 1 = a → u = 0 ∨ u = 1 :=
    fun u hu he => eq_of_turnHeight_eq_zero hu (by
      simpa [turnPoint, hKp.ne'] using he)
  refine ⟨turnArrangement Coupon e.1 x₀ x₁ a K, ⟨inferInstanceAs (IsEmpty Empty),
    isJoinable_turnArrangement hne hKp.ne', fun _ u hu => ?_, fun c => c.elim,
    fun _ u hu he => ?_, ?_, fun _ u hu he => ?_, fun i => (Nat.not_lt_zero _ i.2).elim,
    fun _ => ⟨fun _ hmem' => ?_, fun _ hmem' => ?_⟩⟩, ⟨?_, γ, a + K / 2, ⟨by linarith, by linarith⟩,
      hγ, hm, fun y hy => hlt y ?_ hy.2.ne⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hmem hu
    show |turnPoint x₀ x₁ a K u 0| < 1 ∧ turnPoint x₀ x₁ a K u 1 ∈ Icc a b ∧
      |turnPoint x₀ x₁ a K u 2| < 1
    refine ⟨abs_lt.2 ⟨(neg_lt_of_abs_lt (hP1 _)).trans_le h1.1,
      h1.2.trans_lt (lt_of_abs_lt (hP1 _))⟩, ⟨h3.1, by linarith [h3.2]⟩, by simp [h2]⟩
  · have he' := hends u hu he
    cases hup : e.2 <;> rcases he' with rfl | rfl <;>
      first
        | (refine ⟨⟨0, by simp⟩, ?_, hl⟩; simp [bottomEnd, hup]; done)
        | (refine ⟨⟨1, by simp⟩, ?_, hr⟩; simp [bottomEnd, hup, TangleEnd.flip])
  · rintro ⟨_ | _ | i, hi⟩
    exacts [⟨(), hl⟩, ⟨(), hr⟩, absurd hi (by simp)]
  · have h3 := (hmem hu).2.2
    change turnPoint x₀ x₁ a K u 1 = b at he
    linarith [h3.2]
  · simp [RibbonArrangement.endPoint, turnArrangement, turnBand, turnPoint,
      turnHeight_zero_half.2.1] at hmem'
  · simp [RibbonArrangement.endPoint, turnArrangement, turnBand, turnPoint,
      turnHeight_zero_half.1] at hmem'
  · exact eq_empty_iff_forall_notMem.2 fun c ⟨j, _⟩ => j.elim
  · rw [uIcc_of_le (by linarith)]
    exact ⟨hy.1, hy.2.le⟩
  · rintro z (⟨d, hd | hd, rfl⟩ | hz)
    · obtain ⟨k, -⟩ := mem_iUnion.1 hd
      exact k.elim
    · obtain ⟨_, hk⟩ := mem_iUnion.1 hd
      obtain ⟨u, hu, e'⟩ := exists_of_mem_framedPoints hk
      obtain ⟨h1, -, h3⟩ := hmem hu
      show d.framed.proj 0 ∈ _ ∧ d.framed.proj 1 ≤ _
      rw [← e']
      exact ⟨h1, h3.2.trans (by linarith)⟩
    · obtain ⟨c, ⟨j, _⟩, _⟩ := mem_iUnion₂.1 hz
      exact j.elim

end Canon.Skein.RibbonLevel
