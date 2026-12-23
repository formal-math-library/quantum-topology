import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.Spin.CornerParameter

/-!
# The class of a spliced loop

A loop that follows the smoothed cross, one loop along the first axis and another along the second,
is freely homotopic to the first loop followed by the second, as long as the first rests near the
integers. Every element of the fundamental group is the class of a smooth loop that rests at the
base point near the integers.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.Skein

/-- The second coordinate of the cross of the two axes at the parameter `s`. -/
def crossY (s : ℝ) : ℝ := s / 2 + (min (2 * Int.fract (s / 2)) 1 - Int.fract (s / 2))

lemma continuous_crossY : Continuous crossY := by
  refine (continuous_id.div_const 2).add ?_
  exact (ContinuousOn.comp_fract'' (f := fun x : ℝ => min (2 * x) 1 - x)
    (by fun_prop) (by norm_num)).comp (continuous_id.div_const 2)

lemma crossY_add_two (s : ℝ) : crossY (s + 2) = crossY s + 1 := by
  rw [crossY, crossY, show (s + 2) / 2 = s / 2 + 1 by ring, Int.fract_add_one]
  ring

lemma crossY_even {s : ℝ} (k : ℤ) (h : |s - 2 * k| ≤ 1) : crossY s = k + max (s - 2 * k) 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 (s - 2 * k) with h0 | h0
  · have hf : Int.fract (s / 2) = s / 2 - k :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩
    rw [crossY, hf, max_eq_left h0, min_eq_left (by linarith)]
    ring
  · have hf : Int.fract (s / 2) = s / 2 - k + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k - 1, by push_cast; ring⟩
    rw [crossY, hf, max_eq_right h0.le, min_eq_right (by linarith)]
    ring

lemma crossY_odd {s : ℝ} (k : ℤ) (h : |s - (2 * k + 1)| ≤ 1) :
    crossY s = k + 1 + min (s - (2 * k + 1)) 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 (s - (2 * k + 1)) with h0 | h0
  · rw [crossY_even (k + 1) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩),
      min_eq_right h0, max_eq_right (by push_cast; linarith)]
    push_cast; ring
  · rw [crossY_even k (abs_le.2 ⟨by linarith, by linarith⟩), min_eq_left h0.le]
    rcases le_or_gt 0 (s - 2 * k) with h3 | h3
    · rw [max_eq_left h3]; ring
    · linarith

/-- Either the two second coordinates agree, or both points lie within `δ` of one vertical axis. -/
lemma cornerY_eq_crossY_or {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (s : ℝ) :
    cornerY δ s = crossY s ∨ ∃ k : ℤ, |s - cornerY δ s - k| ≤ δ ∧ |s - crossY s - k| ≤ δ := by
  obtain ⟨k, hk | hk⟩ := exists_abs_sub_le s
  · rw [cornerY_even hδ hδ' k (hk.trans (by norm_num)), crossY_even k (hk.trans (by norm_num))]
    rcases lt_or_ge |s - 2 * k| δ with hx | hx
    · have hw := mul_width_lt hδ hx
      have hw' := mul_pos hδ (smoothingWidth_pos ((s - 2 * k) / δ))
      obtain ⟨a, b⟩ := abs_lt.1 hx
      exact .inr ⟨k, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2
        ⟨by rcases max_cases (s - 2 * k) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith,
          by rcases max_cases (s - 2 * k) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith⟩⟩
    · refine .inl ?_
      rw [mul_smoothingWidth_of_half_le hδ (by linarith)]
      rcases le_or_gt 0 (s - 2 * k) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left h0]; ring
      · rw [abs_of_neg h0, max_eq_right h0.le]; ring
  · rw [cornerY_odd hδ hδ' k (hk.trans (by norm_num)), crossY_odd k (hk.trans (by norm_num))]
    rcases lt_or_ge |s - (2 * k + 1)| δ with hx | hx
    · have hw := mul_width_lt hδ hx
      have hw' := mul_pos hδ (smoothingWidth_pos ((s - (2 * k + 1)) / δ))
      obtain ⟨a, b⟩ := abs_lt.1 hx
      exact .inr ⟨k, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2
        ⟨by rcases min_cases (s - (2 * k + 1)) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith,
          by rcases min_cases (s - (2 * k + 1)) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith⟩⟩
    · refine .inl ?_
      rw [mul_smoothingWidth_of_half_le hδ (by linarith)]
      rcases le_or_gt 0 (s - (2 * k + 1)) with h0 | h0
      · rw [abs_of_nonneg h0, min_eq_right h0]; ring
      · rw [abs_of_neg h0, min_eq_left h0.le]; ring

/-- The two loops read on the part of the plane near the vertical axes and the horizontal axes. -/
def crossValue {X : Type*} (c : ℝ) (u w : ℝ → X) (q : ℝ × ℝ) : X :=
  open Classical in if ∃ k : ℤ, |q.1 - k| ≤ c then w q.2 else u q.1

variable {X : Type*} [TopologicalSpace X] {c : ℝ} {u w : ℝ → X}

/-- A loop that follows the smoothed cross represents the product of the two loops. -/
theorem loopRepresents_spliced (hc : 0 < c) (hc' : c ≤ 1 / 4) (hu : Continuous u)
    (hw : Continuous w) (hup : Periodic u 1) (hwp : Periodic w 1)
    (hrest : ∀ (t : ℝ) (k : ℤ), |t - k| ≤ c → u t = w 0) {U : ℝ → X}
    (hU₁ : ∀ τ (k : ℤ), cornerY (c / 4) (2 * τ - 1) = k →
      U τ = u (2 * τ - 1 - cornerY (c / 4) (2 * τ - 1)))
    (hU₂ : ∀ τ, (∀ k : ℤ, cornerY (c / 4) (2 * τ - 1) ≠ k) →
      U τ = w (cornerY (c / 4) (2 * τ - 1)))
    {x₀ : X} (p : Path x₀ (w 0)) (lu lw : Path (w 0) (w 0))
    (hlu : ∀ t : unitInterval, lu t = u t) (hlw : ∀ t : unitInterval, lw t = w t) :
    LoopRepresents U (FundamentalGroup.fromPath (.mk ((p.trans (lu.trans lw)).trans p.symm))) := by
  have hd : (0 : ℝ) < c / 4 := by linarith
  have hd' : c / 4 ≤ 1 / 4 := by linarith
  have hwk : ∀ (k : ℤ), w k = w 0 := fun k => by simpa using hwp.int_mul k 0
  set Y : ℝ → ℝ := fun τ => cornerY (c / 4) (2 * τ - 1)
  set Y₀ : ℝ → ℝ := fun τ => crossY (2 * τ - 1)
  -- on the cross and near it the value is continuous
  set A : Set (ℝ × ℝ) := {q | |q.1 - round q.1| ≤ c}
  set B : Set (ℝ × ℝ) := {q | q.2 - round q.2 = 0}
  have hA : ∀ q, q ∈ A ↔ ∃ k : ℤ, |q.1 - k| ≤ c := fun q =>
    ⟨fun h => ⟨_, h⟩, fun ⟨k, hk⟩ => (round_le q.1 k).trans hk⟩
  have hB : ∀ q, q ∈ B ↔ ∃ k : ℤ, q.2 = k := fun q =>
    ⟨fun h => ⟨_, sub_eq_zero.1 h⟩, fun ⟨k, hk⟩ => by simp [B, hk]⟩
  have closedA : IsClosed A := by
    have : A = (fun q : ℝ × ℝ => q.1) ⁻¹' {t : ℝ | ∃ k : ℤ, |t - k| ≤ c} := Set.ext fun q => hA q
    rw [this]
    refine IsClosed.preimage continuous_fst ?_
    have : {t : ℝ | ∃ k : ℤ, |t - k| ≤ c} =
        (fun t : ℝ => min (Int.fract t) (1 - Int.fract t)) ⁻¹' Iic c := Set.ext fun t => by
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, ← abs_sub_round_eq_min]
      exact ⟨fun ⟨k, hk⟩ => (round_le t k).trans hk, fun h => ⟨_, h⟩⟩
    rw [this]
    exact isClosed_Iic.preimage
      (ContinuousOn.comp_fract'' (f := fun x : ℝ => min x (1 - x)) (by fun_prop) (by norm_num))
  have closedB : IsClosed B := by
    rw [show B = (fun q : ℝ × ℝ => q.2) ⁻¹' range ((↑) : ℤ → ℝ) from Set.ext fun q => by
      rw [hB]; exact exists_congr fun k => eq_comm]
    exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_snd
  have hG : ContinuousOn (crossValue c u w) (A ∪ B) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ closedA closedB
    · exact (hw.comp continuous_snd).continuousOn.congr fun q hq => if_pos ((hA q).1 hq)
    · refine (hu.comp continuous_fst).continuousOn.congr fun q hq => ?_
      obtain ⟨m, hm⟩ := (hB q).1 hq
      unfold crossValue
      split_ifs with hk
      · obtain ⟨k, hk⟩ := hk
        show w q.2 = u q.1
        rw [hm, hwk, hrest _ k hk]
      · rfl
  -- the homotopy
  let Z : ℝ × ℝ → ℝ := fun q =>
    (1 - (projIcc 0 1 zero_le_one q.1 : ℝ)) * Y q.2 + (projIcc 0 1 zero_le_one q.1 : ℝ) * Y₀ q.2
  have hYc : Continuous Y :=
    (contDiff_cornerY hd hd').continuous.comp (by fun_prop)
  have hY₀c : Continuous Y₀ := continuous_crossY.comp (by fun_prop)
  have hZc : Continuous Z := by
    have hp : Continuous fun q : ℝ × ℝ => (projIcc 0 1 zero_le_one q.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    exact ((continuous_const.sub hp).mul (hYc.comp continuous_snd)).add
      (hp.mul (hY₀c.comp continuous_snd))
  have hmem : ∀ q, ((2 * q.2 - 1 - Z q, Z q) : ℝ × ℝ) ∈ A ∪ B := by
    rintro ⟨r, τ⟩
    have hr := (projIcc (0 : ℝ) 1 zero_le_one r).2
    simp only [Z]
    set a := (projIcc (0 : ℝ) 1 zero_le_one r : ℝ)
    rcases cornerY_eq_crossY_or hd hd' (2 * τ - 1) with e | ⟨k, hk, hk'⟩
    · rw [show Y₀ τ = Y τ from e.symm, show (1 - a) * Y τ + a * Y τ = Y τ by ring]
      obtain ⟨k, ⟨hk, -⟩ | ⟨-, -, hk, -⟩⟩ := cornerY_cases hd hd' (2 * τ - 1)
      · exact .inr ((hB _).2 ⟨k, hk⟩)
      · exact .inl ((hA _).2 ⟨k, hk.trans (by linarith)⟩)
    · refine .inl ((hA _).2 ⟨k, ?_⟩)
      rw [show 2 * τ - 1 - ((1 - a) * Y τ + a * Y₀ τ) - k =
        (1 - a) * (2 * τ - 1 - Y τ - k) + a * (2 * τ - 1 - Y₀ τ - k) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1]
      nlinarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.2 hr.2),
        mul_le_mul_of_nonneg_left hk' hr.1]
  let H : C(ℝ × ℝ, X) := ⟨fun q => crossValue c u w (2 * q.2 - 1 - Z q, Z q),
    hG.comp_continuous (((by fun_prop : Continuous fun q : ℝ × ℝ => 2 * q.2 - 1).sub hZc).prodMk
      hZc) hmem⟩
  have hper : ∀ r τ, H (1 - r, τ + 1) = H (1 - r, τ) := fun r τ => by
    have e : Z (1 - r, τ + 1) = Z (1 - r, τ) + 1 := by
      simp only [Z, Y, Y₀, show 2 * (τ + 1) - 1 = 2 * τ - 1 + 2 by ring, cornerY_add_two,
        crossY_add_two]
      ring
    show crossValue c u w _ = crossValue c u w _
    rw [e, show 2 * (τ + 1) - 1 - (Z (1 - r, τ) + 1) = 2 * τ - 1 - Z (1 - r, τ) + 1 by ring]
    unfold crossValue
    have hiff : (∃ k : ℤ, |2 * τ - 1 - Z (1 - r, τ) + 1 - k| ≤ c) ↔
        ∃ k : ℤ, |2 * τ - 1 - Z (1 - r, τ) - k| ≤ c :=
      ⟨fun ⟨k, hk⟩ => ⟨k - 1, by push_cast; rwa [sub_sub_eq_add_sub]⟩,
        fun ⟨k, hk⟩ => ⟨k + 1, by push_cast; rwa [add_sub_add_right_eq_sub]⟩⟩
    simp only [hwp (Z (1 - r, τ)), hup (2 * τ - 1 - Z (1 - r, τ))]
    by_cases hj : ∃ k : ℤ, |2 * τ - 1 - Z (1 - r, τ) - k| ≤ c
    · rw [if_pos hj, if_pos (hiff.2 hj)]
    · rw [if_neg hj, if_neg (hj ∘ hiff.1)]
  let H' : C(ℝ × ℝ, X) := H.comp ⟨fun q => (1 - q.1, q.2), by fun_prop⟩
  -- its ends
  have h0 : ∀ τ, H' (1, τ) = U τ := fun τ => by
    show crossValue c u w (2 * τ - 1 - Z (1 - 1, τ), Z (1 - 1, τ)) = U τ
    rw [show Z (1 - 1, τ) = Y τ by simp [Z]]
    by_cases hi : ∃ k : ℤ, Y τ = k
    · obtain ⟨k, hk⟩ := hi
      rw [hU₁ τ k hk]
      unfold crossValue
      split_ifs with hj
      · obtain ⟨j, hj⟩ := hj
        rw [show (2 * τ - 1 - Y τ, Y τ).2 = (k : ℝ) from hk, hwk, hrest _ j hj]
      · rfl
    · push Not at hi
      rw [hU₂ τ hi]
      obtain ⟨k, ⟨hk, -⟩ | ⟨-, -, hk, -⟩⟩ := cornerY_cases hd hd' (2 * τ - 1)
      · exact absurd hk (hi k)
      · exact if_pos ⟨k, hk.trans (by linarith)⟩
  have h1 : ∀ t : unitInterval, H' (0, (t : ℝ)) = (lu.trans lw) t := fun t => by
    show crossValue c u w (2 * t - 1 - Z (1 - 0, t), Z (1 - 0, t)) = _
    rw [show Z (1 - 0, (t : ℝ)) = Y₀ t by simp [Z], Path.trans_apply]
    split_ifs with ht
    · have e : Y₀ t = 0 := by
        simp only [Y₀]
        rw [crossY_even 0 (by
          rw [Int.cast_zero, mul_zero, sub_zero, abs_le]
          exact ⟨by linarith [t.2.1], by linarith⟩), Int.cast_zero, mul_zero, sub_zero,
          max_eq_right (by linarith), add_zero]
      have e' : u (2 * (t : ℝ) - 1) = u (2 * t) := by
        simpa using (hup (2 * (t : ℝ) - 1)).symm
      rw [e, sub_zero, hlu]
      unfold crossValue
      split_ifs with hj
      · obtain ⟨j, hj⟩ := hj
        exact ((hrest _ j hj).symm.trans e')
      · exact e'
    · push Not at ht
      have e : Y₀ t = 2 * t - 1 := by
        simp only [Y₀]
        rw [crossY_even 0 (by
          rw [Int.cast_zero, mul_zero, sub_zero, abs_le]
          exact ⟨by linarith, by linarith [t.2.2]⟩), Int.cast_zero, mul_zero, sub_zero,
          max_eq_left (by linarith), zero_add]
      rw [e, sub_self, hlw]
      exact if_pos ⟨0, by simpa using hc.le⟩
  have hstart : H' (0, 0) = w 0 := by simpa using h1 0
  have hrep : LoopRepresents (fun τ => H' (0, τ))
      (FundamentalGroup.fromPath (.mk ((p.trans (lu.trans lw)).trans p.symm))) := by
    refine ⟨(lu.trans lw).cast hstart hstart, p.cast rfl hstart, fun t => (h1 t).symm, ?_⟩
    congr 1
  have key := LoopRepresents.of_homotopy (H := H') (fun r τ => hper r τ) hrep
  simpa only [h0] using key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Every element of the fundamental group is the class of a smooth loop that rests at the base
point near the integers. -/
theorem exists_resting_loop {x₀ : M} (g : FundamentalGroup M x₀) :
    ∃ (f : ℝ → M) (r : ℝ) (ℓ : Path x₀ x₀), ContMDiff 𝓘(ℝ) I ∞ f ∧ Periodic f 1 ∧ 0 < r ∧
      (∀ (t : ℝ) (k : ℤ), |t - k| ≤ r → f t = x₀) ∧ (∀ t : unitInterval, ℓ t = f t) ∧
      g = FundamentalGroup.fromPath (.mk ℓ) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x₀ x₀, FundamentalGroup.fromPath (.mk γ) = g :=
    Quotient.exists_rep g
  obtain ⟨f, r, F, hsm, hfper, hr, hrest, hper, h0, h1, hbase⟩ :=
    exists_smooth_loop_homotopy (I := I) γ
  have hf0 : f 0 = x₀ := hrest 0 0 (by simpa using hr.le)
  have hf1 : f 1 = x₀ := hrest 1 1 (by simpa using hr.le)
  let ℓ : Path x₀ x₀ := ⟨⟨fun t => f t, hsm.continuous.comp continuous_subtype_val⟩, hf0, hf1⟩
  refine ⟨f, r, ℓ, hsm, hfper, hr, hrest, fun _ => rfl, ?_⟩
  congr 1
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => F ((q.1 : ℝ), (q.2 : ℝ))
    continuous_toFun := F.continuous.comp (by fun_prop)
    map_zero_left := fun t => ?_
    map_one_left := fun t => h1 _
    prop' := fun s t ht => ?_ }⟩
  · show F (0, (t : ℝ)) = γ t
    rw [h0]
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [show t = 1 from Subtype.ext h]
      simp
    · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩]
      simp
  · rcases ht with rfl | rfl
    · simpa using hbase s
    · have := hper s 0
      rw [zero_add] at this
      simp [this, hbase]

end Canon.Skein

end
