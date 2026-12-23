/-
The turning of the monodromy of an open book about the slots.
-/
import Canon.Lemmas.BordismPresentation.Model.BubbleTorus
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.HoleTurn
import Canon.ReshetikhinTuraev.LinkingMatrix

/-!
# The turning about a slot

The monodromy of the open book of a pure framed braid is the end of an isotopy of the plane which
follows the strands.  Along it the direction from a slot to a point turns by a real angle.  This
angle is zero on the outer circle of the page, the framing of the slot near the slot, and half the
signed number of crossings of the two strands near another slot.

## Main results

* `FurtherProofs.BookValue.exists_strand_log`: the logarithm of the difference of two strands.
* `FurtherProofs.BookValue.exists_turning`: the turning of the monodromy about a slot.
-/

open Complex (I)
open Set DefectTQFT.SurgeryHQFT.OpenBook Braid ReshetikhinTuraev ReshetikhinTuraev.BookValue
open BordismPresentation.Model (unitDir coe_unitDir)

noncomputable section

namespace FurtherProofs.BookValue

variable {n : ℕ}

/-! ### Strands -/

/-- Two points which do not exchange their places keep the order of their real parts. -/
theorem re_halfTurn_lt (l : Fin (n - 1) × Bool) {a b : Fin n} (h : a.val < b.val)
    (hl : ¬(a.val = l.1.val ∧ b.val = l.1.val + 1)) (s : ℝ) :
    (halfTurn l a s).re < (halfTurn l b s).re := by
  have hc : ∀ {i j : ℕ}, i < j → ((i : ℝ) < j) := fun h => by exact_mod_cast h
  by_cases ha : a.val = l.1.val
  · have h1 := (halfTurn_left_re l ha s).2
    rw [halfTurn_other l (k := b) (by omega) (by omega), Complex.natCast_re]
    have : ((l.1.val + 1 : ℕ) : ℝ) < b.val := hc (by omega)
    push_cast at this
    linarith
  by_cases ha' : a.val = l.1.val + 1
  · have h1 := (halfTurn_right_re l ha' s).2
    rw [halfTurn_other l (k := b) (by omega) (by omega), Complex.natCast_re]
    have : ((l.1.val + 1 : ℕ) : ℝ) < b.val := hc (by omega)
    push_cast at this
    linarith
  rw [halfTurn_other l ha ha', Complex.natCast_re]
  by_cases hb : b.val = l.1.val
  · exact (hb ▸ hc h).trans_le (halfTurn_left_re l hb s).1
  by_cases hb' : b.val = l.1.val + 1
  · exact (hc (by omega : a.val < l.1.val)).trans_le (halfTurn_right_re l hb' s).1
  rw [halfTurn_other l hb hb', Complex.natCast_re]
  exact hc h

/-- Two slots are different points. -/
theorem natCast_sub_ne_zero {a b : Fin n} (h : a ≠ b) : (a.val : ℂ) - b.val ≠ 0 :=
  sub_ne_zero.2 fun e => h (Fin.ext (Nat.cast_injective e))

/-- The logarithm of the difference of two points during a letter. -/
theorem exists_halfTurn_log (l : Fin (n - 1) × Bool) {a b : Fin n} (h : a ≠ b) :
    ∃ L : C(ℝ, ℂ), L 0 = 0 ∧
      (∀ s, Complex.exp (L s) * ((a.val : ℂ) - b.val) = halfTurn l a s - halfTurn l b s) ∧
      (L 1).im = -(Real.pi * ((if (a.val = l.1.val ∧ b.val = l.1.val + 1) ∨
        (a.val = l.1.val + 1 ∧ b.val = l.1.val) then (if l.2 then 1 else -1) else 0 : ℤ) : ℝ)) := by
  by_cases hc : (a.val = l.1.val ∧ b.val = l.1.val + 1) ∨ (a.val = l.1.val + 1 ∧ b.val = l.1.val)
  · refine ⟨⟨fun s => turnAngle l.2 s * I, by
      have := (contDiff_turnAngle l.2).continuous
      fun_prop⟩, by simp [turnAngle_of_nonpos], fun s => ?_, ?_⟩
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [halfTurn_left l ha, halfTurn_right l hb, ha, hb, ContinuousMap.coe_mk]
        push_cast
        ring
      · rw [halfTurn_right l ha, halfTurn_left l hb, ha, hb, ContinuousMap.coe_mk]
        push_cast
        ring
    · rw [if_pos hc, ContinuousMap.coe_mk, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      obtain ⟨i, e⟩ := l
      cases e
      · simp [turnAngle_false_of_one_le]
      · simp [turnAngle_true_of_one_le]
  · have hab := natCast_sub_ne_zero h
    set q : ℝ → ℂ := fun s => (halfTurn l a s - halfTurn l b s) / ((a.val : ℂ) - b.val) with hq
    have hre : ∀ s, 0 < (q s).re := fun s => by
      rw [hq, show (a.val : ℂ) - b.val = (((a.val : ℝ) - b.val : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, Complex.sub_re]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
      · refine div_pos_of_neg_of_neg (sub_neg.2 (re_halfTurn_lt l hlt (by tauto) s))
          (sub_neg.2 (by exact_mod_cast hlt))
      · refine div_pos (sub_pos.2 (re_halfTurn_lt l hlt (by tauto) s))
          (sub_pos.2 (by exact_mod_cast hlt))
    have hs : ∀ s, q s ∈ Complex.slitPlane := fun s => Or.inl (hre s)
    have hqc : Continuous q :=
      ((contDiff_halfTurn l a).continuous.sub (contDiff_halfTurn l b).continuous).div_const _
    refine ⟨⟨fun s => Complex.log (q s), hqc.clog hs⟩, ?_, fun s => ?_, ?_⟩
    · rw [ContinuousMap.coe_mk, hq]
      simp only [halfTurn_of_nonpos l _ le_rfl]
      rw [div_self hab, Complex.log_one]
    · rw [ContinuousMap.coe_mk, Complex.exp_log (Complex.slitPlane_ne_zero (hs s)), hq]
      exact div_mul_cancel₀ _ hab
    · rw [if_neg hc, ContinuousMap.coe_mk, Complex.log_im]
      have h1 : q 1 = ((q 1).re : ℂ) := by
        refine Complex.ext rfl ?_
        rw [hq]
        simp only [halfTurn_of_one_le l _ le_rfl]
        rw [show (((BraidGroup.adjSwap n l.1 a).val : ℂ) - (BraidGroup.adjSwap n l.1 b).val) /
          ((a.val : ℂ) - b.val) = (((((BraidGroup.adjSwap n l.1 a).val : ℝ) -
            (BraidGroup.adjSwap n l.1 b).val) / ((a.val : ℝ) - b.val) : ℝ) : ℂ) by push_cast; rfl]
        simp only [Complex.ofReal_im]
      rw [h1, Complex.arg_ofReal_of_nonneg (hre 1).le]
      simp

/-- **The logarithm of the difference of two strands** ends at `-π` times the signed number of
their crossings. -/
theorem exists_strand_log : ∀ (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n))
    {a b : Fin n}, a ≠ b → ∃ L : C(ℝ, ℂ), L 0 = 0 ∧
      (∀ s, Complex.exp (L s) * ((a.val : ℂ) - b.val) = strand w a s - strand w b s) ∧
      (L w.length).im = -(Real.pi * crossingAux w p (p a) (p b))
  | [], p, a, b, _ => ⟨ContinuousMap.const ℝ 0, rfl, by simp, by simp [crossingAux]⟩
  | l :: w, p, a, b, h => by
    obtain ⟨L₁, h0, h₁, e₁⟩ := exists_halfTurn_log l h
    obtain ⟨L₂, h0', h₂, e₂⟩ := exists_strand_log w (p * BraidGroup.adjSwap n l.1)
      (a := BraidGroup.adjSwap n l.1 a) (b := BraidGroup.adjSwap n l.1 b)
      fun e => h ((BraidGroup.adjSwap n l.1).injective e)
    have hss : ∀ x, (p * BraidGroup.adjSwap n l.1) (BraidGroup.adjSwap n l.1 x) = p x := fun x => by
      rw [← Equiv.Perm.mul_apply, mul_assoc, show BraidGroup.adjSwap n l.1 *
        BraidGroup.adjSwap n l.1 = 1 from Equiv.swap_mul_self _ _, mul_one]
    rw [hss, hss] at e₂
    refine ⟨⟨fun s => if s ≤ 1 then L₁ s else L₁ 1 + L₂ (s - 1), ?_⟩, ?_, fun s => ?_, ?_⟩
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      rintro s rfl
      rw [sub_self, h0', add_zero]
    · simp [h0]
    · rw [ContinuousMap.coe_mk]
      split_ifs with hs
      · rw [h₁, strand_cons_of_le l w a hs, strand_cons_of_le l w b hs]
      · have hs' : 1 ≤ s := (not_le.1 hs).le
        rw [strand_cons_of_one_le l w a hs', strand_cons_of_one_le l w b hs', ← h₂,
          Complex.exp_add, mul_comm (Complex.exp (L₁ 1)), mul_assoc, h₁,
          halfTurn_of_one_le l a le_rfl, halfTurn_of_one_le l b le_rfl]
    · have hl : (if ((l :: w).length : ℝ) ≤ 1 then L₁ (l :: w).length else
          L₁ 1 + L₂ ((l :: w).length - 1)) = L₁ 1 + L₂ w.length := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        split_ifs with hs
        · have : (w.length : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
          rw [this, h0', zero_add, add_zero]
        · rfl
      have hc : (p a = p ⟨l.1.val, by omega⟩ ∧ p b = p ⟨l.1.val + 1, by omega⟩ ∨
          p a = p ⟨l.1.val + 1, by omega⟩ ∧ p b = p ⟨l.1.val, by omega⟩) ↔
          (a.val = l.1.val ∧ b.val = l.1.val + 1 ∨ a.val = l.1.val + 1 ∧ b.val = l.1.val) := by
        simp only [p.injective.eq_iff, Fin.ext_iff]
      rw [ContinuousMap.coe_mk, hl, Complex.add_im, e₁, e₂, crossingAux, if_congr hc rfl rfl]
      push_cast
      ring

/-! ### Points of the page -/

/-- The page turned about its holes depends continuously on the time and the point. -/
theorem continuous_holeTurn (κ : Fin n → ℤ) :
    Continuous fun x : ℝ × ℂ => holeTurn κ x.1 x.2 := by
  unfold holeTurn turnFactor
  have h := contDiff_turnProfile.continuous
  fun_prop

/-- The direction of a multiple by an exponential. -/
theorem unitDir_exp_mul (L : ℂ) {z : ℂ} (hz : z ≠ 0) :
    unitDir (Complex.exp L * z) =
      Circle.exp L.im * unitDir z := by
  refine Subtype.ext ?_
  have h : (Real.exp L.re : ℂ) ≠ 0 := by simp
  rw [coe_unitDir (mul_ne_zero (Complex.exp_ne_zero _) hz),
    Circle.coe_mul, coe_unitDir hz, norm_mul, Complex.norm_exp,
    Circle.coe_exp, ← mul_div_assoc]
  push_cast
  rw [show Complex.exp L = Complex.exp L.re * Complex.exp (L.im * I) by
    rw [← Complex.exp_add, Complex.re_add_im], mul_assoc,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

variable {w : List (Fin (n - 1) × Bool)}

/-- The quotient of the directions from two points of a disc to a point off the disc is not
negative. -/
theorem div_mem_slitPlane {p c z z' : ℂ} (h : ‖z - c‖ < ‖p - c‖) (h' : ‖z' - c‖ < ‖p - c‖) :
    (p - z) / (p - z') ∈ Complex.slitPlane := by
  have hp : p - c ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hre : ∀ {u : ℂ}, ‖u - c‖ < ‖p - c‖ → 0 < ((p - u) / (p - c)).re := fun {u} hu => by
    have h1 : ‖(u - c) / (p - c)‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one ((norm_nonneg _).trans_lt hu)).2 hu
    rw [show (p - u) / (p - c) = 1 - (u - c) / (p - c) by field_simp; ring, Complex.sub_re,
      Complex.one_re]
    linarith [Complex.re_le_norm ((u - c) / (p - c))]
  have hz' : p - z' ≠ 0 := fun e => by simpa [e] using hre h'
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  have hq : (p - z) / (p - c) = (p - z) / (p - z') * ((p - z') / (p - c)) := by field_simp
  have h1 := hre h
  rw [hq, show (p - z) / (p - z') = (((p - z) / (p - z')).re : ℂ) from
    Complex.ext rfl (Complex.le_def.1 hle).2, Complex.re_ofReal_mul] at h1
  exact absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (Complex.le_def.1 hle).1 (hre h').le))

/-- **The turning of the monodromy about a slot.** -/
theorem exists_turning (hw : strandPerm w = 1) (κ : Fin n → ℤ) (k : Fin n) :
    ∃ ℓ : C({p : ℂ // p ≠ k.val}, ℝ),
      (∀ p : {p : ℂ // p ≠ k.val}, unitDir (monodromy w (holeTurn κ 1 p.1) - k.val) =
        Circle.exp (-(2 * Real.pi * ℓ p)) * unitDir (p.1 - k.val)) ∧
      (∀ p, n + 9 ≤ ‖p.1 + 9‖ → ℓ p = 0) ∧
      (∀ p : {p : ℂ // p ≠ k.val}, ‖p.1 - k.val‖ ≤ 1 / 15 → ℓ p = κ k) ∧
      ∀ j, j ≠ k → ∃ m : ℤ, 2 * m = crossing w j k ∧
        ∀ p : {p : ℂ // p ≠ k.val}, ‖p.1 - j.val‖ ≤ 1 / 15 → ℓ p = m := by
  have hslot : ∀ (j : Fin n) (t : ℝ), holeTurn κ t j.val = j.val := fun j t => by
    rw [holeTurn_of_near κ (k := j) (by simp), sub_self, mul_zero, add_zero]
  have hne : ∀ x : unitInterval × {p : ℂ // p ≠ k.val},
      (turn w (w.length * x.1) (holeTurn κ x.1 x.2) - strand w k (w.length * x.1)) /
        (x.2 - k.val) ≠ 0 := fun x => by
    refine div_ne_zero (sub_ne_zero.2 fun e => x.2.2 ?_) (sub_ne_zero.2 x.2.2)
    rw [← turn_natCast] at e
    exact holeTurn_injective κ _ ((turn_injective w _ e).trans (hslot k x.1).symm)
  let H : C(unitInterval × {p : ℂ // p ≠ k.val}, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨_, hne x⟩, by
      refine Continuous.subtype_mk (Continuous.div ?_ (by fun_prop)
        fun x => sub_ne_zero.2 x.2.2) _
      refine Continuous.sub ?_ ((contDiff_strand w k).continuous.comp (by fun_prop))
      exact (continuous_turn w).comp (((continuous_holeTurn κ).comp (by fun_prop :
        Continuous fun x : unitInterval × {p : ℂ // p ≠ k.val} => ((x.1 : ℝ), (x.2 : ℂ)))).prodMk
          (by fun_prop))⟩
  have H0 : ∀ p, H (0, p) = ⟨_, Complex.exp_ne_zero ((ContinuousMap.const _ 0 :
      C({p : ℂ // p ≠ k.val}, ℂ)) p)⟩ := fun p => by
    refine Subtype.ext ?_
    simp only [H, ContinuousMap.coe_mk, ContinuousMap.const_apply, Complex.exp_zero, Icc.coe_zero,
      mul_zero, turn_zero, holeTurn_zero, strand_zero]
    exact div_self (sub_ne_zero.2 p.2)
  let Λ := Complex.isCoveringMap_exp.liftHomotopy H _ H0
  have hΛ : ∀ x, Complex.exp (Λ x) = H x := fun x =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H _ H0) x)
  have hΛ0 : ∀ p, Λ (0, p) = 0 := fun p =>
    Complex.isCoveringMap_exp.liftHomotopy_zero H _ H0 p
  -- a logarithm along the path of one point gives the value of the lift
  have huniq : ∀ (p : {p : ℂ // p ≠ k.val}) (L : C(unitInterval, ℂ)), L 0 = 0 →
      (∀ t, Complex.exp (L t) = H (t, p)) → Λ (1, p) = L 1 := fun p L hL0 hL =>
    congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => Λ (t, p)) (g₂ := L)
      (by fun_prop) L.continuous (funext fun t => Subtype.ext ((hΛ _).trans (hL t).symm)) 0
        ((hΛ0 p).trans hL0.symm)) 1
  refine ⟨⟨fun p => -((Λ (1, p)).im / (2 * Real.pi)), by fun_prop⟩, fun p => ?_, fun p hp => ?_,
    fun p hp => ?_, fun j hj => ?_⟩
  · have h1 : (p.1 - k.val) ≠ 0 := sub_ne_zero.2 p.2
    have e : Complex.exp (Λ (1, p)) * (p.1 - k.val) =
        monodromy w (holeTurn κ 1 p.1) - k.val := by
      rw [hΛ]
      simp only [H, ContinuousMap.coe_mk, Icc.coe_one, mul_one, strand_length, hw,
        Equiv.Perm.one_apply]
      exact div_mul_cancel₀ _ h1
    rw [← e, unitDir_exp_mul _ h1]
    refine congrArg (fun t => Circle.exp t * unitDir (p.1 - k.val)) ?_
    change _ = -(2 * Real.pi * -((Λ (1, p)).im / (2 * Real.pi)))
    field_simp
  · have hbox : ∀ {z : ℂ}, z ∈ box n → ‖z - -9‖ < ‖p.1 - -9‖ := fun hz => by
      rw [sub_neg_eq_add, sub_neg_eq_add]
      exact (norm_add_nine_lt_of_safe hz.2.1.le hz.1.le hz.2.2.le).trans_le hp
    have hmem : ∀ s, strand w k s ∈ box n := fun s => by
      rw [← turn_natCast, turn_mem_box_iff]
      exact slot_mem_box k
    have hs : ∀ s, (p.1 - strand w k s) / (p.1 - k.val) ∈ Complex.slitPlane := fun s =>
      div_mem_slitPlane (hbox (hmem s)) (hbox (slot_mem_box k))
    have h1 := huniq p ⟨fun t => Complex.log ((p.1 - strand w k (w.length * t)) / (p.1 - k.val)), by
        refine Continuous.clog (Continuous.div_const (Continuous.sub continuous_const
          ((contDiff_strand w k).continuous.comp (by fun_prop))) _) fun t => hs _⟩
      (by simp [div_self (sub_ne_zero.2 p.2)]) fun t => by
        rw [ContinuousMap.coe_mk, Complex.exp_log (Complex.slitPlane_ne_zero (hs _))]
        simp only [H, ContinuousMap.coe_mk]
        rw [holeTurn_of_norm_add_nine κ hp, turn_of_notMem_box w _ fun h => (hbox h).ne rfl]
    rw [ContinuousMap.coe_mk, h1]
    simp [strand_length, hw, div_self (sub_ne_zero.2 p.2)]
  · have h1 := huniq p ⟨fun t => ((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I, by fun_prop⟩ (by simp)
      fun t => by
        simp only [H, ContinuousMap.coe_mk]
        rw [holeTurn_of_near κ (k := k) (hp.trans (by norm_num)), turn_near w k _ (by
          rw [norm_mul, norm_turnFactor, one_mul]
          exact hp.trans (by norm_num)), add_sub_cancel_left,
          mul_div_cancel_right₀ _ (sub_ne_zero.2 p.2), turnFactor, turnProfile_of_le hp, mul_one]
    rw [ContinuousMap.coe_mk, h1]
    simp
    field_simp
  · obtain ⟨L, hL0, hL, hLe⟩ := exists_strand_log w 1 hj
    have hjk : (j.val : ℂ) ≠ k.val := sub_ne_zero.1 (natCast_sub_ne_zero hj)
    have h1 := huniq ⟨j.val, hjk⟩ (L.comp ⟨fun t => w.length * t, by fun_prop⟩) (by simp [hL0])
      fun t => by
        simp only [H, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
        rw [hslot, turn_natCast, ← hL, mul_div_cancel_right₀ _ (sub_ne_zero.2 hjk)]
    have hball : ∀ a ∈ Metric.closedBall (j.val : ℂ) (1 / 15), a ≠ k.val := fun a ha e => by
      have := norm_sub_slot_ge (p := a) (k := j.val) (mem_closedBall_iff_norm.1 ha)
        (j := k.val) fun e => hj (Fin.ext e.symm)
      rw [e, sub_self, norm_zero] at this
      norm_num at this
    have hone : ∀ a : Metric.closedBall (j.val : ℂ) (1 / 15),
        Complex.exp (Λ (1, ⟨a, hball a a.2⟩)) = 1 := fun a => by
      have ha : ‖a.1 - j.val‖ ≤ 1 / 15 := mem_closedBall_iff_norm.1 a.2
      have hf : turnFactor κ j 1 ‖a.1 - j.val‖ = 1 := by
        rw [turnFactor, turnProfile_of_le ha, Complex.exp_eq_one_iff]
        exact ⟨-κ j, by push_cast; ring⟩
      rw [hΛ]
      simp only [H, ContinuousMap.coe_mk, Icc.coe_one, mul_one, strand_length, hw,
        Equiv.Perm.one_apply]
      rw [holeTurn_of_near κ (k := j) (ha.trans (by norm_num)), hf, one_mul,
        turn_length_near w j (ha.trans (by norm_num)), hw, Equiv.Perm.one_apply,
        add_sub_cancel]
      exact div_self (sub_ne_zero.2 (hball a a.2))
    have hpre : PreconnectedSpace (Metric.closedBall (j.val : ℂ) (1 / 15)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have hconst : ∀ a : Metric.closedBall (j.val : ℂ) (1 / 15), Λ (1, ⟨a, hball a a.2⟩) =
        Λ (1, ⟨j.val, hjk⟩) := fun a =>
      Complex.isCoveringMap_exp.const_of_comp
        (g := fun a : Metric.closedBall (j.val : ℂ) (1 / 15) => Λ (1, ⟨a, hball a a.2⟩))
        (by fun_prop)
        (fun a a' => Subtype.ext ((hone a).trans (hone a').symm)) a
          ⟨j.val, Metric.mem_closedBall_self (by norm_num)⟩
    have hend : (Λ (1, ⟨j.val, hjk⟩)).im = -(Real.pi * crossing w j k) := by
      rw [h1]
      simpa [crossing] using hLe
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1
      (hone ⟨j.val, Metric.mem_closedBall_self (by norm_num)⟩)
    have hm' : -(Real.pi * crossing w j k) = m * (2 * Real.pi) := by
      rw [← hend, hm]
      simp
    have hc : (crossing w j k : ℝ) = 2 * ((-m : ℤ) : ℝ) := by
      have := Real.pi_ne_zero
      push_cast
      field_simp at hm'
      linarith
    refine ⟨-m, by exact_mod_cast hc.symm, fun p hp => ?_⟩
    rw [ContinuousMap.coe_mk, hconst ⟨p.1, mem_closedBall_iff_norm.2 hp⟩, hend, hc]
    field_simp

end FurtherProofs.BookValue

end
