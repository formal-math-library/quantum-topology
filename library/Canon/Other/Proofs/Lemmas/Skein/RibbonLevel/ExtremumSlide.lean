import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Event
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Extremum
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LegTurns

/-!
# Extrema slide along paths

A path of minima or maxima between standard ones moves flat legs along, turns the pair some whole
number of times and winds the framings of the legs by opposite amounts. The first slides through
the padded slice and this absorbs the others.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.wordIsotopic_slide_minimum`,
  `Canon.Skein.RibbonLevel.Cluster.wordIsotopic_slide_maximum`: paths slide through extrema.
* `Canon.Skein.RibbonLevel.wordIsotopic_cup_levelWord`,
  `Canon.Skein.RibbonLevel.wordIsotopic_levelWord_cap`: the same for pairs that are only opposed.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  [Fintype ι] {e : ι → TangleEnd κ} {a : TangleEnd κ}

omit [Fintype ι] in
private theorem turned_flat (c : ℝ × ℝ) (r φ : ℝ) :
    turned (-φ) c (turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip)) =
      placed c (turningLegs r 1 1 φ (drawnAngle a + φ) (drawnAngle a.flip + φ)) := by
  funext j
  fin_cases j <;> simp [turned, placed, turningLegs, rotate, polar, cos_add, sin_add,
    sub_eq_add_neg, add_comm, mul_comm]

omit [Fintype ι] in
private theorem flat_legs (r : ℝ) (hr : 0 < r) :
    (∀ j, (turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip) j).1.2 = 0 ∧
      (turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip) j).2 = drawnFrame (pairEnds a j)) ∧
      StrictMono fun j => (turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip) j).1.1 := by
  refine ⟨fun j => ?_, Fin.strictMono_iff_lt_succ.2 fun i => ?_⟩
  · fin_cases j <;> simp [turningLegs, polar_zero, polar_drawnAngle]
  · fin_cases i
    simp [turningLegs, polar_zero]
    exact hr

/-- Turns of a flat pair among standing points give full turns between their strands. -/
private theorem wordIsotopic_fullTurns {o : Level ι} {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (ho : IsLevel o) (hn : ∀ i, 4 * r < ‖(o i).1 - c‖) (hx : ∀ i, r < |(o i).1.1 - c.1|) (k : ℤ) :
    let γ₀ := Sum.elim o (placed c (turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip)))
    WordIsotopic (Coupon := Coupon) (levelEnds (Sum.elim e (pairEnds a)) γ₀)
      (levelEnds (Sum.elim e (pairEnds a)) γ₀)
      (levelWord (Sum.elim e (pairEnds a)) (fun u => Sum.elim o (placed c (turningLegs r 1 1
        (2 * π * k * u) (drawnAngle a + 2 * π * k * u) (drawnAngle a.flip + 2 * π * k * u)))) 0 1)
      ((List.replicate k.natAbs (fullTurnWord (decide (k < 0)) [a, a.flip])).flatten.map
        (Slice.whisker · ((leftPart o c.1).map e) ((rightPart o c.1).map e))) := by
  intro γ₀
  set b := turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip)
  obtain ⟨hax, hmono⟩ := flat_legs (a := a) r hr
  obtain ⟨σ, hσk⟩ : ∃ σ, σ = decide (k < 0) := ⟨_, rfl⟩
  rw [← hσk]
  set P : ℝ → Level (ι ⊕ Fin 2) := fun t =>
    Sum.elim o (turned (bif σ then 2 * π * t else -(2 * π * t)) c b) with hP
  have hne : ∀ i, (o i).1.1 ≠ c.1 := fun i h => by
    have := hx i
    rw [h, sub_self, abs_zero] at this
    linarith
  have hz : ∀ j, (b j).1.2 = 0 := fun j => (hax j).1
  have hb : ∀ j, |(b j).1.1| = r := fun j => by
    fin_cases j <;> simp [b, turningLegs, polar_zero, abs_of_pos hr]
  have hcont : Continuous P := continuous_pi fun i => by
    rcases i with i | i
    · exact continuous_const
    · cases σ <;> simp only [hP, Sum.elim_inr, turned, rotate, cond_true, cond_false] <;> fun_prop
  have hlev : ∀ t, IsLevel (P t) := fun t => by
    set x := (bif σ then 2 * π * t else -(2 * π * t))
    refine ho.sumElim_of_ne (isLevel_turned (pairEnds a) hax hmono _ c) fun i j h => ?_
    have h' := hn i
    rw [h] at h'
    simp only [turned, add_sub_cancel_left, rotate, hz, zero_mul, add_zero, zero_sub] at h'
    have h₁ : |(b j).1.1 * cos x| ≤ r := by
      rw [abs_mul, hb]; exact mul_le_of_le_one_right hr.le (abs_cos_le_one _)
    have h₂ : |(b j).1.1 * sin x| ≤ r := by
      rw [abs_mul, hb]; exact mul_le_of_le_one_right hr.le (abs_sin_le_one _)
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg] at h'
    linarith [max_le h₁ h₂]
  have hper : ∀ (n : ℕ) t, P (t + n) = P t := fun n t => by
    have : ∀ φ : ℝ, turned (φ + (n : ℝ) * (2 * π)) c b = turned φ c b ∧
        turned (φ - (n : ℝ) * (2 * π)) c b = turned φ c b := fun φ => by
      constructor <;> funext j <;> simp [turned, rotate, Real.cos_add_nat_mul_two_pi,
        Real.sin_add_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]
    cases hσ : σ <;> simp only [hP, hσ, cond_true, cond_false] <;> congr 1
    · rw [show -(2 * π * (t + n)) = -(2 * π * t) - n * (2 * π) by ring]
      exact (this _).2
    · rw [show 2 * π * (t + n) = 2 * π * t + n * (2 * π) by ring]
      exact (this _).1
  have h0 : P 0 = γ₀ := by
    funext i
    rcases i with i | i
    · rfl
    · cases σ <;> simp [hP, γ₀, turned, placed, b]
  have hn' : ∀ n : ℕ, P n = γ₀ := fun n => by simpa [h0] using hper n 0
  have hends : levelEnds (Sum.elim e (pairEnds a)) γ₀ =
      (leftPart o c.1).map e ++ ((List.finRange 2).map (pairEnds a) ++
        (rightPart o c.1).map e) := by
    have hl := h0 ▸ hlev 0
    simp only [γ₀, levelEnds, listing_placed hl hmono (fun i j => (hb j).trans_lt (hx i)) hne]
    simp [Function.comp_def]
  have hone := wordIsotopic_levelWord_turned_beside (Coupon := Coupon) (e := e) (pairEnds a) σ
    hax hmono c ho hne fun i j => (hb j).trans_lt (hx i)
  rw [← hends] at hone
  have key : ∀ n : ℕ, WordIsotopic (Coupon := Coupon) (levelEnds (Sum.elim e (pairEnds a)) γ₀)
      (levelEnds (Sum.elim e (pairEnds a)) γ₀) (levelWord (Sum.elim e (pairEnds a)) P 0 n)
      ((List.replicate n (fullTurnWord σ [a, a.flip])).flatten.map
        (Slice.whisker · ((leftPart o c.1).map e) ((rightPart o c.1).map e))) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, List.replicate_zero, List.flatten_nil, List.map_nil]
      have := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon)
        (e := Sum.elim e (pairEnds a)) (le_refl (0 : ℝ)) hcont.continuousOn fun t _ => hlev t)
        (hlev 0) fun t ht => by rw [le_antisymm ht.2 ht.1]
      rwa [h0] at this
    | succ n ih =>
      have hnn : (n : ℝ) ≤ ↑(n + 1) := by exact_mod_cast n.le_succ
      have split := wordIsotopic_levelWord_append (Coupon := Coupon)
        (e := Sum.elim e (pairEnds a)) (Nat.cast_nonneg n) hnn hcont.continuousOn fun t _ => hlev t
      have shift := wordIsotopic_levelWord_comp (Coupon := Coupon)
        (e := Sum.elim e (pairEnds a)) (γ := P) (φ := fun t => t + (n : ℝ)) (zero_le_one' ℝ)
        (by fun_prop) (fun x _ y _ hxy => by linarith) hcont.continuousOn fun t _ => hlev t
      simp only [zero_add, hper, h0, hn'] at shift split
      rw [show P 1 = γ₀ by simpa using hn' 1] at shift
      rw [show (1 : ℝ) + n = ↑(n + 1) by push_cast; ring] at shift
      have h := split.symm.trans ((ih.appendRight shift.isPath_right).trans
        (((shift.symm.trans hone).appendLeft ih.isPath_right)))
      simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.map_append]
      simpa [List.finRange_succ] using h
  have scaled := wordIsotopic_levelWord_comp (Coupon := Coupon)
    (e := Sum.elim e (pairEnds a)) (γ := P) (φ := fun u => (k.natAbs : ℝ) * u) (zero_le_one' ℝ)
    (by fun_prop) (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))
    hcont.continuousOn fun t _ => hlev t
  simp only [mul_zero, mul_one, h0, hn'] at scaled
  have hfun : (fun u => Sum.elim o (placed c (turningLegs r 1 1 (2 * π * k * u)
      (drawnAngle a + 2 * π * k * u) (drawnAngle a.flip + 2 * π * k * u)))) =
      fun u => P (k.natAbs * u) := by
    funext u
    rw [← turned_flat]
    congr 2
    rcases lt_or_ge k 0 with h | h
    · have hk : (k.natAbs : ℝ) = -(k : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      simp only [hσk, decide_eq_true h, cond_true, hk]
      ring
    · have hk : (k.natAbs : ℝ) = (k : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]
      simp only [hσk, decide_eq_false (not_lt.2 h), cond_false, hk]
      ring
  rw [hfun]
  exact scaled.trans (key _)

/-- A minimum absorbs whole turns of its legs and opposite curls. -/
private theorem wordIsotopic_cup_absorb (a : TangleEnd κ) (σ : Bool) (n : ℕ) (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: ((List.replicate n (fullTurnWord σ [a, a.flip])).flatten ++
        ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
          (curlPower a.flip m).map (Slice.whisker · [a] []))))
      [⟨[], .cup a, []⟩] := by
  have h₂ := wordIsotopic_cup_curls (Coupon := Coupon) a (-m)
  rw [neg_neg] at h₂
  have hc : IsPath (Coupon := Coupon) [a, a.flip]
      ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip m).map (Slice.whisker · [a] [])) [a, a.flip] := by
    refine IsPath.append (t := [a, a.flip]) ((isPath_curlPower a (-m)).whisker [] [a.flip]) ?_
    simpa using (isPath_curlPower (Coupon := Coupon) a.flip m).whisker [a] []
  have h₁ := (wordIsotopic_cup_turns (Coupon := Coupon) a σ n).appendRight hc
  simp only [List.cons_append, List.nil_append] at h₁
  exact h₁.trans h₂

/-- A maximum absorbs whole turns of its legs and opposite curls. -/
private theorem wordIsotopic_absorb_cap (a : TangleEnd κ) (σ : Bool) (n : ℕ) (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [a, a.flip] []
      (((List.replicate n (fullTurnWord σ [a, a.flip])).flatten ++
        ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
          (curlPower a.flip m).map (Slice.whisker · [a] []))) ++ [⟨[], .cap a, []⟩])
      [⟨[], .cap a, []⟩] := by
  have h₂ := wordIsotopic_curls_cap (Coupon := Coupon) a (-m)
  rw [neg_neg] at h₂
  have hT : IsPath (Coupon := Coupon) [a, a.flip]
      (List.replicate n (fullTurnWord σ [a, a.flip])).flatten [a, a.flip] := by
    induction n with
    | zero => rfl
    | succ n ih => exact IsPath.append (isPath_fullTurnWord σ _) ih
  have h₁ := h₂.appendLeft hT
  simp only [List.append_assoc] at h₁ ⊢
  exact h₁.trans (wordIsotopic_turns_cap (Coupon := Coupon) a σ n)

section Pair

variable {o : ℝ → Level ι} {c : ℝ → ℝ × ℝ} {P : ℝ → Level (Fin 2)}

/-- The ends of an opposed pair with other points standing beside it. -/
abbrev pairStrands (e : ι → TangleEnd κ) (o : Level ι) (c : ℝ × ℝ) (v : List (TangleEnd κ)) :
    List (TangleEnd κ) :=
  (leftPart o c.1).map e ++ (v ++ (rightPart o c.1).map e)

omit [Fintype ι] in
private theorem continuousOn_flat {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1)) :
    ContinuousOn (fun s => turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip))
      (Icc 0 1) := by
  refine continuousOn_pi.2 fun j => ?_
  fin_cases j <;> simp [turningLegs, polar_zero] <;> fun_prop

/-- Carried flat legs and the parts of their decomposition. -/
private theorem exists_carried (hγ : ContinuousOn o (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (hP : ContinuousOn P (Icc 0 1)) (hlev : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (o s))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (o s i).1 ≠ c s)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, 4 * ‖(P s j).1‖ < ‖(o s i).1 - c s‖)
    (hopp : ∀ s ∈ Icc (0 : ℝ) 1, IsOpposed (P s 0) (P s 1))
    (hflat : ∀ s ∈ ({0, 1} : Set ℝ), IsFlatPair a (P s 0) (P s 1))
    (hside : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i, frameArg (e i) (o s i).2 ≠ π)
    (hx : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i j, |(P s j).1.1| < |(o s i).1.1 - (c s).1|) :
    ∃ (r : ℝ → ℝ) (σ : Bool) (n : ℕ) (m : ℤ), ContinuousOn r (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsFlatBundle (o s) (c s) (pairEnds a)
        (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip))) ∧
      (∀ s ∈ ({0, 1} : Set ℝ), IsBeside (o s) (c s).1
        (placed (c s) (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)))) ∧
      IsPath (Coupon := Coupon) (pairStrands e (o 0) (c 0) [a, a.flip])
        (levelWord (Sum.elim e (pairEnds a)) (fun s => Sum.elim (o s)
          (placed (c s) (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)))) 0 1)
        (pairStrands e (o 1) (c 1) [a, a.flip]) ∧
      IsPath (Coupon := Coupon) (pairStrands e (o 1) (c 1) [a, a.flip])
        (((List.replicate n (fullTurnWord σ [a, a.flip])).flatten ++
            ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
              (curlPower a.flip m).map (Slice.whisker · [a] []))).map
            (Slice.whisker · ((leftPart (o 1) (c 1).1).map e)
              ((rightPart (o 1) (c 1).1).map e)))
        (pairStrands e (o 1) (c 1) [a, a.flip]) ∧
      WordIsotopic (Coupon := Coupon) (pairStrands e (o 0) (c 0) [a, a.flip])
        (pairStrands e (o 1) (c 1) [a, a.flip])
        (levelWord (Sum.elim e (pairEnds a)) (fun s => Sum.elim (o s) (placed (c s) (P s))) 0 1)
        (levelWord (Sum.elim e (pairEnds a)) (fun s => Sum.elim (o s)
            (placed (c s) (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)))) 0 1 ++
          ((List.replicate n (fullTurnWord σ [a, a.flip])).flatten ++
            ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
              (curlPower a.flip m).map (Slice.whisker · [a] []))).map
            (Slice.whisker · ((leftPart (o 1) (c 1).1).map e)
              ((rightPart (o 1) (c 1).1).map e))) := by
  obtain ⟨r, k, m, hrc, hr, hgap, he0, he1, h⟩ :=
    exists_wordIsotopic_turningLegs (Coupon := Coupon) e hγ hc hP hlev hn hopp hflat hside hx
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, IsFlatBundle (o s) (c s) (pairEnds a)
      (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)) := fun s hs =>
    ⟨hlev s hs, hne s hs, fun i j => (mul_le_mul_of_nonneg_left
      ((norm_turningLegs_le _ _ _ _ _ _ j).trans (abs_of_pos (hr s hs).1).le) zero_le_four).trans_lt
        ((hr s hs).2 i), (flat_legs _ (hr s hs).1).1, (flat_legs _ (hr s hs).1).2⟩
  have hxgap : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i, (o s i).1.1 ≠ (c s).1 := fun s hs i e' => by
    have := hx s hs i 0
    rw [e', sub_self, abs_zero] at this
    linarith [abs_nonneg (P s 0).1.1]
  have hmem : ∀ s ∈ ({0, 1} : Set ℝ), s ∈ Icc (0 : ℝ) 1 := by
    rintro s (rfl | rfl)
    exacts [h0, h1]
  have hside' : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i j,
      |(turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip) j).1.1| <
        |(o s i).1.1 - (c s).1| := fun s hs i j => by
    have : |(turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip) j).1.1| = r s := by
      fin_cases j <;> simp [turningLegs, polar_zero, abs_of_pos (hr s (hmem s hs)).1]
    exact this.trans_lt (hgap s hs i)
  have hends : ∀ s ∈ ({0, 1} : Set ℝ), levelEnds (Sum.elim e (pairEnds a))
      (Sum.elim (o s) (placed (c s) (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)))) =
      pairStrands e (o s) (c s) [a, a.flip] := fun s hs => by
    have hb' := hb s (hmem s hs)
    rw [levelEnds, listing_placed (isLevel_placed hb'.isLevel
      (isLevel_turningLegs (hr s (hmem s hs)).1 one_pos one_pos _ _ _) hb'.near) hb'.strictMono
      (hside' s hs) (hxgap s hs)]
    simp [pairStrands, Function.comp_def, List.finRange_succ]
  rw [hends 0 (by simp)] at he0
  rw [hends 1 (by simp)] at he1
  have hC : IsPath (Coupon := Coupon) (pairStrands e (o 0) (c 0) [a, a.flip])
      (levelWord (Sum.elim e (pairEnds a)) (fun s => Sum.elim (o s)
        (placed (c s) (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)))) 0 1)
      (pairStrands e (o 1) (c 1) [a, a.flip]) := by
    rw [← hends 0 (by simp), ← hends 1 (by simp)]
    have hcont : ContinuousOn (fun s => placed (c s)
        (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip))) (Icc 0 1) := by
      refine continuousOn_pi.2 fun j => ?_
      have hj := (continuous_apply j).comp_continuousOn (continuousOn_flat (a := a) hrc)
      exact (hc.add hj.fst).prodMk hj.snd
    refine isPath_levelWord (e := Sum.elim e (pairEnds a)) zero_le_one
      (continuousOn_sumElim hγ hcont) fun s hs => ?_
    exact isLevel_placed (hlev s hs) (isLevel_turningLegs (hr s hs).1 one_pos one_pos _ _ _)
        (hb s hs).near
  refine ⟨r, decide (k < 0), k.natAbs, m, hrc, hb,
    fun s hs => isBeside_of_lt (hxgap s hs) fun i j => by simpa [placed] using hside' s hs i j,
    hC, ?_⟩
  have hT := (wordIsotopic_fullTurns (Coupon := Coupon) (e := e) (a := a) (hr 1 h1).1 (hlev 1 h1)
    (hr 1 h1).2 (hgap 1 (by simp)) k).cast (hends 1 (by simp)) (hends 1 (by simp))
  have hW : IsPath (Coupon := Coupon) (pairStrands e (o 1) (c 1) [a, a.flip])
      (((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip m).map (Slice.whisker · [a] [])).map
          (Slice.whisker · ((leftPart (o 1) (c 1).1).map e) ((rightPart (o 1) (c 1).1).map e)))
      (pairStrands e (o 1) (c 1) [a, a.flip]) := by
    have hc' : IsPath (Coupon := Coupon) [a, a.flip]
        ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
          (curlPower a.flip m).map (Slice.whisker · [a] [])) [a, a.flip] := by
      refine IsPath.append (t := [a, a.flip]) ((isPath_curlPower a (-m)).whisker [] [a.flip]) ?_
      simpa using (isPath_curlPower (Coupon := Coupon) a.flip m).whisker [a] []
    simpa [pairStrands] using hc'.whisker ((leftPart (o 1) (c 1).1).map e)
      ((rightPart (o 1) (c 1).1).map e)
  have h' := (h.cast he0 he1).trans ((hT.appendRight hW).appendLeft hC)
  refine ⟨?_, ?_⟩
  · rw [List.map_append]
    exact (hT.appendRight hW).isPath_right
  · rw [List.map_append]
    exact h'

omit [Fintype ι] in
private theorem pairEnds_eq_get : ([a, a.flip].get : Fin 2 → TangleEnd κ) = pairEnds a :=
  funext fun j => by fin_cases j <;> rfl

/-- The ends of other points without legs among them. -/
private theorem levelEnds_empty {o : Level ι} {c : ℝ × ℝ} (ho : IsLevel o)
    (hne : ∀ i, (o i).1.1 ≠ c.1) :
    levelEnds (Sum.elim e ([] : List (TangleEnd κ)).get)
      (Sum.elim o (placed c fun j => j.elim0)) = pairStrands e o c [] := by
  rw [levelEnds_sumElim e _ (ho.sumElim_of_ne ⟨fun j => j.elim0, fun j => j.elim0⟩
    fun _ j => j.elim0) (isBeside_of_lt hne fun _ j => j.elim0)]
  simp [levelEnds, listing, pairStrands, Finset.univ_eq_empty]

/-- A minimum slides along a path of opposed pairs between flat ones. -/
theorem wordIsotopic_cup_levelWord (hγ : ContinuousOn o (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (hP : ContinuousOn P (Icc 0 1)) (hlev : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (o s))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (o s i).1 ≠ c s)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, 4 * ‖(P s j).1‖ < ‖(o s i).1 - c s‖)
    (hopp : ∀ s ∈ Icc (0 : ℝ) 1, IsOpposed (P s 0) (P s 1))
    (hflat : ∀ s ∈ ({0, 1} : Set ℝ), IsFlatPair a (P s 0) (P s 1))
    (hside : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i, frameArg (e i) (o s i).2 ≠ π)
    (hx : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i j, |(P s j).1.1| < |(o s i).1.1 - (c s).1|) :
    WordIsotopic (Coupon := Coupon) (pairStrands e (o 0) (c 0) [])
      (pairStrands e (o 1) (c 1) [a, a.flip])
      (levelWord (Sum.elim e ([] : List (TangleEnd κ)).get)
          (fun s => Sum.elim (o s) (placed (c s) fun j => j.elim0)) 0 1 ++
        [⟨(leftPart (o 1) (c 1).1).map e, .cup a, (rightPart (o 1) (c 1).1).map e⟩])
      (⟨(leftPart (o 0) (c 0).1).map e, .cup a, (rightPart (o 0) (c 0).1).map e⟩ ::
        levelWord (Sum.elim e (pairEnds a)) (fun s => Sum.elim (o s) (placed (c s)
            (P s))) 0 1) := by
  obtain ⟨r, σ, n, m, hrc, hb, hbes, hC, hT, h⟩ :=
    exists_carried (Coupon := Coupon) hγ hc hP hlev hne hn hopp hflat hside hx
  have hv : IsPath (Coupon := Coupon) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hempty : ∀ s ∈ Icc (0 : ℝ) 1, IsFlatBundle (o s) (c s)
      ([] : List (TangleEnd κ)).get fun j => j.elim0 := fun s hs =>
    ⟨hlev s hs, hne s hs, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hbes0 : ∀ s ∈ ({0, 1} : Set ℝ),
      IsBeside (o s) (c s).1 (placed (c s) fun j : Fin ([] : List
          (TangleEnd κ)).length => j.elim0) :=
    fun s hs => isBeside_of_lt (fun i => (hbes s hs).ne i) fun _ j => j.elim0
  have hcar := wordIsotopic_levelWord_carried (e := e) hv (zero_le_one' ℝ) hγ hc
    (b := fun _ j => j.elim0) continuousOn_const (continuousOn_flat hrc) hempty
    (fun u hu => pairEnds_eq_get.symm ▸ hb u hu)
    (hbes0 0 (by simp)) (hbes0 1 (by simp)) (hbes 0 (by simp)) (hbes 1 (by simp))
  have habs := (wordIsotopic_cup_absorb (Coupon := Coupon) a σ n m).whisker
    ((leftPart (o 1) (c 1).1).map e) ((rightPart (o 1) (c 1).1).map e)
  have hcup0 : IsPath (Coupon := Coupon) (pairStrands e (o 0) (c 0) [])
      [⟨(leftPart (o 0) (c 0).1).map e, .cup a, (rightPart (o 0) (c 0).1).map e⟩]
      (pairStrands e (o 0) (c 0) [a, a.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, pairStrands]
  have hB := isPath_levelWord (Coupon := Coupon) (e := Sum.elim e ([] : List (TangleEnd κ)).get)
    (γ := fun s => Sum.elim (o s) (placed (c s) fun j => j.elim0)) zero_le_one
    (continuousOn_sumElim hγ (continuousOn_pi.2 fun j => j.elim0))
    fun s hs => (hlev s hs).sumElim_of_ne ⟨fun j => j.elim0, fun j => j.elim0⟩ fun _ j => j.elim0
  have hB' : ∀ s ∈ ({0, 1} : Set ℝ), levelEnds (Sum.elim e ([] : List (TangleEnd κ)).get)
      (Sum.elim (o s) (placed (c s) fun j => j.elim0)) = pairStrands e (o s) (c s) [] := by
    rintro s (rfl | rfl)
    · exact levelEnds_empty (hlev 0 (left_mem_Icc.2 zero_le_one)) fun i => (hbes 0 (by simp)).ne i
    · exact levelEnds_empty (hlev 1 (right_mem_Icc.2 zero_le_one)) fun i => (hbes 1 (by simp)).ne i
  simp only [hB' 0 (by simp), hB' 1 (by simp)] at hB
  simp only [List.map_cons, List.map_append, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append] at habs hcar
  rw [pairEnds_eq_get] at hcar
  replace hcar := hcar.cast (s' := pairStrands e (o 0) (c 0) [])
    (t' := pairStrands e (o 1) (c 1) [a, a.flip]) (by simp [pairStrands]) (by simp [pairStrands])
  have h₁ := h.appendLeft hcup0
  have h₂ := (habs.cast (s' := pairStrands e (o 1) (c 1) [])
    (t' := pairStrands e (o 1) (c 1) [a, a.flip]) (by simp [pairStrands])
    (by simp [pairStrands])).appendLeft hB
  have h₃ := hcar.appendRight (v := ((List.replicate n (fullTurnWord σ [a, a.flip])).flatten ++
      ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip m).map (Slice.whisker · [a] []))).map
      (Slice.whisker · ((leftPart (o 1) (c 1).1).map e) ((rightPart (o 1) (c 1).1).map e)))
    hT
  simp only [List.map_append, List.cons_append, List.nil_append, List.append_assoc,
    Slice.whisker, List.append_nil] at h₁ h₂ h₃ ⊢
  exact h₂.symm.trans (h₃.trans h₁.symm)

/-- A maximum slides along a path of opposed pairs between flat ones. -/
theorem wordIsotopic_levelWord_cap (hγ : ContinuousOn o (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (hP : ContinuousOn P (Icc 0 1)) (hlev : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (o s))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (o s i).1 ≠ c s)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, 4 * ‖(P s j).1‖ < ‖(o s i).1 - c s‖)
    (hopp : ∀ s ∈ Icc (0 : ℝ) 1, IsOpposed (P s 0) (P s 1))
    (hflat : ∀ s ∈ ({0, 1} : Set ℝ), IsFlatPair a (P s 0) (P s 1))
    (hside : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i, frameArg (e i) (o s i).2 ≠ π)
    (hx : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i j, |(P s j).1.1| < |(o s i).1.1 - (c s).1|) :
    WordIsotopic (Coupon := Coupon) (pairStrands e (o 0) (c 0) [a, a.flip])
      (pairStrands e (o 1) (c 1) [])
      (levelWord (Sum.elim e (pairEnds a)) (fun s => Sum.elim (o s) (placed (c s) (P s))) 0 1 ++
        [⟨(leftPart (o 1) (c 1).1).map e, .cap a, (rightPart (o 1) (c 1).1).map e⟩])
      (⟨(leftPart (o 0) (c 0).1).map e, .cap a, (rightPart (o 0) (c 0).1).map e⟩ ::
        levelWord (Sum.elim e ([] : List (TangleEnd κ)).get)
          (fun s => Sum.elim (o s) (placed (c s) fun j => j.elim0)) 0 1) := by
  obtain ⟨r, σ, n, m, hrc, hb, hbes, hC, -, h⟩ :=
    exists_carried (Coupon := Coupon) hγ hc hP hlev hne hn hopp hflat hside hx
  have hv : IsPath (Coupon := Coupon) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hempty : ∀ s ∈ Icc (0 : ℝ) 1, IsFlatBundle (o s) (c s)
      ([] : List (TangleEnd κ)).get fun j => j.elim0 := fun s hs =>
    ⟨hlev s hs, hne s hs, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hbes0 : ∀ s ∈ ({0, 1} : Set ℝ),
      IsBeside (o s) (c s).1 (placed (c s) fun j : Fin ([] : List
          (TangleEnd κ)).length => j.elim0) :=
    fun s hs => isBeside_of_lt (fun i => (hbes s hs).ne i) fun _ j => j.elim0
  have hcar := wordIsotopic_levelWord_carried (e := e) hv (zero_le_one' ℝ) hγ hc
    (b' := fun _ j => j.elim0) (continuousOn_flat hrc) continuousOn_const
    (fun u hu => pairEnds_eq_get.symm ▸ hb u hu) hempty
    (hbes 0 (by simp)) (hbes 1 (by simp)) (hbes0 0 (by simp)) (hbes0 1 (by simp))
  have habs := (wordIsotopic_absorb_cap (Coupon := Coupon) a σ n m).whisker
    ((leftPart (o 1) (c 1).1).map e) ((rightPart (o 1) (c 1).1).map e)
  have hcap1 : IsPath (Coupon := Coupon) (pairStrands e (o 1) (c 1) [a, a.flip])
      [⟨(leftPart (o 1) (c 1).1).map e, .cap a, (rightPart (o 1) (c 1).1).map e⟩]
      (pairStrands e (o 1) (c 1) []) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, pairStrands]
  simp only [List.map_cons, List.map_append, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.append_assoc, List.cons_append] at habs hcar
  rw [pairEnds_eq_get] at hcar
  replace hcar := hcar.cast (s' := pairStrands e (o 0) (c 0) [a, a.flip])
    (t' := pairStrands e (o 1) (c 1) []) (by simp [pairStrands]) (by simp [pairStrands])
  have h₁ := h.appendRight hcap1
  have h₂ := (habs.cast (s' := pairStrands e (o 1) (c 1) [a, a.flip])
    (t' := pairStrands e (o 1) (c 1) []) (by simp [pairStrands])
    (by simp [pairStrands])).appendLeft hC
  simp only [List.map_append, List.cons_append, List.nil_append, List.append_assoc,
    Slice.whisker, List.append_nil] at h₁ h₂ hcar ⊢
  exact h₁.trans (h₂.trans hcar)

end Pair

namespace Cluster

omit [Fintype ι] in
private theorem IsStandard.gap {g : Event κ Coupon} {C : Cluster g ι} (h : C.IsStandard e)
    {u : ℝ × ℝ} {i : ι} (hu : 4 * ‖u‖ < ‖(C.others i).1 - C.centre‖) :
    |u.1| < |(C.others i).1.1 - C.centre.1| := by
  have h' := norm_fst_le u
  rw [Prod.norm_def ((C.others i).1 - C.centre), Prod.snd_sub, (h.others_axis i).1, h.centre_axis,
    sub_self, norm_zero, max_eq_left (norm_nonneg _), Prod.fst_sub, Real.norm_eq_abs] at hu
  rw [Real.norm_eq_abs] at h'
  linarith [abs_nonneg ((C.others i).1.1 - C.centre.1)]

omit [Fintype ι] in
private theorem IsStandard.frameArg_others {g : Event κ Coupon} {C : Cluster g ι}
    (h : C.IsStandard e) (i : ι) : frameArg (e i) (C.others i).2 ≠ π := by
  rw [(h.others_axis i).2]
  exact frameArg_drawnFrame_ne_pi _

omit [Fintype ι] in
private theorem placed_elim0 {c : ℝ × ℝ} (b : Level (Fin 0)) :
    (placed c fun j : Fin 0 => j.elim0) = placed c b := funext fun j => j.elim0

/-- Paths of minima between standard ones slide through the padded word. -/
theorem wordIsotopic_slide_minimum {γ : ℝ → Cluster (Coupon := Coupon) (Event.minimum a) ι}
    (hγ : ContinuousOn γ (Icc 0 1)) (hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid)
    (h0 : (γ 0).IsStandard e) (h1 : (γ 1).IsStandard e) :
    WordIsotopic (levelEnds (belowEnd e _) (γ 0).belowLevel)
      (levelEnds (aboveEnd e _) (γ 1).aboveLevel)
      (levelWord (belowEnd e _) (fun s => (γ s).belowLevel) 0 1 ++ (γ 1).paddedWord e)
      ((γ 0).paddedWord e ++ levelWord (aboveEnd e _) (fun s => (γ s).aboveLevel) 0 1) := by
  have hends : ∀ s ∈ ({0, 1} : Set ℝ), (γ s).IsStandard e := by
    rintro s (rfl | rfl)
    exacts [h0, h1]
  have hflat : ∀ s ∈ ({0, 1} : Set ℝ), IsFlatPair a ((γ s).above ⟨0, Nat.two_pos⟩)
      ((γ s).above ⟨1, Nat.one_lt_two⟩) := fun s hs =>
    ⟨((hends s hs).above_axis _).1, ((hends s hs).above_axis _).1,
      (hends s hs).strictMono_above (show (⟨0, Nat.two_pos⟩ :
        Fin (Event.minimum (Coupon := Coupon) a).tgt.length) < ⟨1, Nat.one_lt_two⟩ from
          Nat.one_pos),
      ((hends s hs).above_axis _).2, ((hends s hs).above_axis _).2⟩
  have h := wordIsotopic_cup_levelWord (Coupon := Coupon) (e := e) (a := a)
    (o := fun s => (γ s).others) (c := fun s => (γ s).centre)
    (P := fun s => ((γ s).above : Level (Fin 2)))
    (continuous_fst.comp_continuousOn hγ)
    ((continuous_fst.comp continuous_snd).comp_continuousOn hγ)
    (((continuous_snd.comp continuous_snd).comp continuous_snd).comp_continuousOn hγ)
    (fun s hs => (hv s hs).isLevel_others) (fun s hs => (hv s hs).ne_centre)
    (fun s hs i j => (hv s hs).near_above i j) (fun s hs => (hv s hs).shaped.isOpposed) hflat
    (fun s hs => (hends s hs).frameArg_others)
    (fun s hs i j => (hends s hs).gap ((hends s hs).near_above i j))
  have e₁ : (fun s => Sum.elim (γ s).others (placed (γ s).centre fun j : Fin 0 => j.elim0)) =
      fun s => (γ s).belowLevel := funext fun s => congrArg _ (placed_elim0 (γ s).below)
  have e₂ : (Sum.elim e (pairEnds a) : ι ⊕ Fin 2 → TangleEnd κ) =
      aboveEnd e (Event.minimum (Coupon := Coupon) a) := congrArg _ pairEnds_eq_get.symm
  rw [e₂] at h
  erw [e₁] at h
  have hpad : ∀ s, (γ s).paddedWord e = [⟨(leftPart (γ s).others (γ s).centre.1).map e, .cup a,
      (rightPart (γ s).others (γ s).centre.1).map e⟩] := fun s => by
    simp [paddedWord, Event.drawnWord, Slice.whisker, leftEnds, rightEnds, leftPart, rightPart]
  rw [hpad, hpad]
  exact h.cast (by rw [h0.levelEnds_belowLevel, List.append_assoc]; rfl)
    (by rw [h1.levelEnds_aboveLevel, List.append_assoc]; rfl)

/-- Paths of maxima between standard ones slide through the padded word. -/
theorem wordIsotopic_slide_maximum {γ : ℝ → Cluster (Coupon := Coupon) (Event.maximum a) ι}
    (hγ : ContinuousOn γ (Icc 0 1)) (hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid)
    (h0 : (γ 0).IsStandard e) (h1 : (γ 1).IsStandard e) :
    WordIsotopic (levelEnds (belowEnd e _) (γ 0).belowLevel)
      (levelEnds (aboveEnd e _) (γ 1).aboveLevel)
      (levelWord (belowEnd e _) (fun s => (γ s).belowLevel) 0 1 ++ (γ 1).paddedWord e)
      ((γ 0).paddedWord e ++ levelWord (aboveEnd e _) (fun s => (γ s).aboveLevel) 0 1) := by
  have hends : ∀ s ∈ ({0, 1} : Set ℝ), (γ s).IsStandard e := by
    rintro s (rfl | rfl)
    exacts [h0, h1]
  have hflat : ∀ s ∈ ({0, 1} : Set ℝ), IsFlatPair a ((γ s).below ⟨0, Nat.two_pos⟩)
      ((γ s).below ⟨1, Nat.one_lt_two⟩) := fun s hs =>
    ⟨((hends s hs).below_axis _).1, ((hends s hs).below_axis _).1,
      (hends s hs).strictMono_below (show (⟨0, Nat.two_pos⟩ :
        Fin (Event.maximum (Coupon := Coupon) a).src.length) < ⟨1, Nat.one_lt_two⟩ from
          Nat.one_pos),
      ((hends s hs).below_axis _).2, ((hends s hs).below_axis _).2⟩
  have h := wordIsotopic_levelWord_cap (Coupon := Coupon) (e := e) (a := a)
    (o := fun s => (γ s).others) (c := fun s => (γ s).centre)
    (P := fun s => ((γ s).below : Level (Fin 2)))
    (continuous_fst.comp_continuousOn hγ)
    ((continuous_fst.comp continuous_snd).comp_continuousOn hγ)
    (((continuous_fst.comp continuous_snd).comp continuous_snd).comp_continuousOn hγ)
    (fun s hs => (hv s hs).isLevel_others) (fun s hs => (hv s hs).ne_centre)
    (fun s hs i j => (hv s hs).near_below i j) (fun s hs => (hv s hs).shaped.isOpposed) hflat
    (fun s hs => (hends s hs).frameArg_others)
    (fun s hs i j => (hends s hs).gap ((hends s hs).near_below i j))
  have e₁ : (fun s => Sum.elim (γ s).others (placed (γ s).centre fun j : Fin 0 => j.elim0)) =
      fun s => (γ s).aboveLevel := funext fun s => congrArg _ (placed_elim0 (γ s).above)
  have e₂ : (Sum.elim e (pairEnds a) : ι ⊕ Fin 2 → TangleEnd κ) =
      belowEnd e (Event.maximum (Coupon := Coupon) a) := congrArg _ pairEnds_eq_get.symm
  rw [e₂] at h
  erw [e₁] at h
  have hpad : ∀ s, (γ s).paddedWord e = [⟨(leftPart (γ s).others (γ s).centre.1).map e, .cap a,
      (rightPart (γ s).others (γ s).centre.1).map e⟩] := fun s => by
    simp [paddedWord, Event.drawnWord, Slice.whisker, leftEnds, rightEnds, leftPart, rightPart]
  rw [hpad, hpad]
  exact h.cast (by rw [h0.levelEnds_belowLevel, List.append_assoc]; rfl)
    (by rw [h1.levelEnds_aboveLevel, List.append_assoc]; rfl)

end Cluster

end Canon.Skein.RibbonLevel

end
