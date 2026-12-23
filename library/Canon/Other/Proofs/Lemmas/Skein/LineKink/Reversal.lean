import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families

/-!
# One family from a turn of the framing to a kink

The deformations of the kink with vertical framing into the axis with one full turn are joined to
one family, run backwards and, by the reflection in the height, given for both senses of the turn.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.LineKink

/-- The family does not change before the time `0` and after the time `1`. -/
def IsSettled (β : ℝ × ℝ → Space × Space) : Prop :=
  (∀ s ≤ 0, ∀ σ, β (s, σ) = β (0, σ)) ∧ ∀ s, 1 ≤ s → ∀ σ, β (s, σ) = β (1, σ)

/-- The first family, then the second. -/
def joinFamily (β β' : ℝ × ℝ → Space × Space) (p : ℝ × ℝ) : Space × Space :=
  if p.1 < 1 / 2 then β (3 * p.1, p.2) else β' (3 * p.1 - 2, p.2)

variable {β β' : ℝ × ℝ → Space × Space}

/-- Two settled local families that follow each other join to one. -/
theorem IsLocalFamily.join (hβ : IsLocalFamily β) (hβ' : IsLocalFamily β') (h : IsSettled β)
    (h' : IsSettled β') (e : ∀ σ, β (1, σ) = β' (0, σ)) : IsLocalFamily (joinFamily β β') where
  smooth := by
    have hs1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => β (3 * p.1, p.2) :=
      hβ.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
    have hs2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => β' (3 * p.1 - 2, p.2) :=
      hβ'.smooth.comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd)
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    rcases lt_trichotomy p.1 (1 / 2) with hp | hp | hp
    · refine hs1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.tendsto p).eventually (eventually_lt_nhds hp)] with q hq
      exact if_pos hq
    · refine hs1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.tendsto p).eventually
        (Ioo_mem_nhds (show (1 / 3 : ℝ) < p.1 by linarith)
          (show p.1 < 2 / 3 by linarith))] with q hq
      rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
      · exact if_pos hq'
      · rw [joinFamily, if_neg (not_lt.2 hq'), h'.1 _ (by linarith [hq.2]), ← e,
          ← h.2 (3 * q.1) (by linarith)]
    · refine hs2.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.tendsto p).eventually (eventually_gt_nhds hp)] with q hq
      exact if_neg (not_lt.2 hq.le)
  standard s σ hσ := by
    unfold joinFamily
    split_ifs
    exacts [hβ.standard (3 * s) σ hσ, hβ'.standard (3 * s - 2) σ hσ]
  mem_box s σ hσ := by
    unfold joinFamily
    split_ifs
    exacts [hβ.mem_box (3 * s) σ hσ, hβ'.mem_box (3 * s - 2) σ hσ]
  injective s a b hab := by
    rcases lt_or_ge s (1 / 2) with hs | hs
    · simp only [joinFamily, if_pos hs] at hab
      exact hβ.injective (3 * s) a b hab
    · simp only [joinFamily, if_neg (not_lt.2 hs)] at hab
      exact hβ'.injective (3 * s - 2) a b hab
  independent s σ := by
    rcases lt_or_ge s (1 / 2) with hs | hs
    · simp only [joinFamily, if_pos hs]
      exact hβ.independent (3 * s) σ
    · simp only [joinFamily, if_neg (not_lt.2 hs)]
      exact hβ'.independent (3 * s - 2) σ

/-- The joined family is settled. -/
lemma IsSettled.join (h : IsSettled β) (h' : IsSettled β') : IsSettled (joinFamily β β') := by
  refine ⟨fun s hs σ => ?_, fun s hs σ => ?_⟩
  · simp only [joinFamily]
    rw [if_pos (by linarith), if_pos (by norm_num), h.1 _ (by linarith), mul_zero]
  · simp only [joinFamily]
    rw [if_neg (by linarith), if_neg (by norm_num), h'.2 _ (by linarith),
      h'.2 (3 * 1 - 2) (by norm_num)]

/-- The first time of the joined family. -/
lemma joinFamily_zero (σ : ℝ) : joinFamily β β' (0, σ) = β (0, σ) := by
  simp [joinFamily]

/-- The last time of the joined family. -/
lemma joinFamily_one (σ : ℝ) : joinFamily β β' (1, σ) = β' (1, σ) := by
  norm_num [joinFamily]

/-- From the kink with vertical framing to the axis with one full turn. -/
def kinkToTurn : ℝ × ℝ → Space × Space :=
  joinFamily (joinFamily (joinFamily (joinFamily kinkRaise kinkTurn) kinkStraighten) kinkFlatten)
    turnFrame

/-- The family from the kink to the turn is a local family, begins with vertical framing and ends
with the turned axis. -/
theorem kinkToTurn_spec : IsLocalFamily kinkToTurn ∧
    (∀ σ, (kinkToTurn (0, σ)).2 = vertical) ∧
    ∀ σ, kinkToTurn (1, σ) = (axis σ, twistFrame (oneTurn σ)) := by
  have s1 : IsSettled kinkRaise := ⟨fun s hs σ => by
    simp [kinkRaise, smoothTransition.zero_of_nonpos hs], fun s hs σ => by
    simp [kinkRaise, smoothTransition.one_of_one_le hs]⟩
  have s2 : IsSettled kinkTurn := ⟨fun s hs σ => by
    simp [kinkTurn, smoothTransition.zero_of_nonpos hs], fun s hs σ => by
    simp [kinkTurn, smoothTransition.one_of_one_le hs]⟩
  have s3 : IsSettled kinkStraighten := ⟨fun s hs σ => by
    simp [kinkStraighten, straightenVel, smoothTransition.zero_of_nonpos hs], fun s hs σ => by
    simp [kinkStraighten, straightenVel, smoothTransition.one_of_one_le hs]⟩
  have s4 : IsSettled kinkFlatten := ⟨fun s hs σ => by
    simp [kinkFlatten, smoothTransition.zero_of_nonpos hs], fun s hs σ => by
    simp [kinkFlatten, smoothTransition.one_of_one_le hs]⟩
  have s5 : IsSettled turnFrame := ⟨fun s hs σ => by
    simp [turnFrame, smoothTransition.zero_of_nonpos hs], fun s hs σ => by
    simp [turnFrame, smoothTransition.one_of_one_le hs]⟩
  have h1 := isLocalFamily_kinkRaise.join isLocalFamily_kinkTurn s1 s2 fun σ => by
    simp [kinkRaise, kinkTurn, smoothTransition.zero, smoothTransition.one]
  have h2 := h1.join isLocalFamily_kinkStraighten (s1.join s2) s3 fun σ => by
    have e : straightenVel 0 σ = slantVel σ := by
      ext i; fin_cases i <;> simp [straightenVel, smoothTransition.zero]
    rw [joinFamily_one]
    simp [kinkTurn, kinkStraighten, smoothTransition.zero, smoothTransition.one, e, vertical_eq]
  have h3 := h2.join isLocalFamily_kinkFlatten ((s1.join s2).join s3) s4 fun σ => by
    rw [joinFamily_one]
    simp [kinkStraighten, kinkFlatten, straightenVel, smoothTransition.zero, smoothTransition.one]
  have h4 := h3.join isLocalFamily_turnFrame (((s1.join s2).join s3).join s4) s5 fun σ => by
    rw [joinFamily_one]
    simp [kinkFlatten, turnFrame, carried, smoothTransition.zero, smoothTransition.one]
  refine ⟨h4, fun σ => ?_, fun σ => ?_⟩
  · simp [kinkToTurn, joinFamily_zero, kinkRaise]
  · simp [kinkToTurn, joinFamily_one, turnFrame, smoothTransition.one, boxPt_axis]

/-- The reflection in the height. -/
def flipUp (p : Space) : Space := !₂[p 0, p 1, -p 2]

@[simp] lemma flipUp_zero (p : Space) : flipUp p 0 = p 0 := rfl

@[simp] lemma flipUp_one (p : Space) : flipUp p 1 = p 1 := rfl

@[simp] lemma flipUp_two (p : Space) : flipUp p 2 = -p 2 := rfl

/-- The reflected family, with the framing reversed. -/
theorem IsLocalFamily.flip (hβ : IsLocalFamily β) :
    IsLocalFamily fun p => (flipUp (β p).1, -flipUp (β p).2) where
  smooth := by
    have hc : ∀ {f : ℝ × ℝ → Space}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => flipUp (f p) :=
      fun hf => contDiff_euclidean.2 fun j => by
        have h := contDiff_euclidean.1 hf
        fin_cases j
        exacts [h 0, h 1, (h 2).neg]
    exact (hc hβ.smooth.fst).prodMk (hc hβ.smooth.snd).neg
  standard s σ hσ := by
    rw [hβ.standard s σ hσ]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [axis, vertical]
  mem_box s σ hσ i := by
    have := hβ.mem_box s σ hσ i
    fin_cases i <;> simpa using this
  injective s a b e := by
    refine hβ.injective s a b ?_
    ext i
    fin_cases i
    · simpa using congrArg (fun p : Space => p 0) e
    · simpa using congrArg (fun p : Space => p 1) e
    · simpa using congrArg (fun p : Space => p 2) e
  independent s σ := by
    have hd : HasDerivAt (fun u => (β (s, u)).1) (deriv (fun u => (β (s, u)).1) σ) σ :=
      (((hβ.smooth.fst).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        σ).hasDerivAt
    have hc : ∀ j : Fin 3, HasDerivAt (fun u => (β (s, u)).1 j)
        (deriv (fun u => (β (s, u)).1) σ j) σ := fun j =>
      (EuclideanSpace.proj j (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt σ hd
    have hf : HasDerivAt (fun u => flipUp (β (s, u)).1)
        (flipUp (deriv (fun u => (β (s, u)).1) σ)) σ := hasDerivAt_of_coords fun j => by
      fin_cases j
      exacts [hc 0, hc 1, (hc 2).neg]
    rw [hf.deriv, LinearIndependent.pair_iff]
    intro a b e
    have e0 := congrArg (fun p : Space => p 0) e
    have e1 := congrArg (fun p : Space => p 1) e
    have e2 := congrArg (fun p : Space => p 2) e
    simp at e0 e1 e2
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (hβ.independent s σ) a (-b) (by
      ext i; fin_cases i <;> simp <;> linarith)
    exact ⟨ha, neg_eq_zero.1 hb⟩

/-- The sense of a turn as a sign. -/
def turnSign (b : Bool) : ℝ := bif b then 1 else -1

/-- For either sense of one full turn a local family leads from the turned axis to a curve with
vertical framing. -/
theorem exists_turn_family (b : Bool) : ∃ β : ℝ × ℝ → Space × Space, IsLocalFamily β ∧
    (∀ σ, β (0, σ) = (axis σ, twistFrame (turnSign b * oneTurn σ))) ∧
    ∀ σ, (β (1, σ)).2 = vertical := by
  obtain ⟨hβ, h0, h1⟩ := kinkToTurn_spec
  have hr : IsLocalFamily fun p : ℝ × ℝ => kinkToTurn (1 - p.1, p.2) :=
    { smooth := hβ.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
      standard := fun s σ h => hβ.standard _ σ h
      mem_box := fun s σ h => hβ.mem_box _ σ h
      injective := fun s => hβ.injective (1 - s)
      independent := fun s => hβ.independent (1 - s) }
  cases b
  · refine ⟨_, hr.flip, fun σ => ?_, fun σ => ?_⟩
    · simp only [sub_zero, h1]
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [axis, twistFrame, turnSign]
    · simp only [sub_self, h0]
      ext i; fin_cases i <;> simp [vertical]
  · refine ⟨_, hr, fun σ => ?_, fun σ => ?_⟩
    · simp [turnSign, h1]
    · simp [h0]

end Canon.Skein.LineKink
