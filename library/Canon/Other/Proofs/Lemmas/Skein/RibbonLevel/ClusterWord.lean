import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Cluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath

/-!
# The levels and ends of a cluster

The levels just below and just above a valid cluster are levels, and at a standard cluster their
ends are those of the event between the ends of the other points. So a word of a cluster leads
from the ends just below to those just above.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsValid.isLevel_belowLevel`: the level below is a level.
* `Canon.Skein.RibbonLevel.Cluster.IsWord.isPath`: the ends of a word of a cluster.
* `Canon.Skein.RibbonLevel.wordIsotopic_levelWord_reverse_append`: back and forth is trivial.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- A path of levels run backwards and then forwards has a trivial word. -/
theorem wordIsotopic_levelWord_reverse_append [Fintype ι] (e : ι → TangleEnd κ) {γ : ℝ → Level ι}
    {p q : ℝ} (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q)) (h : ∀ s ∈ Icc p q, IsLevel (γ s)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ q)) (levelEnds e (γ q))
      (levelWord e (fun s => γ (p + q - s)) p q ++ levelWord e γ p q) [] := by
  have hmem : MapsTo (fun s => p + q - s) (Icc p q) (Icc p q) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hr : ContinuousOn (fun s => γ (p + q - s)) (Icc p q) :=
    hγ.comp (continuousOn_const.sub continuousOn_id) hmem
  have hm : MapsTo (fun x : ℝ × ℝ => max (p + q - x.1) x.2) (Icc p q ×ˢ Icc p q) (Icc p q) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    exact ⟨le_max_of_le_right hu.1, max_le (hmem hs).2 hu.2⟩
  have hH : ContinuousOn (fun x : ℝ × ℝ => γ (max (p + q - x.1) x.2)) (Icc p q ×ˢ Icc p q) :=
    hγ.comp (by fun_prop) hm
  have hq : ContinuousOn (fun _ : ℝ => γ q) (Icc p q) := continuousOn_const
  have hlq : ∀ s ∈ Icc p q, IsLevel ((fun _ : ℝ => γ q) s) := fun _ _ => h q (right_mem_Icc.2 hpq)
  have hwc := isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq hq hlq
  have key := wordIsotopic_square (Coupon := Coupon) (e := e) hpq hpq hH (fun x hx => h _ (hm hx))
    ((isLevelWord_levelWord hpq hr fun s hs => h _ (hmem hs)).congr fun s hs => by
      simp [max_eq_left (hmem hs).1])
    ((isLevelWord_levelWord hpq hγ h).congr fun u hu => by simp [max_eq_right hu.1])
    (hwc.congr fun u hu => by simp [max_eq_left hu.2])
    (hwc.congr fun s hs => by simp [max_eq_right (hmem hs).2])
  simp only [add_sub_cancel_right, max_eq_left hpq, max_eq_right hpq,
    show p + q - p = q by ring] at key
  have hn := wordIsotopic_nil_of_const hwc (hlq p (left_mem_Icc.2 hpq)) (fun _ _ => rfl)
  exact key.trans (hn.append hn)

namespace Cluster

variable {g : Event κ Coupon} {C : Cluster g ι}

/-- The framing of a drawing is not zero. -/
theorem _root_.Canon.Skein.RibbonLevel.drawnFrame_ne_zero (a : TangleEnd κ) :
    drawnFrame a ≠ 0 := by
  cases h : a.2 <;> simp [drawnFrame, h]

/-- The framings of the legs of a turning do not vanish. -/
theorem _root_.Canon.Skein.RibbonLevel.IsTurn.snd_ne_zero {p q : (ℝ × ℝ) × (ℝ × ℝ)}
    (h : IsTurn p q) : p.2 ≠ 0 ∧ q.2 ≠ 0 := by
  obtain ⟨-, hdet, h⟩ := h
  constructor <;> intro h₀ <;> rcases h with h | h
  · exact h (by simp [h₀, planeDet])
  · simp [h₀] at h
  · exact h (by rw [hdet]; simp [h₀, planeDet])
  · simp [h₀] at h

/-- The legs of a shaped event differ in place and their framings do not vanish. -/
theorem _root_.Canon.Skein.RibbonLevel.Event.IsShaped.isLevel :
    ∀ {g : Event κ Coupon} {b : Level (Fin g.src.length)} {c : Level (Fin g.tgt.length)},
      g.IsShaped b c → IsLevel b ∧ IsLevel c := by
  rintro (a | a | a | x) b c h
  · have : Subsingleton (Fin (Event.pass (Coupon := Coupon) a).src.length) :=
      inferInstanceAs (Subsingleton (Fin 1))
    have : Subsingleton (Fin (Event.pass (Coupon := Coupon) a).tgt.length) :=
      inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨⟨fun i j _ => Subsingleton.elim i j, fun i => ?_⟩,
      fun i j _ => Subsingleton.elim i j, fun i => ?_⟩
    · rw [Subsingleton.elim i ⟨0, Nat.one_pos⟩]
      exact fun h₀ => h (h₀ ▸ left_mem_segment ℝ _ _)
    · rw [Subsingleton.elim i ⟨0, Nat.one_pos⟩]
      exact fun h₀ => h (h₀ ▸ right_mem_segment ℝ _ _)
  · refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
    · rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ e <;>
        first
        | rfl | (simp [Event.tgt] at hi hj; done) | exact absurd e h.1 | exact absurd e.symm h.1
    · rintro ⟨_ | _ | _, hi⟩
      exacts [h.snd_ne_zero.1, h.snd_ne_zero.2, absurd hi (by simp [Event.tgt])]
  · refine ⟨⟨?_, ?_⟩, fun i => i.elim0, fun i => i.elim0⟩
    · rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ e <;>
        first
        | rfl | (simp [Event.src] at hi hj; done) | exact absurd e h.1 | exact absurd e.symm h.1
    · rintro ⟨_ | _ | _, hi⟩
      exacts [h.snd_ne_zero.1, h.snd_ne_zero.2, absurd hi (by simp [Event.src])]
  · obtain ⟨hb, hc, hb', hc'⟩ := h
    exact ⟨⟨fun i j e => hb.injective (congrArg Prod.fst e),
      fun i => by rw [hb' i]; exact drawnFrame_ne_zero _⟩,
      fun i j e => hc.injective (congrArg Prod.fst e),
      fun i => by rw [hc' i]; exact drawnFrame_ne_zero _⟩

private theorem isLevel_sumElim {n : ℕ} {b : Level (Fin n)} (ho : IsLevel C.others)
    (hb : IsLevel b) (hn : ∀ i j, 4 * ‖(b j).1‖ < ‖(C.others i).1 - C.centre‖) :
    IsLevel (Sum.elim C.others fun j => (C.centre + (b j).1, (b j).2)) := by
  have key : ∀ i j, (C.others i).1 ≠ C.centre + (b j).1 := fun i j e => by
    have := hn i j
    rw [e, add_sub_cancel_left] at this
    linarith [norm_nonneg (b j).1]
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (ho.1 e)
    · exact absurd e (key i j)
    · exact absurd e.symm (key j i)
    · exact congrArg Sum.inr (hb.1 (add_left_cancel e))
  · rintro (i | i)
    exacts [ho.2 i, hb.2 i]

/-- The level just below a valid cluster is a level. -/
theorem IsValid.isLevel_belowLevel (h : C.IsValid) : IsLevel C.belowLevel :=
  isLevel_sumElim h.isLevel_others h.shaped.isLevel.1 h.near_below

/-- The level just above a valid cluster is a level. -/
theorem IsValid.isLevel_aboveLevel (h : C.IsValid) : IsLevel C.aboveLevel :=
  isLevel_sumElim h.isLevel_others h.shaped.isLevel.2 h.near_above

theorem continuous_belowLevel : Continuous (belowLevel : Cluster g ι → _) :=
  continuous_pi fun i => by
    rcases i with i | i <;> simp only [belowLevel, others, centre, below, Sum.elim_inl,
      Sum.elim_inr] <;> fun_prop

theorem continuous_aboveLevel : Continuous (aboveLevel : Cluster g ι → _) :=
  continuous_pi fun i => by
    rcases i with i | i <;> simp only [aboveLevel, others, centre, above, Sum.elim_inl,
      Sum.elim_inr] <;> fun_prop

variable [Fintype ι] {e : ι → TangleEnd κ}

private theorem levelEnds_sumElim {n : ℕ} {b : Level (Fin n)} (hC : C.IsStandard e)
    (hb : IsLevel (Sum.elim C.others fun j => (C.centre + (b j).1, (b j).2)))
    (hax : ∀ j, (b j).1.2 = 0) (hmono : StrictMono fun j => (b j).1.1)
    (hn : ∀ i j, 4 * ‖(b j).1‖ < ‖(C.others i).1 - C.centre‖) (f : Fin n → TangleEnd κ) :
    levelEnds (Sum.elim e f) (Sum.elim C.others fun j => (C.centre + (b j).1, (b j).2)) =
      C.leftEnds e ++ List.ofFn f ++ C.rightEnds e := by
  have hgap : ∀ i j, |(b j).1.1| < |(C.others i).1.1 - C.centre.1| := fun i j => by
    have h := hn i j
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, hax,
      (hC.others_axis i).1, hC.centre_axis, abs_zero, sub_zero,
      max_eq_left (abs_nonneg ((b j).1.1)),
      max_eq_left (abs_nonneg ((C.others i).1.1 - C.centre.1))] at h
    linarith [abs_nonneg ((b j).1.1)]
  set P : ι → Bool := fun i => decide ((C.others i).1.1 < C.centre.1) with hP
  set Q : ι → Bool := fun i => decide (C.centre.1 < (C.others i).1.1) with hQ
  have hne : ∀ i, (C.others i).1.1 ≠ C.centre.1 := fun i e' =>
    hC.ne_centre i (Prod.ext e' ((hC.others_axis i).1.trans hC.centre_axis.symm))
  rw [levelEnds, listing_eq _ hb (l := ((listing C.others).filter P).map Sum.inl ++
    (List.finRange n).map Sum.inr ++ ((listing C.others).filter Q).map Sum.inl)]
  · simp [leftEnds, rightEnds, List.ofFn_eq_map, hP, hQ, Function.comp_def]
  · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact ((nodup_listing _).filter _).map Sum.inl_injective
    · exact (List.nodup_finRange n).map Sum.inr_injective
    · simp
    · exact ((nodup_listing _).filter _).map Sum.inl_injective
    · simp only [List.mem_append, List.mem_map, List.mem_filter, hP, hQ, decide_eq_true_eq]
      rintro _ (⟨i, ⟨-, hi⟩, rfl⟩ | ⟨i, -, rfl⟩) _ ⟨j, ⟨-, hj⟩, rfl⟩ he
      · exact hi.not_gt (Sum.inl_injective he ▸ hj)
      · simp at he
  · rintro (i | j)
    · rcases (hne i).lt_or_gt with h | h <;> simp [hP, hQ, h, mem_listing]
    · simp
  · have hl : ∀ i j, (C.others i).1.1 < C.centre.1 →
        (C.others i).1.1 < C.centre.1 + (b j).1.1 := fun i j h => by
      have h' := hgap i j
      rw [abs_of_neg (by linarith : (C.others i).1.1 - C.centre.1 < 0)] at h'
      linarith [neg_abs_le (b j).1.1]
    have hr : ∀ i j, C.centre.1 < (C.others i).1.1 →
        C.centre.1 + (b j).1.1 < (C.others i).1.1 := fun i j h => by
      have h' := hgap i j
      rw [abs_of_pos (by linarith : 0 < (C.others i).1.1 - C.centre.1)] at h'
      linarith [le_abs_self (b j).1.1]
    simp only [List.pairwise_append, List.pairwise_map, List.mem_append, List.mem_map,
      List.mem_filter, hP, hQ, decide_eq_true_eq]
    refine ⟨⟨((pairwise_listing _).filter _).imp fun h => h,
      (List.pairwise_lt_finRange n).imp fun h => ?_, ?_⟩,
      ((pairwise_listing _).filter _).imp fun h => h, ?_⟩
    · simp [leftOf, hmono h]
    · rintro _ ⟨i, ⟨-, hi⟩, rfl⟩ _ ⟨j, -, rfl⟩
      simp [leftOf, hl i j hi]
    · rintro _ (⟨i, ⟨-, hi⟩, rfl⟩ | ⟨j, -, rfl⟩) _ ⟨k, ⟨-, hk⟩, rfl⟩
      · simp [leftOf, hi.trans hk]
      · simp [leftOf, hr k j hk]

/-- The ends below a standard cluster. -/
theorem IsStandard.levelEnds_belowLevel (h : C.IsStandard e) :
    levelEnds (belowEnd e g) C.belowLevel = C.leftEnds e ++ g.src ++ C.rightEnds e := by
  simpa [belowLevel, belowEnd] using levelEnds_sumElim h h.toIsValid.isLevel_belowLevel
    (fun j => (h.below_axis j).1) h.strictMono_below h.near_below g.src.get

/-- The ends above a standard cluster. -/
theorem IsStandard.levelEnds_aboveLevel (h : C.IsStandard e) :
    levelEnds (aboveEnd e g) C.aboveLevel = C.leftEnds e ++ g.tgt ++ C.rightEnds e := by
  simpa [aboveLevel, aboveEnd] using levelEnds_sumElim h h.toIsValid.isLevel_aboveLevel
    (fun j => (h.above_axis j).1) h.strictMono_above h.near_above g.tgt.get

/-- The padded word of a standard cluster leads from the ends below to those above. -/
theorem IsStandard.isPath_paddedWord (h : C.IsStandard e) :
    IsPath (levelEnds (belowEnd e g) C.belowLevel) (C.paddedWord e)
      (levelEnds (aboveEnd e g) C.aboveLevel) := by
  rw [h.levelEnds_belowLevel, h.levelEnds_aboveLevel]
  simpa [paddedWord] using g.isPath_drawnWord.whisker (C.leftEnds e) (C.rightEnds e)

/-- A word of a cluster leads from the ends below it to those above it. -/
theorem IsWord.isPath {w : List (Slice κ Coupon)} (h : C.IsWord e w) :
    IsPath (levelEnds (belowEnd e g) C.belowLevel) w
      (levelEnds (aboveEnd e g) C.aboveLevel) := by
  obtain ⟨γ, hγ, hv, rfl, h₁, rfl⟩ := h
  have hm : MapsTo (fun s => (1 : ℝ) - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ha := isPath_levelWord (Coupon := Coupon) (e := aboveEnd e g) zero_le_one
    ((continuous_aboveLevel.comp_continuousOn hγ).comp (by fun_prop) hm)
    fun s hs => (hv _ (hm hs)).isLevel_aboveLevel
  simp only [Function.comp_apply, sub_zero, sub_self] at ha
  exact ((isPath_levelWord zero_le_one (continuous_belowLevel.comp_continuousOn hγ)
    fun s hs => (hv s hs).isLevel_belowLevel).append h₁.isPath_paddedWord).append ha

end Cluster

end Canon.Skein.RibbonLevel

end
