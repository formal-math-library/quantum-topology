import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Oval
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Zigzag

/-!
# A state with a smoothed crossing below it

Four strands carrying one of the two crossingless states, with a crossing of two neighbours
smoothed into arches below it, give the state that pairs those neighbours, times the factor of a
circle if that was the state.

## Main results

* `Canon.Skein.PlanePicture.exists_smoothed_state`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity

lemma upperState_zero :
    upperState 0 = range (cap (-(1 / 2)) 1 3) ∪ range (cap (3 / 2) 1 3) := by
  ext w
  simp [upperState, stateCap, capCentre, capWidth, capHeight, Fin.exists_fin_two]

lemma upperState_one :
    upperState 1 = range (cap (1 / 2) 1 3) ∪ range (cap (1 / 2) 3 5) := by
  ext w
  simp [upperState, stateCap, capCentre, capWidth, capHeight, Fin.exists_fin_two]

/-- Two caps, one inside the other, moved up together. -/
theorem exists_isIsotopic_raise_pair {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, shadow x.proj ∉ box (-(5 / 4)) (9 / 4) (-(13 / 8)) (21 / 4))
    {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint ''
      ((range (cap (1 / 2) 1 0) ∪ range (cap (1 / 2) 3 2)) ∩ upperRegion)) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = R ∪ framedPoint ''
      ((range (cap (1 / 2) 1 3) ∪ range (cap (1 / 2) 3 5)) ∩ upperRegion) ∧ L.IsIsotopic L' := by
  let h : Bool → ℝ → ℝ := fun b s => cond b 2 0 + 3 * Real.smoothTransition s
  let k : Bool → ℝ := fun b => cond b 3 1
  have hh : ∀ b s, 0 ≤ h b s := fun b s => by
    have := Real.smoothTransition.nonneg s
    cases b <;> simp [h] <;> linarith
  have hk : ∀ b, 0 < k b := fun b => by cases b <;> norm_num [k]
  have hle : ∀ {b s u}, 1 / 2 ≤ |u| → (cap (1 / 2) (k b) (h b s) u).im ≤ h b s - |u| := by
    intro b s u hu
    rw [(cap_side hu).2]
    nlinarith [hh b s, show plateau u ≤ 1 from Real.smoothTransition.le_one _]
  have hne : ∀ s u v, cap (1 / 2) 1 (h false s) u ≠ cap (1 / 2) 3 (h true s) v := fun s u v e => by
    have hu : |(cap (1 / 2) 1 (h false s) u).re - 1 / 2| ≤ 1 / 2 := by
      simpa [cap] using abs_shoulder_le u
    rw [e] at hu
    rcases lt_or_ge |v| (1 / 2) with hv | hv
    · have h1 := (cap_core (c := 1 / 2) (h := h true s) (by norm_num : (0 : ℝ) < 3) hv).2.1
      rw [← e] at h1
      rcases lt_or_ge |u| (1 / 2) with hu' | hu'
      · have h2 := (cap_core (c := 1 / 2) (h := h false s) one_pos hu').2.2
        simp [h] at h1 h2
        linarith
      · have h2 := hle (b := false) (s := s) hu'
        simp [h, k] at h1 h2
        linarith
    · rw [(cap_side hv).1] at hu
      norm_num at hu
  obtain ⟨L', hL', hiso⟩ := exists_isIsotopic_picture (ι := Bool) (per := fun _ => 0)
    (c := fun b s => cap (1 / 2) (k b) (h b s))
    (fun b => contDiff_mk (contDiff_const.add (contDiff_const.mul
      (contDiff_shoulder.comp contDiff_snd))) (((contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_fst))).mul
          (contDiff_plateau.comp contDiff_snd)).sub (contDiff_arch.comp contDiff_snd)))
    (fun s => by
      refine ⟨fun b => contDiff_cap _ _ _, fun b x => by simp,
        fun b => deriv_cap_ne (hk b) (hh b s), fun b b' x y e => ?_, fun b C hC => ?_⟩
      · cases b <;> cases b'
        · exact ⟨rfl, 0, by simpa using (injective_cap (hk _) (hh _ s) e).symm⟩
        · exact absurd e (hne s x y)
        · exact absurd e.symm (hne s y x)
        · exact ⟨rfl, 0, by simpa using (injective_cap (hk _) (hh _ s) e).symm⟩
      · obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hC.isBounded
        refine ⟨Icc (-max (1 / 2) (h b s + B)) (max (1 / 2) (h b s + B)), isCompact_Icc,
          fun x hx => ⟨0, ?_⟩⟩
        rw [Int.cast_zero, zero_mul, add_zero, mem_Icc, ← abs_le]
        rcases lt_or_ge |x| (1 / 2) with hx' | hx'
        · exact hx'.le.trans (le_max_left _ _)
        · have h1 := (Complex.abs_im_le_norm _).trans (hB _ hx)
          refine le_max_of_le_right ?_
          linarith [neg_abs_le (cap (1 / 2) (k b) (h b s) x).im, hle (b := b) (s := s) hx'])
    (K₀ := box (-1) 2 (-(3 / 2)) 5) (K := box (-(5 / 4)) (9 / 4) (-(13 / 8)) (21 / 4))
    (V := upperRegion) (isClosed_Icc.reProdIm isClosed_Icc)
    (isCompact_Icc.reProdIm isCompact_Icc)
    (by
      rw [box, box, Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩)
    (fun w hw => show -2 < w.im by linarith [hw.2.1])
    (fun b s t u hu => by
      rcases lt_or_ge |u| (3 / 2) with hr | hr
      · refine absurd ?_ hu
        have h0 := abs_le.1 (abs_shoulder_le u)
        have h1 : arch u ≤ 3 / 2 := by
          rcases lt_or_ge |u| (1 / 2) with h' | h'
          · linarith [arch_lt_one h']
          · rw [arch_of_le h']; exact hr.le
        have h2 : 0 ≤ plateau u := Real.smoothTransition.nonneg _
        have h3 : plateau u ≤ 1 := Real.smoothTransition.le_one _
        have h4 := mul_nonneg (hh b s) h2
        have h5 := mul_le_of_le_one_right (hh b s) h3
        have := arch_pos u
        have := Real.smoothTransition.le_one s
        cases b <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [cap, k, h] at h4 h5 ⊢ <;> linarith
      · simp [cap, plateau_of_ge hr])
    0 1 (R := R) (L := L) hR (by
      rw [hL]
      congr 2
      ext w
      simp [h, k, Bool.exists_bool])
  refine ⟨L', ?_, hiso⟩
  rw [hL']
  congr 2
  ext w
  norm_num [h, k, Bool.exists_bool]

lemma not_mem_box_of_le {R : Set (TangentBundle (𝓡 3) E3)} (hR : ∀ x ∈ R, x.proj 2 ≤ -2)
    {p q a b : ℝ} (ha : -2 < a) : ∀ x ∈ R, shadow x.proj ∉ box p q a b := fun x hx h => by
  have h1 : a ≤ x.proj 2 := h.2.1
  linarith [hR x hx]

lemma cap_re_mem {c k h : ℝ} (hk : 0 < k) {w : ℂ} (hw : w ∈ range (cap c k h)) :
    c - k / 2 ≤ w.re ∧ w.re ≤ c + k / 2 := by
  obtain ⟨u, rfl⟩ := hw
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_shoulder_le u)
  constructor <;> simp [cap] <;> nlinarith

lemma cap_zero_im_neg {c k : ℝ} {w : ℂ} (hw : w ∈ range (cap c k 0)) : w.im < 0 := by
  obtain ⟨u, rfl⟩ := hw
  simpa [cap] using arch_pos u

variable {S : Type*} [CommRing S] {A : Sˣ}

/-- The oval is removed and the arch below it raised, next to a cap that keeps away. -/
lemma exists_oval_case (c : ℝ) {C : Set ℂ}
    (hC : ∀ w ∈ C, w ∉ rectangle ⟨c, 7 / 4⟩ (3 / 4) (7 / 4) ∧
      w ∉ box (c - 3 / 4) (c + 3 / 4) (-(13 / 8)) (13 / 4))
    {R : Set (TangentBundle (𝓡 3) E3)} (hR : ∀ x ∈ R, x.proj 2 ≤ -2) {L : FramedLink (𝓡 3) E3}
    (hL : L.support =
      R ∪ framedPoint '' (C ∪ (range (cap c 1 0) ∩ upperRegion ∪ oval c))) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' (C ∪ range (cap c 1 3) ∩ upperRegion) ∧
      SkeinModule.mk (standardOrientation 3) S A L =
        -((A : S) ^ 2 + (↑A⁻¹ : S) ^ 2) • SkeinModule.mk (standardOrientation 3) S A L' := by
  have hRC : ∀ (K : Set ℂ), (∀ x ∈ R, shadow x.proj ∉ K) → (∀ w ∈ C, w ∉ K) →
      ∀ x ∈ R ∪ framedPoint '' C, shadow x.proj ∉ K := by
    rintro K h1 h2 _ (hx | ⟨w, hw, rfl⟩)
    · exact h1 _ hx
    · rw [proj_framedPoint, shadow_spacePoint]; exact h2 w hw
  have hrect : ∀ x ∈ R, shadow x.proj ∉ rectangle ⟨c, 7 / 4⟩ (3 / 4) (7 / 4) := fun x hx h => by
    have h2 : |x.proj 2 - 7 / 4| < 7 / 4 := h.2
    linarith [hR x hx, (abs_lt.1 h2).1]
  obtain ⟨L₀, h₀, hmk⟩ := exists_oval_removal (A := A) c
    (Q := R ∪ framedPoint '' C ∪ framedPoint '' (range (cap c 1 0) ∩ upperRegion))
    (by
      rintro x (hx | ⟨w, hw, rfl⟩)
      · exact hRC _ hrect (fun w hw => (hC w hw).1) x hx
      · rw [proj_framedPoint, shadow_spacePoint]
        intro h
        linarith [(abs_lt.1 h.2).1, cap_zero_im_neg hw.1])
    (L := L) (by rw [hL, image_union, image_union]; ac_rfl)
  obtain ⟨L', h', hiso⟩ := exists_isIsotopic_raise (c := c) (k := 1) (h₀ := 0) (h₁ := 3) one_pos
    le_rfl (by norm_num) (R := R ∪ framedPoint '' C) (by
      norm_num
      refine fun x hx => hRC _ (not_mem_box_of_le hR (by norm_num)) (fun w hw h => ?_) x ?_
      · exact (hC w hw).2 ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩
      · simpa using hx) (L := L₀) h₀
  refine ⟨L', by rw [h', image_union, union_assoc], ?_⟩
  rw [hmk, SkeinModule.mk_eq_mk_of_isIsotopic hiso]

/-- **A state with a smoothed crossing below it.** The crossing is between the neighbours that the
state `d` joins by its first cap. -/
theorem exists_smoothed_state (d i : Fin 2) {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, x.proj 2 ≤ -2) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' ((upperState i ∩ upperRegion) \ window (capCentre d 0) ∪
      archPair (capCentre d 0) ∩ window (capCentre d 0))) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = R ∪ framedPoint '' (upperState d ∩ upperRegion) ∧
      SkeinModule.mk (standardOrientation 3) S A L =
        (if i = d then -((A : S) ^ 2 + (↑A⁻¹ : S) ^ 2) else 1) •
          SkeinModule.mk (standardOrientation 3) S A L' := by
  have hout : ∀ {c : ℝ} {X Y : Set ℂ}, Y ∩ upperRegion ⊆ (window c)ᶜ →
      ((X ∪ Y) ∩ upperRegion) \ window c ∪ archPair c ∩ window c =
        Y ∩ upperRegion ∪ ((X ∩ upperRegion) \ window c ∪ archPair c ∩ window c) :=
    fun hY => by
      rw [union_inter_distrib_right, union_sdiff_distrib, sdiff_eq (_ ∩ upperRegion) (window _),
        sdiff_eq (_ ∩ upperRegion) (window _), inter_eq_left.2 hY]
      ac_rfl
  fin_cases d <;> fin_cases i
  · change L.support = R ∪ framedPoint '' ((upperState 0 ∩ upperRegion) \ window (-(1 / 2)) ∪
      archPair (-(1 / 2)) ∩ window (-(1 / 2))) at hL
    have hY : range (cap (3 / 2) 1 3) ∩ upperRegion ⊆ (window (-(1 / 2)))ᶜ := fun w hw h => by
      linarith [(cap_re_mem one_pos hw.1).1, (mem_window.1 h).2.2.2]
    rw [upperState_zero, hout hY, cap_window_eq] at hL
    obtain ⟨L', h', hmk⟩ := exists_oval_case (A := A) (-(1 / 2))
      (C := range (cap (3 / 2) 1 3) ∩ upperRegion) (fun w hw => by
        have := cap_re_mem one_pos hw.1
        refine ⟨fun h => ?_, fun h => by linarith [h.1.2]⟩
        have h1 : |w.re - -(1 / 2)| < 3 / 4 := h.1
        linarith [(abs_lt.1 h1).2]) hR hL
    refine ⟨L', ?_, by simpa using hmk⟩
    show L'.support = R ∪ framedPoint '' (upperState 0 ∩ upperRegion)
    rw [h', upperState_zero, union_inter_distrib_right, union_comm (range (cap (3 / 2) 1 3) ∩ _)]
  · change L.support = R ∪ framedPoint '' ((upperState 1 ∩ upperRegion) \ window (-(1 / 2)) ∪
      archPair (-(1 / 2)) ∩ window (-(1 / 2))) at hL
    rw [upperState_one, nested_window_eq, union_inter_distrib_right, image_union,
      ← union_assoc] at hL
    obtain ⟨L₁, h₁, iso₁⟩ := exists_isIsotopic_nestedPath
        (R := R ∪ framedPoint '' (range (cap (-(1 / 2)) 1 0) ∩ upperRegion)) (by
      rintro x (hx | ⟨w, hw, rfl⟩)
      · exact not_mem_box_of_le hR (by norm_num) x hx
      · rw [proj_framedPoint, shadow_spacePoint]
        exact fun h => by linarith [h.2.1, cap_zero_im_neg hw.1]) hL
    rw [union_assoc, ← image_union] at h₁
    obtain ⟨L₂, h₂, iso₂⟩ := exists_isIsotopic_raise (c := 3 / 2) (k := 1) (h₀ := 2) (h₁ := 3)
      one_pos (by norm_num) (by norm_num)
                    (R := R ∪ framedPoint '' (range (cap (-(1 / 2)) 1 0) ∩ upperRegion)) (by
        rintro x (hx | ⟨w, hw, rfl⟩)
        · exact not_mem_box_of_le hR (by norm_num) x hx
        · rw [proj_framedPoint, shadow_spacePoint]
          exact fun h => by linarith [h.1.1, (cap_re_mem one_pos hw.1).2])
      (L := L₁) (by rw [h₁, image_union]; ac_rfl)
    obtain ⟨L₃, h₃, iso₃⟩ := exists_isIsotopic_raise (c := -(1 / 2)) (k := 1) (h₀ := 0) (h₁ := 3)
      one_pos le_rfl (by norm_num)
      (R := R ∪ framedPoint '' (range (cap (3 / 2) 1 3) ∩ upperRegion)) (by
        rintro x (hx | ⟨w, hw, rfl⟩)
        · exact not_mem_box_of_le hR (by norm_num) x hx
        · rw [proj_framedPoint, shadow_spacePoint]
          exact fun h => by linarith [h.1.2, (cap_re_mem one_pos hw.1).1])
      (L := L₂) (by rw [h₂]; ac_rfl)
    refine ⟨L₃, ?_, ?_⟩
    · show L₃.support = R ∪ framedPoint '' (upperState 0 ∩ upperRegion)
      rw [h₃, upperState_zero, union_inter_distrib_right, image_union]
      ac_rfl
    · simpa using SkeinModule.mk_eq_mk_of_isIsotopic
        ((iso₁.trans _ _ _ iso₂).trans _ _ _ iso₃)
  · change L.support = R ∪ framedPoint '' ((upperState 0 ∩ upperRegion) \ window (1 / 2) ∪
      archPair (1 / 2) ∩ window (1 / 2)) at hL
    rw [upperState_zero, pairs_window_eq, union_inter_distrib_right, image_union,
      ← union_assoc] at hL
    obtain ⟨L₁, h₁, iso₁⟩ := exists_isIsotopic_pairsPath
      (R := R ∪ framedPoint '' (range (cap (1 / 2) 1 0) ∩ upperRegion)) (by
        rintro x (hx | ⟨w, hw, rfl⟩)
        · exact not_mem_box_of_le hR (by norm_num) x hx
        · rw [proj_framedPoint, shadow_spacePoint]
          exact fun h => by linarith [h.2.1, cap_zero_im_neg hw.1]) hL
    rw [union_assoc, ← image_union, ← union_inter_distrib_right] at h₁
    obtain ⟨L₂, h₂, iso₂⟩ := exists_isIsotopic_raise_pair
      (not_mem_box_of_le hR (by norm_num)) h₁
    exact ⟨L₂, h₂.trans (by rw [← upperState_one]; rfl), by
      simpa using SkeinModule.mk_eq_mk_of_isIsotopic (iso₁.trans _ _ _ iso₂)⟩
  · change L.support = R ∪ framedPoint '' ((upperState 1 ∩ upperRegion) \ window (1 / 2) ∪
      archPair (1 / 2) ∩ window (1 / 2)) at hL
    have hY : range (cap (1 / 2) 3 5) ∩ upperRegion ⊆ (window (1 / 2))ᶜ := fun w hw h => by
      obtain ⟨a, b, c, d⟩ := mem_window.1 h
      rcases (mem_range_cap_iff (by norm_num)).1 hw.1 with h' | ⟨h' | h', -⟩
      · linarith [(capTop_bounds (by norm_num) h').2.2.1]
      all_goals linarith
    rw [upperState_one, hout hY, cap_window_eq] at hL
    obtain ⟨L', h', hmk⟩ := exists_oval_case (A := A) (1 / 2)
      (C := range (cap (1 / 2) 3 5) ∩ upperRegion) (fun w hw => by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h1 : |w.re - 1 / 2| < 3 / 4 := h.1
          have h2 : |w.im - 7 / 4| < 7 / 4 := h.2
          rcases (mem_range_cap_iff (by norm_num)).1 hw.1 with h' | ⟨h' | h', -⟩
          · linarith [(capTop_bounds (by norm_num) h').2.2.1, (abs_lt.1 h2).2]
          all_goals linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]
        · rcases (mem_range_cap_iff (by norm_num)).1 hw.1 with h' | ⟨h' | h', -⟩
          · linarith [(capTop_bounds (by norm_num) h').2.2.1, h.2.2]
          all_goals linarith [h.1.1, h.1.2]) hR hL
    refine ⟨L', ?_, by simpa using hmk⟩
    show L'.support = R ∪ framedPoint '' (upperState 1 ∩ upperRegion)
    rw [h', upperState_one, union_inter_distrib_right, union_comm (range (cap (1 / 2) 3 5) ∩ _)]

end Canon.Skein.PlanePicture

end
