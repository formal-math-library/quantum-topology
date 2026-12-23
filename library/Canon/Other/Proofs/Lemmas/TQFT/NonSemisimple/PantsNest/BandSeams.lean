import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.BandEnds

/-!
# Where two bands of a nesting meet

Two present bands of a nesting meet at most at the seam of a hole or at the cut of an arch, and
there their fields agree.

## Main results

* `Canon.RoundPants.bandField_eq_of_curve_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {σ : Bool} {k l p : ℤ}

theorem markDir_injective : Injective markDir := fun m m' h ↦ by
  have h0 := congrArg (fun v : E3 ↦ v 0) h
  obtain rfl | rfl | rfl := fin_three m <;> obtain rfl | rfl | rfl := fin_three m' <;>
    simp [markDir] at h0 ⊢ <;> norm_num at h0

/-- A band of the outer pants that comes within distance one of the centre of a hole is on its
marked point there, with the vector of that point as its field. -/
theorem outer_band_rim {j : Fin 7} {t : ℝ}
    (ht : t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j)))) {c : ℝ}
    (hc : c = 2 ∨ c = -2) (h : ‖bandCurve σ k l p (.inl (false, j)) t - planePoint c 0‖ ≤ 1) :
    ∃ m, bandCurve σ k l p (.inl (false, j)) t = planePoint c 0 + markDir m ∧
      bandField σ k l p (.inl (false, j)) t = markVector m := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : Fin 3, s ≠ 2 ∧ c = sphereAbscissa s := by
    rcases hc with rfl | rfl
    exacts [⟨1, by decide, rfl⟩, ⟨0, by decide, rfl⟩]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [bandCurve, core, planePoint_sub, sub_zero, norm_sq_planePoint, one_pow] at h2
  obtain ⟨m, hm, ρ, hr, rfl, -⟩ := exists_end_of_near (i := arcAt j) (offsets_mem σ k l p).1
    (Icc_band_subset _ ht) hs (show _ < (57 / 50 : ℝ) ^ 2 by linarith)
  obtain ⟨e, -, ef⟩ := core_end (outerOffset σ k l p) hr
  rw [← hm] at e ef
  obtain rfl : ρ = 1 := by
    refine le_antisymm ?_ ?_
    · simp only [bandCurve, e, add_sub_cancel_left, norm_smul, norm_markDir, mul_one] at h
      exact (le_abs_self ρ).trans h
    · obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three m <;>
        simp [endRange] at hs hr <;> linarith [hr.1]
  exact ⟨m, by simpa [bandCurve] using e, by simpa [bandField] using ef⟩

/-- A band of the inner pants or the shell that is at distance one from the centre of its hole is
on its marked point there, with the vector of that point as its field. -/
theorem hole_band_rim {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q)) {c : ℝ}
    (hq : (∃ j, q = .inl (true, j) ∧ c = holeCentre σ) ∨ ∃ m, q = .inr m ∧ c = -holeCentre σ)
    (h : 1 ≤ ‖bandCurve σ k l p q t - planePoint c 0‖) :
    ∃ m, bandCurve σ k l p q t = planePoint c 0 + markDir m ∧
      bandField σ k l p q t = markVector m := by
  have ht' := Icc_band_subset _ ht
  rcases hq with ⟨j, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · have hle := (mem_region.1 (core_mem_region (offsets_mem σ k l p).2 (arcAt j) ht')).1
    simp only [bandCurve, shrink, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    norm_num at h
    have h2 := norm_sq_planePoint (coreX (innerOffset σ k l p) (arcAt j) t) (coreZ (arcAt j) t)
    rw [show planePoint (coreX (innerOffset σ k l p) (arcAt j) t) (coreZ (arcAt j) t) =
      core (innerOffset σ k l p) (arcAt j) t from rfl,
      show ‖core (innerOffset σ k l p) (arcAt j) t‖ = 4 by linarith] at h2
    obtain ⟨m, hm, ρ, hr, rfl, -⟩ := exists_end_of_far (offsets_mem σ k l p).2 ht'
      (show (97 / 25 : ℝ) ^ 2 ≤ _ by rw [← h2]; norm_num)
    obtain ⟨e, -, ef⟩ := core_end (innerOffset σ k l p) hr
    rw [show planePoint (sphereAbscissa 2) 0 = (0 : E3) by
      ext i; fin_cases i <;> simp [planePoint, sphereAbscissa], zero_add] at e
    obtain rfl : ρ = 4 := by
      have : ‖core (innerOffset σ k l p) (arcAt j) (endParam 2 m ρ)‖ = 4 := by linarith
      rwa [hm, e, norm_smul, norm_markDir, mul_one, Real.norm_of_nonneg (endRange_pos hr).le]
        at this
    refine ⟨m, ?_, ?_⟩
    · simp only [bandCurve, shrink, hm, e, smul_smul]
      norm_num
    · simp only [bandField, hm, ef, smul_smul]
      norm_num
  · obtain ⟨h1, h2⟩ := shellRadius_mem (shellTime_mem (m := m) ht').1
    simp only [bandCurve, add_sub_cancel_left, norm_smul, norm_markDir, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ shellRadius (shellTime m t) by linarith)] at h
    refine ⟨m, ?_, ?_⟩ <;> simp [bandCurve, bandField, le_antisymm h2 h]

/-- Two bands of one of the two pants meet only where they are halves of one arch. -/
theorem pants_band_eq {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) {b : Bool} {j j' : Fin 7} {t t' : ℝ}
    (ht : t ∈ Icc (bandLo (.inl (b, j))) (bandHi (.inl (b, j))))
    (ht' : t' ∈ Icc (bandLo (.inl (b, j'))) (bandHi (.inl (b, j'))))
    (h45 : ∀ i i', arcAt i = 4 → arcAt i' = 5 → (j = i ∧ j' = i') ∨ (j = i' ∧ j' = i) → 0 < δ)
    (h : core δ (arcAt j) t = core δ (arcAt j') t') : arcAt j = arcAt j' ∧ t = t' := by
  have hs : (4 : Fin 6) ∈ ({arcAt j, arcAt j'} : Set (Fin 6)) →
      (5 : Fin 6) ∈ ({arcAt j, arcAt j'} : Set (Fin 6)) → 0 < δ := by
    rintro (h4 | h4) (h5 | h5)
    · exact absurd (h4.trans h5.symm) (by decide)
    · exact h45 j j' h4.symm h5.symm (.inl ⟨rfl, rfl⟩)
    · exact h45 j' j h4.symm h5.symm (.inr ⟨rfl, rfl⟩)
    · exact absurd (h4.trans h5.symm) (by decide)
  have := injective_core hδ hs (x₁ := (arcAt j, t)) ⟨.inl rfl, Icc_band_subset _ ht⟩
    (x₂ := (arcAt j', t')) ⟨.inr rfl, Icc_band_subset _ ht'⟩ h
  simpa using this

/-- Where two present bands meet their fields agree. -/
theorem bandField_eq_of_curve_eq {q q' : NestBand} {t t' : ℝ}
    (hq : bandDegree σ k l p q ≠ 0) (hq' : bandDegree σ k l p q' ≠ 0)
    (ht : t ∈ Icc (bandLo q) (bandHi q)) (ht' : t' ∈ Icc (bandLo q') (bandHi q'))
    (h : bandCurve σ k l p q t = bandCurve σ k l p q' t') :
    bandField σ k l p q t = bandField σ k l p q' t' := by
  have hsplit : ∀ q : NestBand, (∃ j, q = .inl (false, j)) ∨
      ∃ c, (c = 2 ∨ c = -2) ∧
        ((∃ j, q = .inl (true, j) ∧ c = holeCentre σ) ∨ ∃ m, q = .inr m ∧ c = -holeCentre σ) := by
    rintro (⟨b | b, j⟩ | m)
    · exact .inl ⟨j, rfl⟩
    · exact .inr ⟨_, by cases σ <;> simp [holeCentre], .inl ⟨j, rfl, rfl⟩⟩
    · exact .inr ⟨_, by cases σ <;> simp [holeCentre], .inr ⟨m, rfl, rfl⟩⟩
  have hin : ∀ {q : NestBand} {t c : ℝ}, t ∈ Icc (bandLo q) (bandHi q) →
      ((∃ j, q = .inl (true, j) ∧ c = holeCentre σ) ∨ ∃ m, q = .inr m ∧ c = -holeCentre σ) →
      ‖bandCurve σ k l p q t - planePoint c 0‖ ≤ 1 := by
    rintro q t c ht (⟨j, rfl, rfl⟩ | ⟨m, rfl, rfl⟩)
    · have := (mem_region.1 (core_mem_region (offsets_mem σ k l p).2 (arcAt j)
        (Icc_band_subset _ ht))).1
      simp only [bandCurve, shrink, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    · obtain ⟨h1, h2⟩ := shellRadius_mem (shellTime_mem (m := m) (Icc_band_subset _ ht)).1
      simp only [bandCurve, add_sub_cancel_left, norm_smul, norm_markDir, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ shellRadius (shellTime m t) by linarith)]
      exact h2
  have hout : ∀ {j : Fin 7} {t c : ℝ},
      t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j))) →
      (c = 2 ∨ c = -2) → 1 ≤ ‖bandCurve σ k l p (.inl (false, j)) t - planePoint c 0‖ := by
    intro j t c ht hc
    obtain ⟨-, hl, hr⟩ := mem_region.1
      (core_mem_region (offsets_mem σ k l p).1 (arcAt j) (Icc_band_subset _ ht))
    rcases hc with rfl | rfl
    · convert hr using 3
      · rfl
      · ext n; fin_cases n <;> simp [planePoint]
    · convert hl using 3
      · rfl
      · ext n; fin_cases n <;> simp [planePoint]
  have mixed : ∀ {j : Fin 7} {q : NestBand} {t t' c : ℝ},
      t ∈ Icc (bandLo (.inl (false, j))) (bandHi (.inl (false, j))) →
      t' ∈ Icc (bandLo q) (bandHi q) → (c = 2 ∨ c = -2) →
      ((∃ j, q = .inl (true, j) ∧ c = holeCentre σ) ∨ ∃ m, q = .inr m ∧ c = -holeCentre σ) →
      bandCurve σ k l p (.inl (false, j)) t = bandCurve σ k l p q t' →
      bandField σ k l p (.inl (false, j)) t = bandField σ k l p q t' := by
    intro j q t t' c ht ht' hc hq e
    obtain ⟨m, e1, f1⟩ := outer_band_rim ht hc (by rw [e]; exact hin ht' hq)
    obtain ⟨m', e2, f2⟩ := hole_band_rim ht' hq (by rw [← e]; exact hout ht hc)
    obtain rfl := markDir_injective (add_left_cancel (e1.symm.trans (e.trans e2)))
    rw [f1, f2]
  rcases hsplit q with ⟨j, rfl⟩ | ⟨c, hc, hcq⟩ <;> rcases hsplit q' with ⟨j', rfl⟩ | ⟨c', hc', hcq'⟩
  · obtain ⟨e, rfl⟩ := pants_band_eq (offsets_mem σ k l p).1 ht ht' (fun i i' hi hi' hc ↦ by
      simp only [bandDegree, branchletDegree] at hq hq'
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [offset_pos _ _ ((mem_slots _ _).2 (hi ▸ hq)) ((mem_slots _ _).2 (hi' ▸ hq')),
        offset_pos _ _ ((mem_slots _ _).2 (hi ▸ hq')) ((mem_slots _ _).2 (hi' ▸ hq))]) h
    simp only [bandField, e]
  · exact mixed ht ht' hc' hcq' h
  · exact (mixed ht' ht hc hcq h.symm).symm
  · have key : c = c' := by
      by_contra hne
      have h1 := hin ht hcq
      have h2 := hin ht' hcq'
      rw [← h] at h2
      have h3 := norm_sub_le (bandCurve σ k l p q t - planePoint c' 0)
        (bandCurve σ k l p q t - planePoint c 0)
      rw [sub_sub_sub_cancel_left, planePoint_sub, sub_zero, norm_planePoint_zero] at h3
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> first
        | exact hne rfl
        | (norm_num at h3 <;> linarith)
    subst key
    rcases hcq with ⟨j, rfl, e⟩ | ⟨m, rfl, e⟩ <;> rcases hcq' with ⟨j', rfl, e'⟩ | ⟨m', rfl, e'⟩
    · simp only [bandCurve, shrink, add_right_inj] at h
      obtain ⟨ea, rfl⟩ := pants_band_eq (offsets_mem σ k l p).2 ht ht' (fun i i' hi hi' hc ↦ by
        simp only [bandDegree, branchletDegree] at hq hq'
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [offset_pos _ _ ((mem_slots _ _).2 (hi ▸ hq)) ((mem_slots _ _).2 (hi' ▸ hq')),
          offset_pos _ _ ((mem_slots _ _).2 (hi ▸ hq')) ((mem_slots _ _).2 (hi' ▸ hq))])
        ((smul_right_injective E3 (show (1 / 4 : ℝ) ≠ 0 by norm_num)) h)
      simp only [bandField, ea]
    · cases σ <;> norm_num [holeCentre] at e e' <;> linarith
    · cases σ <;> norm_num [holeCentre] at e e' <;> linarith
    · simp only [bandCurve, add_right_inj] at h
      obtain ⟨h1, -⟩ := shellRadius_mem (shellTime_mem (m := m) (Icc_band_subset _ ht)).1
      obtain ⟨h1', -⟩ := shellRadius_mem (shellTime_mem (m := m') (Icc_band_subset _ ht')).1
      have hn := congrArg norm h
      simp only [norm_smul, norm_markDir, mul_one, Real.norm_eq_abs] at hn
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hn
      rw [← hn] at h
      obtain rfl := markDir_injective
        (smul_right_injective E3 (show shellRadius (shellTime m t) ≠ 0 by linarith) h)
      simp only [bandField, hn]

end Canon.RoundPants
