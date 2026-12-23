import Canon.TangleGeneral.Higher.Proofs.Birth.ShiftRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkShift

/-!
# The shrink has room in the squeezed boxes

With magnifications above the flattening of the shrink which take the third derivative over the
squeezed span above that of the cubic, there is room to flatten onto the profiles shifted by the
shrink.  Each of them descends at the inflection, with value in the window.

## Main results

* `TangleGeneral.Higher.FoldStar.isShiftRoom_shrinkShift`: **the room.**
* `TangleGeneral.Higher.FoldStar.exists_descends_shrinkShift`: the descent.
-/

open Set HigherBord HigherTangle CobordismLow
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

namespace FoldStar

variable (C : FoldStar σ)

variable (hn : 0 < n) {S δ Λ : (Fin (l + 1) → ℝ) → ℝ}
  (h : IsShrinkRoom (profileFunction C.toProfile) (pointValue C.toProfile.straightStart)
    (pointValue C.toProfile.straightEnd) S (levelReach (lastTwoIntervals σ.I)) δ)
  (hΛ₀ : ∀ w, 0 < Λ w)

/-- The moved profiles are those on the way of the shrink. -/
theorem shiftedProfile_shrinkShift (a : ℝ) (s : ExtSimplex l) :
    C.shiftedProfile (shrinkShift C.toProfile S δ Λ) a s =
      fun X ↦ shrunkStarProfile C.toProfile S δ (fun _ ↦ a / Λ s.1) (X, s) := funext fun X ↦ by
  have := profile_add_mul_shrinkShift (C := C.toProfile) (S := S) (δ := δ) (Λ := Λ) a X s.1
  simpa [shiftedProfile, shrunkStarProfile, profileFunction, simplexPoint_val] using this

include hn h hΛ₀

/-- **There is room for the shrink.** -/
theorem isShiftRoom_shrinkShift (hΛ : ContDiff ℝ ∞ Λ)
    (hflat : ∀ s : ExtSimplex l, shrinkFlattening (profileFunction C.toProfile) S
      (levelReach (lastTwoIntervals σ.I)) (pointValue C.toProfile.spanStart)
      (pointValue C.toProfile.spanEnd) (pointValue ((lastTwoIntervals σ.I).lo 1 0))
      (pointValue ((lastTwoIntervals σ.I).hi 1 (Fin.last _))) s.1 < Λ s.1)
    (hthird : ∀ s : ExtSimplex l, ∀ Y ∈ Icc (C.toProfile.spanStart s) (C.toProfile.spanEnd s),
      24 * levelReach (lastTwoIntervals σ.I) s.1 / S s.1 ^ 3 ≤
        Λ s.1 * iteratedDeriv 3 (fun Z ↦ C.toProfile.profile (Z, s)) Y) :
    IsShiftRoom C (shrinkShift C.toProfile S δ Λ) Λ := by
  have hlo : ∀ i, ExtSimplex.IsSmooth ((lastTwoIntervals σ.I).lo 1 i) :=
    (σ.I (Fin.last (k + n))).smooth_a
  have hhi : ∀ i, ExtSimplex.IsSmooth ((lastTwoIntervals σ.I).hi 1 i) :=
    (σ.I (Fin.last (k + n))).smooth_b
  have hC := C.isSmooth
  have hT := isTiltRoom_starProfile C.toProfile hC hlo hhi
  have ht : ∀ {s : ExtSimplex l} {a}, a ∈ Icc 0 (Λ s.1) → a / Λ s.1 ∈ Icc (0 : ℝ) 1 :=
    fun {s a} ha ↦ ⟨div_nonneg ha.1 (hΛ₀ _).le, div_le_one_of_le₀ ha.2 (hΛ₀ _).le⟩
  have hfirst : ∀ j s, _ ∧ _ := foldIntervals_one C.toProfile C.isSmooth hn 0
  have hlast : ∀ j s, _ ∧ _ := foldIntervals_one C.toProfile C.isSmooth hn 1
  have espan : ∀ s : ExtSimplex l, C.toProfile.squeezedGrid.lo 0 0 s = C.toProfile.spanStart s ∧
      C.toProfile.squeezedGrid.hi 0 (Fin.last _) s = C.toProfile.spanEnd s := fun s ↦
    ⟨if_pos (C.toProfile.first_zero_last s).1, if_neg (C.toProfile.first_zero_last s).2⟩
  refine ⟨contDiff_shrinkShift hC hlo hhi h hΛ fun w ↦ (hΛ₀ w).ne', fun s X hX ↦ ?_,
    fun s a ha X hX hv j hj ↦ ?_, fun s a ha X hX j hj ↦ ?_, fun s a ha j v hv ↦ ?_,
    fun s a ha X hX ↦ ?_, fun s a ha X ↦ ?_⟩
  · erw [(hfirst 0 s).1, (hfirst _ s).2, (espan s).1, (espan s).2] at hX
    have := profile_sub_shrinkShift_mem hC hlo hhi h (w := s.1) (X := X)
      (by simpa using Ioo_subset_Icc_self hX) (hflat s)
    simp only [profileFunction, simplexPoint_val, pointValue_val] at this
    exact this
  · rw [shiftedProfile_shrinkShift] at hv
    erw [(hlast 0 s).1, (hlast _ s).2] at hv
    erw [(hfirst j s).1, (hfirst j s).2] at hj
    exact shrunkStarProfile_avoid hC hlo hhi h (ht ha) hX hj hv
  · rw [shiftedProfile_shrinkShift] at hj ⊢
    erw [(hlast j s).1, (hlast j s).2] at hj
    exact (shrunkStarProfile_rise hC hlo hhi h (ht ha) hX hj).ne'
  · erw [(hlast j s).1, (hlast j s).2] at hv
    rw [shiftedProfile_shrinkShift]
    have hF := (isStraightFold_shrunkStarProfile C.toProfile S δ hC hlo hhi h
      (τ := fun _ ↦ a / Λ s.1) contDiff_const fun _ ↦ ht ha).isStarFold
    obtain ⟨X, hX, eX⟩ := hF.exists_level s j v hv
    refine ⟨X, ?_, eX, hF.rise s j v hv X hX eX, fun Y hY eY ↦ ?_⟩
    · erw [(hfirst 0 s).1, (hfirst _ s).2]
      exact hX 0
    · erw [(hfirst 0 s).1, (hfirst _ s).2] at hY
      refine hF.unique s j v hv Y (fun r ↦ ?_) X hX eY eX
      fin_cases r
      · exact hY
      · exact (show shrunkStarProfile C.toProfile S δ _ (Y, s) = v from eY).symm ▸
          ⟨(C.toProfile.squeezedGrid.monotone_lo 1 s (Fin.zero_le j)).trans_lt hv.1,
            hv.2.trans_le (C.toProfile.squeezedGrid.monotone_hi 1 s (Fin.le_last j))⟩
  · erw [(hfirst 0 s).1, (hfirst _ s).2, (espan s).1, (espan s).2] at hX
    obtain ⟨⟨g₀, g₁⟩, -⟩ := h.spanInflection_spec (h.second_neg_pos s.1)
    have i₀ := (hT.outer_left s.1).trans g₀.le
    have i₁ := g₁.le.trans (hT.outer_right s.1)
    simp only [pointValue_val] at i₀ i₁
    have := second_shrinkShift_mem_uIcc h (w := s.1) (X := X) ha.1 ha.2 fun Y hY ↦ by
      simpa [profileFunction, simplexPoint_val] using hthird s Y
        (Icc_subset_Icc (le_min i₀ hX.1.le) (max_le i₁ hX.2.le) hY)
    simp only [profileFunction, simplexPoint_val] at this
    exact this
  · rw [shiftedProfile_shrinkShift]
    exact (h.isInflectedProfile_shrunkProfile s.1 (ht ha)).third X

/-- **At every magnification up to the full one the moved profile descends in the window.** -/
theorem exists_descends_shrinkShift {a : ℝ} (s : ExtSimplex l) (ha : a ∈ Icc 0 (Λ s.1)) :
    ∃ Y ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s),
      C.shiftedProfile (shrinkShift C.toProfile S δ Λ) a s Y ∈
        Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).a 0 s)
          ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).b
            (Fin.last _) s) ∧
      deriv (C.shiftedProfile (shrinkShift C.toProfile S δ Λ) a s) Y < 0 := by
  have hlo : ∀ i, ExtSimplex.IsSmooth ((lastTwoIntervals σ.I).lo 1 i) :=
    (σ.I (Fin.last (k + n))).smooth_a
  have hhi : ∀ i, ExtSimplex.IsSmooth ((lastTwoIntervals σ.I).hi 1 i) :=
    (σ.I (Fin.last (k + n))).smooth_b
  have hF := isStraightFold_shrunkStarProfile C.toProfile S δ C.isSmooth hlo hhi h
    (τ := fun _ ↦ a / Λ s.1) contDiff_const fun _ ↦
      ⟨div_nonneg ha.1 (hΛ₀ _).le, div_le_one_of_le₀ ha.2 (hΛ₀ _).le⟩
  obtain ⟨⟨g₀, g₁⟩, -⟩ := h.spanInflection_spec (h.second_neg_pos s.1)
  simp only [pointValue_val] at g₀ g₁
  set x₀ := spanInflection (profileFunction C.toProfile) s.1
  have hd : deriv (fun Y ↦ shrunkStarProfile C.toProfile S δ (fun _ ↦ a / Λ s.1) (Y, s)) x₀ < 0 :=
    h.deriv_shrunkProfile_inflection_neg s.1
      ⟨div_nonneg ha.1 (hΛ₀ _).le, div_le_one_of_le₀ ha.2 (hΛ₀ _).le⟩
  have hI : ∀ j, _ ∧ _ := fun j ↦ foldIntervals_one C.toProfile C.isSmooth hn 0 j s
  have hJ : ∀ j, _ ∧ _ := fun j ↦ foldIntervals_one C.toProfile C.isSmooth hn 1 j s
  rw [shiftedProfile_shrinkShift]
  refine ⟨x₀, ?_, ?_, hd⟩
  · erw [(hI 0).1, (hI _).2]
    exact ⟨(hF.inside s).1.trans g₀, g₁.trans (hF.inside s).2.2⟩
  · erw [(hJ 0).1, (hJ _).2]
    obtain ⟨c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ := h.exists_criticalValues (w := s.1)
      ⟨div_nonneg ha.1 (hΛ₀ _).le, div_le_one_of_le₀ ha.2 (hΛ₀ _).le⟩ hd.le
    simp only [pointValue_val] at hc₁ hc₂
    have hwin : ∀ c ∈ Icc (C.toProfile.straightStart s) (C.toProfile.straightEnd s),
        deriv (fun Y ↦ profileFunction C.toProfile (Y, s.1)) c = 0 →
          profileFunction C.toProfile (c, s.1) ∈ Ioo (C.toProfile.squeezedGrid.lo 1 0 s)
            (C.toProfile.squeezedGrid.hi 1 (Fin.last _) s) := fun c hc ec ↦ by
      obtain ⟨-, d₁, d₂⟩ := profile_span C.toProfile (Icc_subset_Icc (C.toProfile.points_lt s).1.le
        (C.toProfile.points_lt s).2.2.le hc)
      simp only [profileFunction, simplexPoint_val] at ec ⊢
      rw [← d₂] at ec
      rw [← d₁]
      exact C.toProfile.isStraightFold_squeeze.window s c hc ec
    exact ⟨(hwin c₂ ⟨(hc₁.trans hc).le, hc₂.le⟩ e₂).1.trans_le hv.1,
      hv.2.trans_lt (hwin c₁ ⟨hc₁.le, (hc.trans hc₂).le⟩ e₁).2⟩

end FoldStar

end TangleGeneral.Higher
