import Canon.TangleGeneral.Higher.Proofs.Birth.ProfileShrink
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltStar

/-!
# Shrinking the span of a star profile

A star profile which descends somewhere in its straight part has room to shrink: a width inside
that part, the reach beyond the outer levels and a gap below its critical values.  Each profile on
the way to the cubic is a straight fold over the squeezed intervals, so a star, and at the end the
levels inside the outer ones are taken within the width of the inflection.

## Main definitions

* `TangleGeneral.Higher.levelReach D`: the distance of the outer levels.
* `TangleGeneral.Higher.shrunkStarProfile`: the profiles on the way, at moving times.

## Main results

* `TangleGeneral.Higher.isShrinkRoom_starProfile`: there is room.
* `TangleGeneral.Higher.isStraightFold_shrunkStarProfile`: the stages are straight folds.
* `TangleGeneral.Higher.abs_sub_lt_width_of_window`: the end is within the width.
-/

open Set HigherBord CobordismLow
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismLow.Sites (IsStraightFold lowerLevel upperLevel)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ} {k : Fin 2 → ℕ} {D : MovingGrid (ExtSimplex l) k}

variable (D) in
/-- The distance of the outer levels of the last time. -/
def levelReach (w : Fin (l + 1) → ℝ) : ℝ :=
  pointValue (D.hi 1 (Fin.last _)) w - pointValue (D.lo 1 0) w

variable (C : StarProfile D) (S δ : (Fin (l + 1) → ℝ) → ℝ)

/-- The profiles on the way to the cubic, at times which move with the parameter. -/
def shrunkStarProfile (τ : (Fin (l + 1) → ℝ) → ℝ) (z : ℝ × ExtSimplex l) : ℝ :=
  shrunkProfile (profileFunction C) S (levelReach D) δ (z.1, z.2.1, τ z.2.1)

variable (hC : IsSmoothProfile C.profile)
  (hlo : ∀ j, ExtSimplex.IsSmooth (D.lo 1 j)) (hhi : ∀ j, ExtSimplex.IsSmooth (D.hi 1 j))
include hC hlo hhi

/-- **There is room to shrink a descending star profile** by a width inside the straight part and a
gap below the critical values. -/
theorem isShrinkRoom_starProfile
    (hdown : ∀ s, ∃ X ∈ Icc (C.straightStart s) (C.straightEnd s),
      deriv (fun Y ↦ C.profile (Y, s)) X < 0)
    (hS : ContDiff ℝ ∞ S) (hδ : ContDiff ℝ ∞ δ) (hS₀ : ∀ w, 0 < S w) (hδ₀ : ∀ w, 0 < δ w)
    (hSle : ∀ w, pointValue C.straightStart w ≤ spanInflection (profileFunction C) w - S w ∧
      spanInflection (profileFunction C) w + S w ≤ pointValue C.straightEnd w)
    (hgap : ∀ w X, deriv (fun Y ↦ profileFunction C (Y, w)) X = 0 →
      δ w ≤ |profileFunction C (X, w) -
        profileFunction C (spanInflection (profileFunction C) w, w)|) :
    IsShrinkRoom (profileFunction C) (pointValue C.straightStart) (pointValue C.straightEnd)
      S (levelReach D) δ where
  toIsRisingSpan := (isTiltRoom_starProfile C hC hlo hhi).toIsRisingSpan
  descends w := hdown (simplexPoint w)
  contDiff_width := hS
  contDiff_reach := (contDiff_pointValue (hhi _)).sub (contDiff_pointValue (hlo 0))
  contDiff_gap := hδ
  width_pos := hS₀
  reach_pos _ := sub_pos.2 ((D.lo_lt_hi 1 0 _).trans_le (D.monotone_hi 1 _ (Fin.zero_le _)))
  gap_pos := hδ₀
  width_le := hSle
  gap_le := hgap

/-- The value at the inflection lies inside the outer levels. -/
theorem inflection_mem_levels
    (h : IsShrinkRoom (profileFunction C) (pointValue C.straightStart) (pointValue C.straightEnd)
      S (levelReach D) δ) (w : Fin (l + 1) → ℝ) :
    profileFunction C (spanInflection (profileFunction C) w, w) ∈
      Ioo (pointValue (D.lo 1 0) w) (pointValue (D.hi 1 (Fin.last _)) w) := by
  have hT := isTiltRoom_starProfile C hC hlo hhi
  obtain ⟨⟨h₁, h₂⟩, -⟩ := h.spanInflection_spec (h.second_neg_pos w)
  exact hT.value_mem_levels ⟨(hT.outer_left w).trans h₁.le, h₂.le.trans (hT.outer_right w)⟩

variable (h : IsShrinkRoom (profileFunction C) (pointValue C.straightStart)
  (pointValue C.straightEnd) S (levelReach D) δ)
include h

/-- **At the end the values inside the outer levels are taken within the width.** -/
theorem abs_sub_lt_width_of_window {τ : (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l} {X : ℝ}
    (hτ : τ s.1 = 1)
    (hX : shrunkStarProfile C S δ τ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) :
    |X - spanInflection (profileFunction C) s.1| < S s.1 := by
  obtain ⟨h₁, h₂⟩ := inflection_mem_levels C S δ hC hlo hhi h s.1
  refine h.abs_sub_lt_width (w := s.1) ?_
  simp only [pointValue_val] at h₁ h₂
  simp only [shrunkStarProfile, hτ] at hX
  constructor <;> simp only [levelReach, pointValue_val] <;> linarith [hX.1, hX.2]

/-- **Each stage of the shrinking is a straight fold** over the squeezed intervals. -/
theorem isStraightFold_shrunkStarProfile {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (h01 : ∀ w, τ w ∈ Icc (0 : ℝ) 1) :
    IsStraightFold C.squeezedGrid (shrunkStarProfile C S δ τ) C.straightStart C.straightEnd := by
  have hs := C.isStraightFold_squeeze
  have hlt := C.points_lt
  have espan : ∀ s, C.squeezedGrid.lo 0 0 s = C.spanStart s ∧
      C.squeezedGrid.hi 0 (Fin.last _) s = C.spanEnd s :=
    fun s ↦ ⟨if_pos (C.first_zero_last s).1, if_neg (C.first_zero_last s).2⟩
  have hg : ∀ X (s : ExtSimplex l), profileFunction C (X, s.1) = C.profile (X, s) := fun X s ↦ by
    simp [profileFunction, simplexPoint_val]
  have hd : ∀ X (s : ExtSimplex l), deriv (fun Y ↦ profileFunction C (Y, s.1)) X =
      deriv (fun Y ↦ C.profile (Y, s)) X := fun X s ↦ by simp only [hg]
  have hreach : ∀ s : ExtSimplex l,
      profileFunction C (spanInflection (profileFunction C) s.1, s.1) - levelReach D s.1 ≤
          C.squeezedGrid.lo 1 0 s ∧
        C.squeezedGrid.hi 1 (Fin.last _) s ≤
          profileFunction C (spanInflection (profileFunction C) s.1, s.1) + levelReach D s.1 := by
    intro s
    obtain ⟨h₁, h₂⟩ := inflection_mem_levels C S δ hC hlo hhi h s.1
    simp only [pointValue_val] at h₁ h₂
    rw [show C.squeezedGrid.lo 1 0 s = D.lo 1 0 s + (1 / 3) * (D.hi 1 0 s - D.lo 1 0 s) from rfl,
      show C.squeezedGrid.hi 1 (Fin.last _) s = D.hi 1 (Fin.last _) s -
        (1 / 3) * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s) from rfl]
    have := D.lo_lt_hi 1 0 s
    have := D.lo_lt_hi 1 (Fin.last _) s
    simp only [levelReach, pointValue_val]
    constructor <;> linarith
  have hkey : ∀ (s : ExtSimplex l) (c : ℝ), c ∈ Icc (C.straightStart s) (C.straightEnd s) →
      deriv (fun Y ↦ profileFunction C (Y, s.1)) c = 0 → profileFunction C (c, s.1) ∈
        Ioo (C.squeezedGrid.lo 1 0 s) (C.squeezedGrid.hi 1 (Fin.last _) s) := fun s c hc ec ↦ by
    obtain ⟨-, d₁, d₂⟩ := profile_span C (Icc_subset_Icc (hlt s).1.le (hlt s).2.2.le hc)
    rw [hd, ← d₂] at ec
    rw [hg, ← d₁]
    exact hs.window s c hc ec
  refine
    { smooth := ?_
      third := fun s X ↦ (h.isInflectedProfile_shrunkProfile s.1 (h01 s.1)).third X
      inside := hs.inside
      first := hs.first
      left := fun s X h₀ h₁ ↦ ?_
      right := fun s X h₀ h₁ ↦ ?_
      rise := fun s X _ j hj ↦ ?_
      window := fun s X _ hX₀ ↦ ?_ }
  · exact IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × (Fin (l + 1) → ℝ) ↦
        shrunkProfile (profileFunction C) S (levelReach D) δ (z.1, z.2, τ z.2))
      (h.contDiff_shrunkProfile.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
        (hτ.comp contDiff_snd)))) (φ := fun s : ExtSimplex l ↦ s.1) continuous_subtype_val _
  · obtain ⟨v₁, v₂⟩ := hs.left s X h₀ h₁
    obtain ⟨-, e, e'⟩ := profile_span C ⟨((espan s).1 ▸ h₀).le,
      h₁.trans ((hlt s).2.1.trans (hlt s).2.2).le⟩
    exact h.shrunkProfile_left (h01 s.1) (by simpa using h₁) (by rwa [hg, ← e])
      (by rwa [hd, ← e']) (hreach s).1
  · obtain ⟨v₁, v₂⟩ := hs.right s X h₀ h₁
    obtain ⟨-, e, e'⟩ := profile_span C ⟨((hlt s).1.trans (hlt s).2.1).le.trans h₀,
      ((espan s).2 ▸ h₁).le⟩
    exact h.shrunkProfile_right (h01 s.1) (by simpa using h₀) (by rwa [hg, ← e])
      (by rwa [hd, ← e']) (hreach s).2
  · refine h.deriv_pos_of_level (w := s.1) (t := τ s.1) (h01 s.1)
      (L := Icc (C.squeezedGrid.lo 1 j s) (C.squeezedGrid.hi 1 j s)) (fun v hv Y hY e ↦ ?_) hj
    rw [pointValue_val, pointValue_val] at hY
    obtain ⟨-, e₁, e₂⟩ := profile_span C (Icc_subset_Icc (hlt s).1.le (hlt s).2.2.le hY)
    rw [hd, ← e₂]
    rw [hg, ← e₁] at e
    exact hs.rise s Y hY j (e ▸ hv)
  · obtain ⟨c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ :=
      h.exists_criticalValues (w := s.1) (X := X) (h01 s.1) hX₀.le
    simp only [pointValue_val] at hc₁ hc₂
    exact ⟨(hkey s c₂ ⟨(hc₁.trans hc).le, hc₂.le⟩ e₂).1.trans_le hv.1,
      hv.2.trans_lt (hkey s c₁ ⟨hc₁.le, (hc.trans hc₂).le⟩ e₁).2⟩

end TangleGeneral.Higher
