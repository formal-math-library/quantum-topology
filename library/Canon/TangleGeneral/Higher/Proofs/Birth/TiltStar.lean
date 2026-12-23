import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze.Levels
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltRoom

/-!
# The tilt of a star profile

A smooth profile of a star fold over an extended simplex rises at the ends of its straight part,
which lies in the span at the end of the squeeze, with values inside the outer levels.  So there is
room for the tilt.  Each stage of the tilt is again a straight fold over the squeezed intervals,
hence a star, and at the end it has no critical point on the span.

## Main definitions

* `TangleGeneral.Higher.pointValue f`: a function on an extended simplex read at any point.
* `TangleGeneral.Higher.profileFunction C`: the profile read so.
* `TangleGeneral.Higher.tiltedProfile C τ`: the tilted profiles.

## Main results

* `TangleGeneral.Higher.isTiltRoom_starProfile`: there is room.
* `TangleGeneral.Higher.isStraightFold_tiltedProfile`: the stages are straight folds.
* `TangleGeneral.Higher.deriv_tiltedProfile_pos`: the end has no critical point.
-/

open Set HigherBord CobordismLow
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismLow.Sites (IsStraightFold lowerLevel upperLevel)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val contDiff_simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ}

/-- A function on an extended simplex, read at the point over any vector. -/
def pointValue (f : ExtSimplex l → ℝ) (w : Fin (l + 1) → ℝ) : ℝ :=
  f (simplexPoint w)

/-- On the simplex it is the function. -/
@[simp]
theorem pointValue_val (f : ExtSimplex l → ℝ) (s : ExtSimplex l) : pointValue f s.1 = f s := by
  rw [pointValue, simplexPoint_val]

/-- A smooth function is read smoothly. -/
theorem contDiff_pointValue {f : ExtSimplex l → ℝ} (hf : ExtSimplex.IsSmooth f) :
    ContDiff ℝ ∞ (pointValue f) := by
  obtain ⟨F, hF, he⟩ := hf
  rw [show pointValue f = F ∘ fun w ↦ (simplexPoint w).1 from
    funext fun w ↦ (he (simplexPoint w)).symm]
  exact hF.comp contDiff_simplexPoint_val

variable {k : Fin 2 → ℕ} {D : MovingGrid (ExtSimplex l) k} (C : StarProfile D)

/-- The profile read at the points over all vectors. -/
def profileFunction (z : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  C.profile (z.1, simplexPoint z.2)

/-- The tilted profiles, at times which move with the parameter. -/
def tiltedProfile (τ : (Fin (l + 1) → ℝ) → ℝ) (z : ℝ × ExtSimplex l) : ℝ :=
  spanTilted (profileFunction C) (pointValue C.straightStart) (pointValue C.straightEnd)
    (z.1, z.2.1, τ z.2.1)

variable (hC : IsSmoothProfile C.profile)
  (hlo : ∀ j, ExtSimplex.IsSmooth (D.lo 1 j)) (hhi : ∀ j, ExtSimplex.IsSmooth (D.hi 1 j))

/-- Inside the span the squeezed extension is the profile, and each one of the three parts of the
span is as for straight folds. -/
theorem profile_span {s : ExtSimplex l} {X : ℝ} (hX : X ∈ Icc (C.spanStart s) (C.spanEnd s)) :
    X ∈ C.foldSet s ∧ C.extension (X, s) = C.profile (X, s) ∧
      deriv (fun Y ↦ C.extension (Y, s)) X = deriv (fun Y ↦ C.profile (Y, s)) X :=
  C.extension_of_mem hX

include hC hlo hhi

/-- **There is room for the tilt of a star profile.** -/
theorem isTiltRoom_starProfile :
    IsTiltRoom (profileFunction C) (pointValue C.straightStart) (pointValue C.straightEnd)
      (pointValue C.spanStart) (pointValue C.spanEnd) (pointValue (D.lo 1 0))
      (pointValue (D.hi 1 (Fin.last _))) := by
  obtain ⟨G, hG, hGμ⟩ := hC
  have hC' : IsSmoothProfile C.profile := ⟨G, hG, hGμ⟩
  have hlow : ∀ {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1),
      ContDiff ℝ ∞ (pointValue (C.lowerPoint θ h₀ h₁)) := fun h₀ h₁ ↦
    contDiff_pointValue (isSmooth_lowerPoint C hC' hlo hhi h₀ h₁)
  have hup : ∀ {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1),
      ContDiff ℝ ∞ (pointValue (C.upperPoint θ h₀ h₁)) := fun h₀ h₁ ↦
    contDiff_pointValue (isSmooth_upperPoint C hC' hlo hhi h₀ h₁)
  have hlt := fun w ↦ C.points_lt (simplexPoint w)
  have hend : ∀ w, C.profile (C.spanStart (simplexPoint w), simplexPoint w) =
        lowerLevel D (1 / 6) (simplexPoint w) ∧
      C.profile (C.spanEnd (simplexPoint w), simplexPoint w) =
        upperLevel D (1 / 6) (simplexPoint w) := fun w ↦
    ⟨(C.lowerPoint_spec _ _ _).2, (C.upperPoint_spec _ _ _).2⟩
  have hlev : ∀ s, lowerLevel D (1 / 6) s ≤ lowerLevel D (1 / 3) s ∧
      upperLevel D (1 / 3) s ≤ upperLevel D (1 / 6) s ∧
      D.lo 1 0 s < lowerLevel D (1 / 6) s ∧ upperLevel D (1 / 6) s < D.hi 1 (Fin.last _) s ∧
      lowerLevel D (1 / 3) s < upperLevel D (1 / 3) s := fun s ↦ by
    have := D.lo_lt_hi 1 0 s
    have := D.lo_lt_hi 1 (Fin.last _) s
    have := D.monotone_lo 1 s (Fin.zero_le (Fin.last (k 1)))
    have := D.monotone_hi 1 s (Fin.zero_le (Fin.last (k 1)))
    simp only [lowerLevel, upperLevel, ContinuousMap.coe_mk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact
    { smooth := by
        rw [show profileFunction C = fun z ↦ G (z.1, (simplexPoint z.2).1) from
          funext fun z ↦ (hGμ _ _).symm]
        exact hG.comp (contDiff_fst.prodMk (contDiff_simplexPoint_val.comp contDiff_snd))
      third := fun X w ↦ C.third (simplexPoint w) X
      contDiff_left := hlow (θ := 1 / 3) _ _
      contDiff_right := hup (θ := 1 / 3) _ _
      lt := fun w ↦ (hlt w).2.1
      rise_left := fun w ↦ by
        show 0 < deriv (fun Y ↦ C.profile (Y, simplexPoint w)) (C.straightStart (simplexPoint w))
        rw [← (profile_span C ⟨(hlt w).1.le, ((hlt w).2.1.trans (hlt w).2.2).le⟩).2.2]
        exact (C.extension_left (hlt w).1 le_rfl).2
      rise_right := fun w ↦ by
        show 0 < deriv (fun Y ↦ C.profile (Y, simplexPoint w)) (C.straightEnd (simplexPoint w))
        rw [← (profile_span C ⟨((hlt w).1.trans (hlt w).2.1).le, (hlt w).2.2.le⟩).2.2]
        exact (C.extension_right le_rfl (hlt w).2.2).2
      contDiff_outer_left := hlow (θ := 1 / 6) _ _
      contDiff_outer_right := hup (θ := 1 / 6) _ _
      outer_left := fun w ↦ (hlt w).1.le
      outer_right := fun w ↦ (hlt w).2.2.le
      contDiff_bot := contDiff_pointValue (hlo 0)
      contDiff_top := contDiff_pointValue (hhi _)
      bot_lt := fun w ↦ (hlev _).2.2.1.trans_le (hend w).1.ge
      lt_top := fun w ↦ (hend w).2.le.trans_lt (hlev _).2.2.2.1
      le_ends := fun w ↦ by
        show C.profile (_, _) ≤ C.profile (_, _)
        obtain ⟨e₁, e₂, -, -, e₃⟩ := hlev (simplexPoint w)
        rw [show pointValue C.spanStart w = C.spanStart (simplexPoint w) from rfl,
          show pointValue C.spanEnd w = C.spanEnd (simplexPoint w) from rfl, (hend w).1, (hend w).2]
        linarith
      window := fun w X hX h₀ ↦ by
        obtain ⟨-, e, e'⟩ := profile_span C (Ioo_subset_Icc_self hX)
        change deriv (fun Y ↦ C.profile (Y, simplexPoint w)) X = 0 at h₀
        rw [← e'] at h₀
        have hmid : X ∈ Icc (C.straightStart (simplexPoint w)) (C.straightEnd (simplexPoint w)) :=
          ⟨not_lt.1 fun h ↦ (C.extension_left hX.1 h.le).2.ne' h₀,
            not_lt.1 fun h ↦ (C.extension_right h.le hX.2).2.ne' h₀⟩
        obtain ⟨v₁, v₂⟩ := C.isStraightFold_squeeze.window _ X hmid h₀
        show C.profile (X, simplexPoint w) ∈ Icc (C.profile (_, _)) (C.profile (_, _))
        rw [show pointValue C.spanStart w = C.spanStart (simplexPoint w) from rfl,
          show pointValue C.spanEnd w = C.spanEnd (simplexPoint w) from rfl, (hend w).1, (hend w).2,
          ← e]
        exact ⟨(hlev _).1.trans v₁.le, v₂.le.trans (hlev _).2.1⟩ }

/-- **Each stage of the tilt is a straight fold** over the squeezed intervals. -/
theorem isStraightFold_tiltedProfile {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (h0 : ∀ w, 0 ≤ τ w) :
    IsStraightFold C.squeezedGrid (tiltedProfile C τ) C.straightStart C.straightEnd := by
  have h := isTiltRoom_starProfile C hC hlo hhi
  have hs := C.isStraightFold_squeeze
  have hlt := C.points_lt
  have espan : ∀ s, C.squeezedGrid.lo 0 0 s = C.spanStart s ∧
      C.squeezedGrid.hi 0 (Fin.last _) s = C.spanEnd s :=
    fun s ↦ ⟨if_pos (C.first_zero_last s).1, if_neg (C.first_zero_last s).2⟩
  have hg : ∀ X (s : ExtSimplex l), profileFunction C (X, s.1) = C.profile (X, s) := fun X s ↦ by
    simp [profileFunction, simplexPoint_val]
  have hd : ∀ X (s : ExtSimplex l), deriv (fun Y ↦ profileFunction C (Y, s.1)) X =
      deriv (fun Y ↦ C.profile (Y, s)) X := fun X s ↦ by simp only [hg]
  refine
    { smooth := ?_
      third := fun s X ↦ ?_
      inside := hs.inside
      first := hs.first
      left := fun s X h₀ h₁ ↦ ?_
      right := fun s X h₀ h₁ ↦ ?_
      rise := fun s X hX j hj ↦ ?_
      window := fun s X hX hX₀ ↦ ?_ }
  · exact IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × (Fin (l + 1) → ℝ) ↦ spanTilted (profileFunction C)
        (pointValue C.straightStart) (pointValue C.straightEnd) (z.1, z.2, τ z.2))
      (h.contDiff_spanTilted.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
        (hτ.comp contDiff_snd)))) (φ := fun s : ExtSimplex l ↦ s.1) continuous_subtype_val _
  · show 0 < iteratedDeriv (1 + 2) (fun Y ↦ spanTilted _ _ _ (Y, s.1, τ s.1)) X
    rw [h.iteratedDeriv_spanTilted 1 X (τ s.1) s.1]
    exact h.third X s.1
  · obtain ⟨v₁, v₂⟩ := hs.left s X h₀ h₁
    obtain ⟨-, e, e'⟩ := profile_span C ⟨((espan s).1 ▸ h₀).le,
      h₁.trans ((hlt s).2.1.trans (hlt s).2.2).le⟩
    exact ⟨(h.spanTilted_le_of_le (X := X) (w := s.1) (τ := τ s.1) (h0 _)
        (by simpa using h₁)).trans (by rwa [hg, ← e]),
      h.deriv_spanTilted_pos_of_pos (X := X) (w := s.1) (τ := τ s.1) (h0 _)
        (by rwa [hd, ← e'])⟩
  · obtain ⟨v₁, v₂⟩ := hs.right s X h₀ h₁
    obtain ⟨-, e, e'⟩ := profile_span C ⟨((hlt s).1.trans (hlt s).2.1).le.trans h₀,
      ((espan s).2 ▸ h₁).le⟩
    exact ⟨le_trans (by rwa [hg, ← e])
        (h.le_spanTilted_of_ge (X := X) (w := s.1) (τ := τ s.1) (h0 _) (by simpa using h₀)),
      h.deriv_spanTilted_pos_of_pos (X := X) (w := s.1) (τ := τ s.1) (h0 _)
        (by rwa [hd, ← e'])⟩
  · have hX' : X ∈ Icc (pointValue C.straightStart s.1) (pointValue C.straightEnd s.1) := by
      rwa [pointValue_val, pointValue_val]
    refine h.deriv_pos_of_level (w := s.1) (X := X) (τ := τ s.1) (h0 _) hX'
      (L := Icc (C.squeezedGrid.lo 1 j s) (C.squeezedGrid.hi 1 j s)) (fun v hv Y hY e ↦ ?_) hj
    rw [pointValue_val, pointValue_val] at hY
    obtain ⟨-, e₁, e₂⟩ := profile_span C (Icc_subset_Icc (hlt s).1.le (hlt s).2.2.le hY)
    rw [hd, ← e₂]
    rw [hg, ← e₁] at e
    exact hs.rise s Y hY j (e ▸ hv)
  · obtain ⟨-, c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ :=
      h.exists_criticalValues (X := X) (w := s.1) (τ := τ s.1) (h0 _) (by simpa using hX) hX₀.le
    simp only [pointValue_val] at hc₁ hc₂
    have key : ∀ c ∈ Icc (C.straightStart s) (C.straightEnd s),
        deriv (fun Y ↦ profileFunction C (Y, s.1)) c = 0 →
        profileFunction C (c, s.1) ∈
          Ioo (C.squeezedGrid.lo 1 0 s) (C.squeezedGrid.hi 1 (Fin.last _) s) := fun c hc' ec ↦ by
      obtain ⟨-, d₁, d₂⟩ := profile_span C (Icc_subset_Icc (hlt s).1.le (hlt s).2.2.le hc')
      rw [hd, ← d₂] at ec
      rw [hg, ← d₁]
      exact hs.window s c hc' ec
    exact ⟨(key c₂ ⟨hc₁.le.trans hc, hc₂.le⟩ e₂).1.trans_le hv.1,
      hv.2.trans_lt (key c₁ ⟨hc₁.le, hc.trans hc₂.le⟩ e₁).2⟩

/-- **At time one the tilted profile has no critical point on the span.** -/
theorem deriv_tiltedProfile_pos {τ : (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l}
    (hτ : τ s.1 = 1) {X : ℝ} (hX : X ∈ Ioo (C.spanStart s) (C.spanEnd s)) :
    0 < deriv (fun Y ↦ tiltedProfile C τ (Y, s)) X := by
  have h := isTiltRoom_starProfile C hC hlo hhi
  have hd : deriv (fun Y ↦ profileFunction C (Y, s.1)) X =
      deriv (fun Y ↦ C.extension (Y, s)) X := by
    rw [(profile_span C (Ioo_subset_Icc_self hX)).2.2]
    simp [profileFunction, simplexPoint_val]
  simp only [tiltedProfile, hτ]
  by_cases h₁ : X ∈ Icc (C.straightStart s) (C.straightEnd s)
  · exact h.deriv_spanTilted_pos (by simpa using h₁)
  refine h.deriv_spanTilted_pos_of_pos zero_le_one (hd ▸ ?_)
  rcases not_and_or.1 h₁ with h₂ | h₂
  · exact (C.extension_left hX.1 (not_le.1 h₂).le).2
  · exact (C.extension_right (not_le.1 h₂).le hX.2).2

end TangleGeneral.Higher
