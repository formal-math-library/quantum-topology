import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossFlattened
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossSqueezed
import Canon.TangleGeneral.Higher.Proofs.Birth.LegSetting
import Canon.TangleGeneral.Higher.Proofs.Birth.ShiftRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltCut

/-!
# The cuts of the contraction after flattening onto a shifted profile

Let a family be flattened along the profile of a star less a shift onto its squeezed span and let
the intervals of the rows be narrowed.  The fold then moves to the shifted profile, and the points
within the bound of it in the horizontal coordinates and within the magnified size in the last time
come from the core.  So where rows steep and narrow around the core fit the narrowed intervals,
the contraction across the axis into the boxes squeezed again has its cuts.

## Main results

* `TangleGeneral.Higher.FoldStar.profile_mem_levels`: the values over the squeezed span.
* `TangleGeneral.Higher.foldPoints_shifted`: the fold.
* `TangleGeneral.Higher.unflattenMove_acrossSource_mem_legCore`: the sources come from the core.
* `TangleGeneral.Higher.hasAcrossCuts_shifted`: **the cuts.**
-/

open Set Function HigherBord HigherTangle
open CobordismLow.Sites (lowerLevel upperLevel isLevel_lowerLevel isLevel_upperLevel)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- Over the squeezed span the profile keeps a sixth of the end intervals from the levels. -/
theorem FoldStar.profile_mem_levels (C : FoldStar σ) (hn : 0 < n) {s : ExtSimplex l} {X : ℝ}
    (hX : X ∈ Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
      ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)) :
    C.toProfile.profile (X, s) ∈
      Icc ((σ.I (Fin.last (k + n))).a 0 s + 1 / 6 * ((σ.I (Fin.last (k + n))).b 0 s -
          (σ.I (Fin.last (k + n))).a 0 s))
        ((σ.I (Fin.last (k + n))).b (Fin.last _) s - 1 / 6 *
          ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
            (σ.I (Fin.last (k + n))).a (Fin.last _) s)) := by
  obtain ⟨e₀, e₁⟩ := foldIntervals_one_span C.toProfile C.isSmooth hn s
  have hXC := (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn hX).1
  rw [e₀, e₁] at hX
  refine ⟨not_lt.1 fun h ↦ ((C.toProfile.star.lt_levelPoint_iff C.toProfile.smooth
    (isLevel_lowerLevel (by norm_num) (by norm_num)) hXC).1 h).not_ge hX.1, ?_⟩
  rcases hX.2.eq_or_lt with rfl | h
  · exact ((C.toProfile.star.levelPoint_spec
      (isLevel_upperLevel (by norm_num) (by norm_num)) s).2).le
  · exact ((C.toProfile.star.lt_levelPoint_iff C.toProfile.smooth
      (isLevel_upperLevel (by norm_num) (by norm_num)) hXC).2 h).le

/-- The fold over the squeezed span is in the core and reaches the shifted profile. -/
theorem FoldStar.exists_foldPoint_shifted (C : FoldStar σ) (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    (e : ℝ × (Fin (l + 1) → ℝ) → ℝ) (Λ : (Fin (l + 1) → ℝ) → ℝ) {s : ExtSimplex l} {X : ℝ}
    (hX : X ∈ Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
      ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)) :
    ∃ a ∈ foldPoints σ (X, s), (a, s) ∈ legCore σ.I ∧ C.shiftedProfile e (Λ s.1) s X =
      a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - C.shiftedLevel e (X, s.1)) := by
  obtain ⟨⟨x, a, t⟩, ha, ht, haX, hf⟩ := C.onFold s X
    (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn hX).1
  obtain rfl := Subsingleton.elim x 0
  obtain rfl : t = s := ht
  have hal : a (Fin.last (k + n)) = C.toProfile.profile (X, t) := by
    rw [← haX]
    exact (C.isFold _ ha hf).2
  refine ⟨a, ⟨ha, hf, haX⟩, foldPoint_mem_legCore hn hc C hX ⟨ha, hf, haX⟩, ?_⟩
  simp only [FoldStar.shiftedProfile, FoldStar.shiftedLevel, profileFunction, simplexPoint_val, hal]
  ring

/-- **The fold after flattening onto a shifted profile**: it is over the squeezed span, at the
shifted profile, with the other coordinates of the fold. -/
theorem foldPoints_shifted (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    {C : FoldStar σ} {e : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {Λ : (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ) (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
    (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (y, s.1), s) ∈ σ.M)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s))
    {s : ExtSimplex l} {X : ℝ} {a : Fin (k + (n + 1)) → ℝ} (ha : a ∈ foldPoints τ (X, s)) :
    X ∈ Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s) ∧
      a (Fin.last (k + n)) = C.shiftedProfile e (Λ s.1) s X ∧
      ∀ i, i ≠ Fin.last (k + n) → a i = foldPoint σ (X, s) i := by
  obtain ⟨ha₀, -, hal⟩ := unflattenMove_mem_foldPoints
    (b := fun t ↦ C.shiftedProfile e (Λ t.1) t) (Z := legCore σ.I)
    (fun t ↦ hR.contDiff_shiftedLevel.comp (contDiff_id.prodMk contDiff_const))
    (fun t ↦ hR.contDiff_shiftedProfile _ t) (fun t ↦ hR.third t _ ⟨hΛ t, le_rfl⟩) hn hΛ hτ
    (fun t Y hY ↦ C.exists_foldPoint_shifted hn hc e Λ (hspan t hY)) hc ha
  refine ⟨hspan s (mem_Ioo.2 (by simpa only [ha.2.2] using (τ.subset_box _ ha.1) (axisDir k n))),
    hal, fun i hi ↦ ?_⟩
  rw [← hc.foldPoints_eq hn ha₀ (foldPoint_mem (z := (X, s)) ⟨_, ha₀⟩)]
  simp [unflattenMove, hi]

/-- **The sources of the contraction come from the core**: after flattening onto a shifted
profile, where a point is within the gap of the fold in the horizontal coordinates and the
magnified width is under a twelfth of the end intervals of the last time. -/
theorem unflattenMove_acrossSource_mem_legCore (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    (hcτ : HasMemberCharts τ p) {C : FoldStar σ} {e : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {Λ : (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ) (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
    {T : (Fin (l + 1) → ℝ) → ℝ} (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (y, s.1), s) ∈ σ.M)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s))
    (hwin : ∀ s, (σ.I (Fin.last (k + n))).a 0 s ≤ (τ.I (Fin.last (k + n))).a 0 s ∧
      (τ.I (Fin.last (k + n))).b (Fin.last _) s ≤ (σ.I (Fin.last (k + n))).b (Fin.last _) s)
    (W gap : ExtSimplex l → ℝ)
    (hgap : ∀ s, IsRowGap σ
      (fun s ↦ (foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
      (fun s ↦ (foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)
      s (gap s))
    (hwidth : ∀ s, (σ.I (Fin.last (k + n))).b (Fin.last _) s -
      (σ.I (Fin.last (k + n))).a 0 s ≤ W s)
    (hlevel : ∀ s, 12 * W s ≤ (1 + Λ s.1) * ((σ.I (Fin.last (k + n))).b 0 s -
        (σ.I (Fin.last (k + n))).a 0 s) ∧
      12 * W s ≤ (1 + Λ s.1) * ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
        (σ.I (Fin.last (k + n))).a (Fin.last _) s))
    {K' : Fin (k + (n + 1)) → ℕ} {J : ∀ i, IntSimplex (K' i) l}
    (hJ : boxFamily J ⊆ boxFamily τ.I) {z : Total 0 (k + (n + 1)) l}
    (hz : z ∈ acrossSet p τ.M T J) {a : Fin (k + (n + 1)) → ℝ}
    (ha : a ∈ foldPoints τ (z.2.1 (axisDir k n), z.2.2))
    (hnear : ∀ i, i ≠ Fin.last (k + n) → |z.2.1 i - a i| < gap z.2.2) :
    (unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
      (acrossSource p τ.M T z, z.2.2.1), z.2.2) ∈ legCore σ.I := by
  obtain ⟨hX, hal, hai⟩ := foldPoints_shifted hn hc hR hΛ hτ hspan ha
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last (k := k) hn
  have hsrc := acrossSource_eq_update hn hz hcτ ha
  set s := z.2.2
  obtain ⟨hT₀, hT₁⟩ := hT01 s
  intro i
  dsimp only
  by_cases hi : i = Fin.last (k + n)
  · subst hi
    have hw : |z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ W s := by
      obtain ⟨h₁, h₂⟩ := hJ hz.1 (Fin.last (k + n))
      obtain ⟨h₃, h₄⟩ := τ.subset_box _ ha.1 (Fin.last (k + n))
      obtain ⟨h₅, h₆⟩ := hwin s
      dsimp only at h₁ h₂ h₃ h₄
      refine le_trans ?_ (hwidth s)
      rw [abs_le]
      constructor <;> linarith
    have hΛ' : 0 < 1 + Λ s.1 := by linarith [hΛ s]
    have hval : unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (acrossSource p τ.M T z, s.1) (Fin.last (k + n)) = C.toProfile.profile
          (z.2.1 (axisDir k n), s) + T s.1 ^ 2 *
            (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))) / (1 + Λ s.1) := by
      have hX' : acrossSource p τ.M T z (axisDir k n) = z.2.1 (axisDir k n) := by
        rw [hsrc, update_of_ne hne]
        simp [ha.2.2]
      simp only [unflattenMove, update_self, hX']
      simp only [hsrc, update_self, hal, FoldStar.shiftedLevel, FoldStar.shiftedProfile,
        profileFunction, simplexPoint_val]
      field_simp
      ring
    have hsmall : |T s.1 ^ 2 * (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))) /
        (1 + Λ s.1)| ≤ W s / (1 + Λ s.1) := by
      rw [abs_div, abs_of_pos hΛ', abs_mul, abs_of_nonneg (sq_nonneg _)]
      gcongr
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hT₀ hT₁)).trans hw
    obtain ⟨e₁, e₂⟩ := abs_le.1 hsmall
    obtain ⟨p₁, p₂⟩ := C.profile_mem_levels hn hX
    obtain ⟨l₁, l₂⟩ := hlevel s
    have q₁ := (div_le_iff₀ hΛ').2
      (show W s ≤ 1 / 12 * ((σ.I (Fin.last (k + n))).b 0 s -
        (σ.I (Fin.last (k + n))).a 0 s) * (1 + Λ s.1) by linarith)
    have q₂ := (div_le_iff₀ hΛ').2
      (show W s ≤ 1 / 12 * ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
        (σ.I (Fin.last (k + n))).a (Fin.last _) s) * (1 + Λ s.1) by linarith)
    rw [hval]
    constructor <;> linarith
  · have hyi : unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (acrossSource p τ.M T z, s.1) i = a i + T s.1 * (z.2.1 i - a i) := by
      simp [unflattenMove, hsrc, hi]
    obtain ⟨o₁, o₂⟩ := (hgap s).outer
      (fun Y hY ↦ C.mem_foldSet (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn hY).1) hX hi
    have hlt : |T s.1 * (z.2.1 i - a i)| < gap s := by
      rw [abs_mul, abs_of_nonneg hT₀]
      exact ((mul_le_of_le_one_left (abs_nonneg _) hT₁).trans_lt (hnear i hi))
    obtain ⟨e₁, e₂⟩ := abs_lt.1 hlt
    have := (σ.I i).lt 0 s
    have := (σ.I i).lt (Fin.last _) s
    rw [← hai i hi] at o₁ o₂
    rw [hyi]
    constructor <;> linarith

/-- **The cuts of the contraction after flattening onto a shifted profile and narrowing the rows**,
into the boxes squeezed again. -/
theorem hasAcrossCuts_shifted (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hcτ : HasMemberCharts τ p)
    (C : FoldStar σ) (D : FoldStar τ) {e : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {Λ : (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ) (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
    {T : (Fin (l + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (y, s.1), s) ∈ σ.M)
    (lo hi : ExtSimplex l → ℝ)
    (hlo : ∀ s, lo s = (foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
    (hhi : ∀ s,
      hi s = (foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (lo s) (hi s))
    (hwin : ∀ s, (σ.I (Fin.last (k + n))).a 0 s ≤ (τ.I (Fin.last (k + n))).a 0 s ∧
      (τ.I (Fin.last (k + n))).b (Fin.last _) s ≤ (σ.I (Fin.last (k + n))).b (Fin.last _) s)
    (hkeep : ∀ i, i < axisDir k n → ¬ IsNarrowRow k n p i → ∀ j s, ∃ c,
      (σ.I i).a c s ≤ (τ.I i).a j s ∧ (τ.I i).b j s ≤ (σ.I i).b c s)
    (W δ eps r gap : ExtSimplex l → ℝ) (hδ : ∀ s, 0 < δ s)
    (hgap : ∀ s, IsRowGap σ lo hi s (gap s)) (heps : ∀ s, eps s ≤ gap s)
    (hwidth : ∀ s, (σ.I (Fin.last (k + n))).b (Fin.last _) s -
      (σ.I (Fin.last (k + n))).a 0 s ≤ W s)
    (hW : ∀ s, 2 * W s ≤ (1 + Λ s.1) * r s)
    (hlevel : ∀ s, 12 * W s ≤ (1 + Λ s.1) * ((σ.I (Fin.last (k + n))).b 0 s -
        (σ.I (Fin.last (k + n))).a 0 s) ∧
      12 * W s ≤ (1 + Λ s.1) * ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
        (σ.I (Fin.last (k + n))).a (Fin.last _) s))
    (hsteep : ∀ s, HasCoreChart p σ (legCore σ.I) s
      (IsRowSteep p (lo s) (hi s) (W s) (δ s) (Λ s.1)))
    (hnarrow : ∀ s, IsCrossNarrow p σ (legCore σ.I) s (lo s) (hi s) (eps s) (r s))
    (hrows : ∀ s, ∀ X ∈ foldSet τ s, ∀ i, IsNarrowRow k n p i →
      ∀ v ∈ Ioo ((τ.I i).a 0 s) ((τ.I i).b (Fin.last _) s),
        |v - foldPoint σ (X, s) i| ≤ r s)
    (hfar : ∀ s, ∀ X ∈ foldSet τ s, ∀ i, IsNarrowRow k n p i → ∀ j,
      foldPoint σ (X, s) i + δ s ≤ (τ.I i).a j s ∨ (τ.I i).b j s + δ s ≤ foldPoint σ (X, s) i) :
    HasAcrossCuts p τ T (foldIntervals D.toProfile D.isSmooth fun _ ↦ 1) := by
  obtain rfl : lo = fun s ↦ _ := funext hlo
  obtain rfl : hi = fun s ↦ _ := funext hhi
  have hroom := isAcrossRoom_squeezed (p := p) hn hcτ D
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last (k := k) hn
  have hJ := boxFamily_foldIntervals_subset D.toProfile D.isSmooth (fun _ ↦ 1) hn
  have hb₁ : ∀ s : ExtSimplex l, ContDiff ℝ ∞ (C.shiftedProfile e (Λ s.1) s) := fun s ↦
    hR.contDiff_shiftedProfile _ s
  have hg₁ : ∀ s : ExtSimplex l, ContDiff ℝ ∞ fun X ↦ C.shiftedLevel e (X, s.1) := fun s ↦
    hR.contDiff_shiftedLevel.comp (contDiff_id.prodMk contDiff_const)
  have h₃ : ∀ (s : ExtSimplex l) X, 0 < iteratedDeriv 3 (C.shiftedProfile e (Λ s.1) s) X :=
    fun s ↦ hR.third s _ ⟨hΛ s, le_rfl⟩
  have haxis := fun s X hX ↦ C.exists_foldPoint_shifted hn hc e Λ (s := s) (X := X) (hspan s hX)
  have hfrom := fun {s : ExtSimplex l} {X : ℝ} {a : Fin (k + (n + 1)) → ℝ}
    (ha : a ∈ foldPoints τ (X, s)) ↦ foldPoints_shifted hn hc hR hΛ hτ hspan ha
  refine hasAcrossCuts_flattened hg₁ hb₁ h₃ hroom hn hΛ hτ haxis hT hT01
    (fun j s ↦ D.exists_level_squeezed hn _ j s)
    (fun s X a ha hb ↦ D.notMem_axis_squeezed hn _ s X a ha hb)
    _ _ W δ eps r hδ hsteep hnarrow hW hc (fun z hz a ha hnear ↦ ?_) fun z hz ↦
      ⟨Icc_subset_uIcc (hspan z.2.2 (mem_Ioo.2 (hJ hz.1 (axisDir k n)))), fun a ha ↦ ?_⟩
  · exact unflattenMove_acrossSource_mem_legCore hn hc hcτ hR hΛ hT01 hτ hspan hwin W gap hgap
      hwidth hlevel hJ hz ha fun i hi ↦ (hnear i hi).trans_le (heps _)
  · obtain ⟨hX, -, hai⟩ := hfrom ha
    set s := z.2.2
    have hXτ : z.2.1 (axisDir k n) ∈ foldSet τ s := ⟨a, ha⟩
    obtain ⟨h₁, h₂⟩ := hJ hz.1 (Fin.last (k + n))
    obtain ⟨h₃, h₄⟩ := τ.subset_box _ ha.1 (Fin.last (k + n))
    obtain ⟨h₅, h₆⟩ := hwin s
    dsimp only at h₁ h₂ h₃ h₄
    refine ⟨(abs_le.2 ⟨by linarith, by linarith⟩).trans (hwidth s), fun i hi ↦ ?_,
      fun i hi j hl hh ↦ ?_, fun i hi hn' j ↦ ?_⟩
    · rw [hai i hi.ne.2]
      exact hrows s _ hXτ i hi _ (mem_Ioo.2 (hJ hz.1 i))
    · rw [foldIntervals_of_ne _ _ _ hi.ne.1 hi.ne.2] at hl hh
      rw [hai i hi.ne.2]
      rcases hfar s _ hXτ i hi j with e | e
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    · have hil : i ≠ Fin.last (k + n) := (hi.trans_le (Fin.le_last _)).ne
      rw [foldIntervals_of_ne _ _ _ hi.ne hil, hai i hil]
      obtain ⟨c, hc₁, hc₂⟩ := hkeep i hi hn' j s
      rcases (hgap s).2 _ hX i hil c with e | e
      · exact Or.inl (by linarith [heps s])
      · exact Or.inr (by linarith [heps s])

end TangleGeneral.Higher
