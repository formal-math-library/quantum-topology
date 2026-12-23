import Canon.TangleGeneral.Slices.Proofs.StraightenEnd
import Canon.TangleGeneral.Slices.Proofs.WaitFraming

/-!
# Straightening to the middle level without moving the intervals

A family without critical points of the last time straightens over its own intervals: by values
at the vertices, the time is first contracted to the middle of its span and the straightened
paths then wait.  With all values zero nothing changes, with all one the family is the product
of its middle slice, with waiting labels, and its intervals.

## Main definitions

* `TangleGeneral.Slices.straightLevel σ hσ c`: the stage given by values at the vertices.

## Main results

* `TangleGeneral.Slices.straightLevel_one`: the last stage is the product with the slice.
* `TangleGeneral.Slices.straightLevel_spatial`, `straightLevel_reindex`: naturality.
-/

open Set HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l m : ℕ}

/-- The share of contraction of a stage: all of it from the value one half on. -/
def levelWeight (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  Real.smoothTransition (2 * ExtSimplex.affine c s)

/-- It is smooth. -/
theorem isSmooth_levelWeight (c : Fin (l + 1) → ℝ) : ExtSimplex.IsSmooth (levelWeight c) :=
  (ExtSimplex.isSmooth_affine c).comp_contDiff (φ := fun a : ℝ => Real.smoothTransition (2 * a))
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

/-- The rate of the change of time of a stage. -/
def levelRate (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : unitInterval :=
  ⟨1 - levelWeight c s, sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The offset of the change of time of a stage, towards the middle. -/
def levelOffset {K : ℕ} (T : IntSimplex K l) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  levelWeight c s * spanMiddle T s

/-- The share of waiting of a stage: none up to the value one half. -/
def levelDelay (c : Fin (l + 1) → ℝ) : C(ExtSimplex l, unitInterval) :=
  ⟨fun s => projIcc 0 1 zero_le_one (2 * ExtSimplex.affine c s - 1), continuous_projIcc.comp
    ((continuous_const.mul (ExtSimplex.isSmooth_affine c).continuous).sub continuous_const)⟩

/-- The change of time of a stage carries the boxes into themselves. -/
theorem isTimeChangeInto_level {k : Fin (e + n + 1) → ℕ} (I : ∀ i, IntSimplex (k i) l)
    (c : Fin (l + 1) → ℝ) :
    IsTimeChangeInto (d := e + n) (fun s => (levelRate c s : ℝ))
      (levelOffset (I (lastBox (e + n))) c) I I where
  smooth_rate := (ExtSimplex.isSmooth_const 1).sub (isSmooth_levelWeight c)
  smooth_offset := (isSmooth_levelWeight c).mul (isSmooth_spanMiddle _)
  eq_of_ne _ _ := rfl
  mapsTo s t h₁ h₂ := by
    have hw₀ : 0 ≤ levelWeight c s := Real.smoothTransition.nonneg _
    have hw₁ : levelWeight c s ≤ 1 := Real.smoothTransition.le_one _
    have hab := (I (lastBox (e + n))).a_zero_lt_b_last s
    change _ < (1 - levelWeight c s) * t + levelWeight c s * spanMiddle (I (lastBox (e + n))) s ∧
      (1 - levelWeight c s) * t + levelWeight c s * spanMiddle (I (lastBox (e + n))) s < _
    simp only [spanMiddle]
    rcases hw₁.eq_or_lt with h | h
    · rw [h]
      constructor <;> linarith
    · constructor <;> nlinarith

variable {k k' : Fin (e + n + 1) → ℕ} (σ : TangSimplex r e (n + 1) k l)
  (hσ : IsRegular σ.toPBordSimplex) (c : Fin (l + 1) → ℝ)

/-- **A stage of straightening to the middle level.** -/
def straightLevel : TangSimplex r e (n + 1) k l :=
  waitFraming (e := e) (n := n + 1)
    (timeChangeTang σ hσ (levelRate c) (levelOffset (σ.I (lastBox (e + n))) c) σ.I
      (isTimeChangeInto_level σ.I c)) (levelDelay c)

/-- The stages have no critical points of the last time. -/
theorem isRegular_straightLevel : IsRegular (straightLevel σ hσ c).toPBordSimplex :=
  isRegular_waitFraming _ (isRegular_timeChangeTang _ _ _ _ _ _) _

/-- **With all values zero nothing changes.** -/
theorem straightLevel_zero : straightLevel σ hσ (fun _ => 0) = σ := by
  have hw : ∀ s : ExtSimplex l, levelWeight (fun _ => (0 : ℝ)) s = 0 := fun s => by
    rw [levelWeight, ExtSimplex.affine_zero, mul_zero,
      Real.smoothTransition.zero_of_nonpos le_rfl]
  have hv : levelDelay (fun _ : Fin (l + 1) => (0 : ℝ)) = ContinuousMap.const _ 0 :=
    ContinuousMap.ext fun s => by
      change projIcc 0 1 zero_le_one _ = _
      rw [ExtSimplex.affine_zero]
      exact projIcc_of_le_left _ (by norm_num)
  rw [straightLevel, hv, waitFraming_zero]
  exact timeChangeTang_eq_self σ hσ _ _ _ _ (fun s => Subtype.ext (by simp [levelRate, hw]))
    (fun s => by simp [levelOffset, hw]) rfl

/-- **With all values one it is the product of the middle slice, with waiting labels, and the
intervals.** -/
theorem straightLevel_one :
    straightLevel σ hσ (fun _ => 1) =
      suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)))
        labelPath_start labelPath_end
        (Labels.LabelledSimplex.move ((delayLabel _ _).comp
          (ContinuousMap.prodMk (ContinuousMap.const _ 0) ContinuousMap.snd))
          (fun _ _ => rfl) (ContinuousMap.const _ (0 : unitInterval)) (sliceSimplex σ hσ))
        (σ.I (Fin.last (e + n))) := by
  have hw : ∀ s : ExtSimplex l, levelWeight (fun _ => (1 : ℝ)) s = 1 := fun s => by
    rw [levelWeight, ExtSimplex.affine_one, Real.smoothTransition.one_of_one_le (by norm_num)]
  have hC : levelOffset (σ.I (lastBox (e + n))) (fun _ => 1) =
      spanMiddle (σ.I (lastBox (e + n))) := funext fun s => by simp [levelOffset, hw]
  have hv : levelDelay (fun _ : Fin (l + 1) => (1 : ℝ)) = ContinuousMap.const _ 1 :=
    ContinuousMap.ext fun s => by
      change projIcc 0 1 zero_le_one _ = _
      rw [ExtSimplex.affine_one]
      exact projIcc_of_right_le _ (by norm_num)
  rw [straightLevel, hv, ← waitFraming_suspLabelledSimplex]
  refine congrArg (fun τ => waitFraming (e := e) (n := n + 1) τ (ContinuousMap.const _ 1)) ?_
  refine timeChangeTang_eq_susp σ hσ _ _ _ _ (fun s => Subtype.ext (by simp [levelRate, hw]))
    (labelPath (inclTime r (e + n)) (basePoint r e (n + 1))) labelPath_start labelPath_end
    (sliceSimplex σ hσ) (fun _ => rfl) ?_ ?_
  · rw [hC]
    exact fun _ => Iff.rfl
  · rw [hC]
    exact fun _ _ _ => rfl

/-- **Stages commute with maps of parameters.** -/
theorem straightLevel_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    TangSimplex.spatial (e := e) (n := n + 1) f (straightLevel σ hσ c) =
      straightLevel (TangSimplex.spatial (e := e) (n := n + 1) f σ) (hσ.spatial f) (c ∘ f) := by
  have hw : ∀ s : ExtSimplex m, levelWeight c (ExtSimplex.map f s) = levelWeight (c ∘ f) s :=
    fun s => by rw [levelWeight, ExtSimplex.affine_map]; rfl
  have hR : ∀ s : ExtSimplex m, levelRate c (ExtSimplex.map f s) = levelRate (c ∘ f) s :=
    fun s => Subtype.ext (congrArg (1 - ·) (hw s))
  have hC : ∀ s : ExtSimplex m, levelOffset (σ.I (lastBox (e + n))) c (ExtSimplex.map f s) =
      levelOffset ((σ.I (lastBox (e + n))).spatial f) (c ∘ f) s := fun s => by
    rw [levelOffset, hw]
    rfl
  have hv : (levelDelay c).comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ =
      levelDelay (c ∘ f) := ContinuousMap.ext fun s => by
    change projIcc 0 1 zero_le_one (2 * ExtSimplex.affine c (ExtSimplex.map f s) - 1) = _
    rw [ExtSimplex.affine_map]
    rfl
  rw [straightLevel, waitFraming_spatial, hv]
  refine congrArg (fun τ => waitFraming (e := e) (n := n + 1) τ (levelDelay (c ∘ f))) ?_
  have hx : ∀ x : Total r (e + n + 1) m,
      Total.timeChange (fun s => (levelRate c s : ℝ))
          (levelOffset (σ.I (lastBox (e + n))) c) (Total.map f x) =
        Total.map f (Total.timeChange (fun s => (levelRate (c ∘ f) s : ℝ))
          (levelOffset ((σ.I (lastBox (e + n))).spatial f) (c ∘ f)) x) := fun x => by
    simp only [Total.timeChange, Total.map, hR, hC]
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun x => ?_))
    fun s v hv₁ hv₂ t => ?_
  · change Total.timeChange _ _ (Total.map f x) ∈ σ.M ∧ (Total.map f x).2 ∈ boxFamily σ.I ↔
      Total.map f (Total.timeChange _ _ x) ∈ σ.M ∧
        x.2 ∈ boxFamily fun i => (σ.I i).spatial f
    rw [hx]
    rfl
  · have key : ∀ (ρ' : unitInterval) (C' : ℝ), levelRate c (ExtSimplex.map f s) = ρ' →
        levelOffset (σ.I (lastBox (e + n))) c (ExtSimplex.map f s) = C' →
        ∀ (h₁ : fibreTimeChange r (e + n) (levelRate c (ExtSimplex.map f s))
              (levelOffset (σ.I (lastBox (e + n))) c (ExtSimplex.map f s)) v ∈
            fibre σ.M (ExtSimplex.map f s))
          (h₂ : fibreTimeChange r (e + n) ρ' C' v ∈ fibre σ.M (ExtSimplex.map f s)),
        straightPath (lastVec r (e + n)) (basePoint r e (n + 1))
            ((unitInterval.symm (levelRate c (ExtSimplex.map f s)),
              regularPaths σ hσ ⟨(_, ExtSimplex.map f s), h₁⟩), t) =
          straightPath (lastVec r (e + n)) (basePoint r e (n + 1))
            ((unitInterval.symm ρ', regularPaths σ hσ ⟨(_, ExtSimplex.map f s), h₂⟩), t) := by
      rintro _ _ rfl rfl h₁ h₂
      rfl
    exact key _ _ (hR s) (hC s) ((fibre_timeChangeSimplex σ hσ _ _ _
      (isTimeChangeInto_level σ.I c) (ExtSimplex.map f s)).subset hv₁).1
      ((fibre_timeChangeSimplex (TangSimplex.spatial (e := e) (n := n + 1) f σ) (hσ.spatial f) _ _ _
        (isTimeChangeInto_level _ (c ∘ f)) s).subset hv₂).1

/-- **Stages commute with selections that keep the middle**, where there are points. -/
theorem straightLevel_reindex (g : ∀ i : Fin (e + n + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (hg : σ.M.Nonempty → ∀ s,
      spanMiddle ((σ.I (lastBox (e + n))).reindex (g (lastBox (e + n)))) s =
        spanMiddle (σ.I (lastBox (e + n))) s) :
    TangSimplex.reindex (e := e) (n := n + 1) g (straightLevel σ hσ c) =
      straightLevel (TangSimplex.reindex (e := e) (n := n + 1) g σ) (hσ.reindex g) c := by
  rw [straightLevel, waitFraming_reindex]
  refine congrArg (fun τ => waitFraming (e := e) (n := n + 1) τ (levelDelay c)) ?_
  rcases σ.M.eq_empty_or_nonempty with hM | hM
  · have h₁ : (TangSimplex.reindex (e := e) (n := n + 1) g
        (timeChangeTang σ hσ (levelRate c) (levelOffset (σ.I (lastBox (e + n))) c) σ.I
          (isTimeChangeInto_level σ.I c))).M = ∅ :=
      Set.subset_empty_iff.1 fun x hx =>
        (timeChangeTang_M_eq_empty σ hσ _ _ _ _ hM).subset hx.1
    have h₂ := timeChangeTang_M_eq_empty (TangSimplex.reindex (e := e) (n := n + 1) g σ)
      (hσ.reindex g) (levelRate c)
      (levelOffset ((TangSimplex.reindex (e := e) (n := n + 1) g σ).I (lastBox (e + n))) c) _
      (isTimeChangeInto_level _ c)
      (Set.subset_empty_iff.1 fun x hx => hM.subset hx.1)
    exact TangSimplex.ext_framing (PBordSimplex.ext rfl (h₁.trans h₂.symm))
      fun s v hv => absurd hv (fun h => (h₁.subset h).elim)
  · have hC : levelOffset ((σ.I (lastBox (e + n))).reindex (g (lastBox (e + n)))) c =
        levelOffset (σ.I (lastBox (e + n))) c := funext fun s => by
      rw [levelOffset, hg hM s]
      rfl
    have key : ∀ C (h : IsTimeChangeInto (d := e + n) (fun s => (levelRate c s : ℝ)) C
        (TangSimplex.reindex (e := e) (n := n + 1) g σ).I fun i => (σ.I i).reindex (g i)),
        C = levelOffset (σ.I (lastBox (e + n))) c →
        TangSimplex.reindex (e := e) (n := n + 1) g (timeChangeTang σ hσ (levelRate c)
            (levelOffset (σ.I (lastBox (e + n))) c) σ.I (isTimeChangeInto_level σ.I c)) =
          timeChangeTang (TangSimplex.reindex (e := e) (n := n + 1) g σ) (hσ.reindex g)
            (levelRate c) C (fun i => (σ.I i).reindex (g i)) h := by
      rintro C h rfl
      exact timeChangeTang_reindex σ hσ _ _ _ _ g h
    exact key _ (isTimeChangeInto_level _ c) hC

end TangleGeneral.Slices
