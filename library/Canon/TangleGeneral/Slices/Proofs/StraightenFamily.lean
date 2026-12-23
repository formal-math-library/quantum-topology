import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.TangleGeneral.StepTime
import Canon.TangleGeneral.Slices.Proofs.Straighten

/-!
# The stages of straightening of framed tangles

A framed family without critical points of the last time is straightened to the stage given by
values at the vertices: with `u` the smooth transition of their affine function, its last
intervals move by the convex combination with weight `u` to the interval of the framed point and
the last time is changed affinely, middle to middle, with the rate that goes to zero with `1 - u`.
This commutes with maps of parameters, and with all values zero nothing changes.

## Main definitions

* `TangleGeneral.Slices.straightStage σ hσ c`: the stage.

## Main results

* `TangleGeneral.Slices.straightStage_spatial`: stages commute with maps of parameters.
* `TangleGeneral.Slices.straightStage_zero`: the stage zero is the family.
-/

open Set HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l m K : ℕ}

/-- A quotient of smooth functions on an extended simplex with positive denominator is smooth. -/
theorem isSmooth_div {f g : ExtSimplex l → ℝ} (hf : ExtSimplex.IsSmooth f)
    (hg : ExtSimplex.IsSmooth g) (hpos : ∀ s, 0 < g s) :
    ExtSimplex.IsSmooth fun s => f s / g s := by
  obtain ⟨G, hG, hGg, hGr⟩ := hg.exists_extension_mem_range
  obtain ⟨F, hF, hFf⟩ := hf
  refine ⟨fun x => F x / G x, hF.div hG fun x => ?_, fun s => by simp only [hFf, hGg]⟩
  obtain ⟨s, hs⟩ := hGr x
  exact hs ▸ (hpos s).ne'

/-- The span of the intervals. -/
def spanWidth (I : IntSimplex K l) (s : ExtSimplex l) : ℝ := I.b (Fin.last K) s - I.a 0 s

/-- The span of the intervals has positive width. -/
theorem spanWidth_pos (I : IntSimplex K l) (s : ExtSimplex l) : 0 < spanWidth I s :=
  sub_pos.2 (I.a_zero_lt_b_last s)

/-- The rate of the change of time at a stage. -/
def stageRate (I : IntSimplex K l) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  (1 - ExtSimplex.stepTime c s) * spanWidth I s /
    ((1 - ExtSimplex.stepTime c s) * spanWidth I s + 2 * ExtSimplex.stepTime c s)

/-- The middle of the span of the intervals. -/
def spanMiddle (I : IntSimplex K l) (s : ExtSimplex l) : ℝ :=
  (I.a 0 s + I.b (Fin.last K) s) / 2

/-- The offset of the change of time at a stage: middle to middle. -/
def stageOffset (I : IntSimplex K l) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  spanMiddle I s -
    stageRate I c s * ((1 - ExtSimplex.stepTime c s) * spanMiddle I s - 2 * ExtSimplex.stepTime c s)

/-- The denominator of the rate of a stage is positive. -/
theorem stageDen_pos (I : IntSimplex K l) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    0 < (1 - ExtSimplex.stepTime c s) * spanWidth I s + 2 * ExtSimplex.stepTime c s := by
  have hw := spanWidth_pos I s
  have h₀ := (stepTime_mem c s).1
  rcases ((stepTime_mem c s).2).eq_or_lt with h | h
  · rw [h]
    norm_num
  · nlinarith

/-- The rate of a stage lies in the unit interval. -/
theorem stageRate_mem (I : IntSimplex K l) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    stageRate I c s ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg (sub_nonneg.2 ((stepTime_mem c s).2)) (spanWidth_pos I s).le)
      (stageDen_pos I c s).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right (by linarith [(stepTime_mem c s).1]))
      (stageDen_pos I c s).le⟩

/-- The width of the span is smooth. -/
theorem isSmooth_spanWidth (I : IntSimplex K l) : ExtSimplex.IsSmooth (spanWidth I) :=
  (I.smooth_b _).sub (I.smooth_a _)

/-- The rate of a stage is smooth. -/
theorem isSmooth_stageRate (I : IntSimplex K l) (c : Fin (l + 1) → ℝ) :
    ExtSimplex.IsSmooth (stageRate I c) :=
  isSmooth_div (((ExtSimplex.isSmooth_const 1).sub (isSmooth_stepTime c)).mul
    (isSmooth_spanWidth I))
    ((((ExtSimplex.isSmooth_const 1).sub (isSmooth_stepTime c)).mul
      (isSmooth_spanWidth I)).add
      ((ExtSimplex.isSmooth_const 2).mul (isSmooth_stepTime c))) (stageDen_pos I c)

/-- The offset of a stage is smooth. -/
theorem isSmooth_stageOffset (I : IntSimplex K l) (c : Fin (l + 1) → ℝ) :
    ExtSimplex.IsSmooth (stageOffset I c) := by
  have hm : ExtSimplex.IsSmooth (spanMiddle I) :=
    ((I.smooth_a 0).add (I.smooth_b _)).comp_contDiff (φ := fun x : ℝ => x / 2)
      (contDiff_id.div_const 2)
  exact hm.sub ((isSmooth_stageRate I c).mul
    ((((ExtSimplex.isSmooth_const 1).sub (isSmooth_stepTime c)).mul hm).sub
      ((ExtSimplex.isSmooth_const 2).mul (isSmooth_stepTime c))))

section Stage

variable {k : Fin (e + n + 1) → ℕ}

/-- The intervals of a stage. -/
def stageIntervals (I : ∀ i, IntSimplex (k i) l) (c : Fin (l + 1) → ℝ) :
    ∀ i, IntSimplex (k i) l :=
  Function.update I (lastBox (e + n))
    (IntSimplex.conv c (I (lastBox (e + n))) (pointTime _ l))

/-- The rate of a stage as a number of the unit interval. -/
def stageFactor (I : ∀ i, IntSimplex (k i) l) (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    unitInterval :=
  ⟨stageRate (I (lastBox (e + n))) c s, stageRate_mem _ c s⟩

/-- The change of time of a stage carries its boxes into the old ones. -/
theorem isTimeChangeInto_stage (I : ∀ i, IntSimplex (k i) l) (c : Fin (l + 1) → ℝ) :
    IsTimeChangeInto (d := e + n) (fun s => (stageFactor I c s : ℝ))
      (stageOffset (I (lastBox (e + n))) c) I (stageIntervals I c) where
  smooth_rate := isSmooth_stageRate _ c
  smooth_offset := isSmooth_stageOffset _ c
  eq_of_ne i hi := Function.update_of_ne hi _ _
  mapsTo s t h₁ h₂ := by
    simp only [stageIntervals, Function.update_self, IntSimplex.conv, pointTime,
      IntSimplex.constFamily] at h₁ h₂
    change (I (lastBox (e + n))).a 0 s < stageRate (I (lastBox (e + n))) c s * t +
        stageOffset (I (lastBox (e + n))) c s ∧
      stageRate (I (lastBox (e + n))) c s * t + stageOffset (I (lastBox (e + n))) c s <
        (I (lastBox (e + n))).b _ s
    set T := I (lastBox (e + n))
    set u := ExtSimplex.stepTime c s with hu
    change (1 - u) * T.a 0 s + u * (-3) < t at h₁
    change t < (1 - u) * T.b _ s + u * (-1) at h₂
    have hw := spanWidth_pos T s
    have hd := stageDen_pos T c s
    obtain ⟨hr₀, hr₁⟩ := stageRate_mem T c s
    have hr : stageRate T c s * ((1 - u) * spanWidth T s + 2 * u) = (1 - u) * spanWidth T s :=
      div_mul_cancel₀ _ hd.ne'
    have hu₀ : 0 ≤ u := (stepTime_mem c s).1
    simp only [stageOffset, spanMiddle, spanWidth] at hw hr ⊢
    rw [← hu]
    rcases hr₀.eq_or_lt with h | h
    · rw [← h]
      constructor <;> linarith
    · constructor <;> nlinarith

/-- **A framed family without critical points of the last time at a stage of straightening.** -/
def straightStage (σ : TangSimplex r e (n + 1) k l) (hσ : IsRegular σ.toPBordSimplex)
    (c : Fin (l + 1) → ℝ) : TangSimplex r e (n + 1) k l :=
  timeChangeTang σ hσ (stageFactor σ.I c) (stageOffset (σ.I (lastBox (e + n))) c)
    (stageIntervals σ.I c) (isTimeChangeInto_stage σ.I c)

/-- The stages have no critical point of the last time. -/
theorem isRegular_straightStage (σ : TangSimplex r e (n + 1) k l)
    (hσ : IsRegular σ.toPBordSimplex) (c : Fin (l + 1) → ℝ) :
    IsRegular (straightStage σ hσ c).toPBordSimplex :=
  isRegular_timeChangeTang _ _ _ _ _ _

/-- With all values zero nothing changes. -/
theorem straightStage_zero (σ : TangSimplex r e (n + 1) k l) (hσ : IsRegular σ.toPBordSimplex) :
    straightStage σ hσ (fun _ => 0) = σ := by
  have hR : ∀ s, stageRate (σ.I (lastBox (e + n))) (fun _ => 0) s = 1 := fun s => by
    simp [stageRate, ExtSimplex.stepTime_zero, (spanWidth_pos _ s).ne']
  refine timeChangeTang_eq_self _ _ _ _ _ _ (fun s => Subtype.ext (hR s))
    (fun s => by simp [stageOffset, hR, ExtSimplex.stepTime_zero]) ?_
  rw [stageIntervals, IntSimplex.conv_eq_left fun _ => rfl, Function.update_eq_self]

/-- With all values one the intervals are those of the framed point. -/
theorem stageIntervals_one (I : ∀ i, IntSimplex (k i) l) :
    stageIntervals I (fun _ => 1) = Function.update I (lastBox (e + n)) (pointTime _ l) := by
  rw [stageIntervals, IntSimplex.conv_eq_right fun _ => rfl]

/-- With all values one the rate vanishes. -/
theorem stageFactor_one (I : ∀ i, IntSimplex (k i) l) (s : ExtSimplex l) :
    stageFactor (e := e) (n := n) I (fun _ => 1) s = 0 :=
  Subtype.ext (by simp [stageFactor, stageRate, ExtSimplex.stepTime_one])

/-- With all values one the offset is the middle of the span. -/
theorem stageOffset_one (T : IntSimplex K l) (s : ExtSimplex l) :
    stageOffset T (fun _ => 1) s = spanMiddle T s := by
  simp [stageOffset, stageRate, ExtSimplex.stepTime_one]

/-- The rate of a stage commutes with maps of parameters. -/
theorem stageRate_map (I : IntSimplex K l) (f : Fin (m + 1) → Fin (l + 1))
    (c : Fin (l + 1) → ℝ) (s : ExtSimplex m) :
    stageRate I c (ExtSimplex.map f s) = stageRate (I.spatial f) (c ∘ f) s := by
  rw [stageRate, ExtSimplex.stepTime_map]
  rfl

/-- The offset of a stage commutes with maps of parameters. -/
theorem stageOffset_map (I : IntSimplex K l) (f : Fin (m + 1) → Fin (l + 1))
    (c : Fin (l + 1) → ℝ) (s : ExtSimplex m) :
    stageOffset I c (ExtSimplex.map f s) = stageOffset (I.spatial f) (c ∘ f) s := by
  rw [stageOffset, stageRate_map, ExtSimplex.stepTime_map]
  rfl

/-- **The stages commute with maps of parameters.** -/
theorem straightStage_spatial (σ : TangSimplex r e (n + 1) k l)
    (hσ : IsRegular σ.toPBordSimplex) (c : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1)) :
    TangSimplex.spatial (e := e) (n := n + 1) f (straightStage σ hσ c) =
      straightStage (TangSimplex.spatial (e := e) (n := n + 1) f σ) (hσ.spatial f) (c ∘ f) := by
  have hI : (fun i => (stageIntervals σ.I c i).spatial f) =
      stageIntervals (fun i => (σ.I i).spatial f) (c ∘ f) := by
    funext i
    by_cases hi : i = lastBox (e + n)
    · subst hi
      simp only [stageIntervals, Function.update_self]
      rw [IntSimplex.conv_spatial]
      rfl
    · simp only [stageIntervals, Function.update_of_ne hi]
  have hT : ∀ x : Total r (e + n + 1) m,
      Total.timeChange (fun s => (stageFactor σ.I c s : ℝ))
          (stageOffset (σ.I (lastBox (e + n))) c) (Total.map f x) =
        Total.map f (Total.timeChange
          (fun s => (stageFactor (fun i => (σ.I i).spatial f) (c ∘ f) s : ℝ))
          (stageOffset ((σ.I (lastBox (e + n))).spatial f) (c ∘ f)) x) := fun x => by
    simp only [Total.timeChange, Total.map, stageFactor, stageRate_map, stageOffset_map]
  refine TangSimplex.ext_framing (PBordSimplex.ext hI (Set.ext fun x => ?_))
    fun s v hv hv' t => ?_
  · change Total.timeChange _ _ (Total.map f x) ∈ σ.M ∧
        (Total.map f x).2 ∈ boxFamily (stageIntervals σ.I c) ↔
      Total.map f (Total.timeChange _ _ x) ∈ σ.M ∧
        x.2 ∈ boxFamily (stageIntervals (fun i => (σ.I i).spatial f) (c ∘ f))
    rw [hT, ← hI]
    rfl
  · have hρ : stageFactor (e := e) (n := n) σ.I c (ExtSimplex.map f s) =
        stageFactor (fun i => (σ.I i).spatial f) (c ∘ f) s := Subtype.ext (stageRate_map _ f c s)
    have hC := stageOffset_map (σ.I (lastBox (e + n))) f c s
    have key : ∀ (ρ' : unitInterval) (C' : ℝ), stageFactor σ.I c (ExtSimplex.map f s) = ρ' →
        stageOffset (σ.I (lastBox (e + n))) c (ExtSimplex.map f s) = C' →
        ∀ (h₁ : fibreTimeChange r (e + n) (stageFactor σ.I c (ExtSimplex.map f s))
              (stageOffset (σ.I (lastBox (e + n))) c (ExtSimplex.map f s)) v ∈
            fibre σ.M (ExtSimplex.map f s))
          (h₂ : fibreTimeChange r (e + n) ρ' C' v ∈ fibre σ.M (ExtSimplex.map f s)),
        straightPath (lastVec r (e + n)) (basePoint r e (n + 1))
            ((unitInterval.symm (stageFactor σ.I c (ExtSimplex.map f s)),
              regularPaths σ hσ ⟨(_, ExtSimplex.map f s), h₁⟩), t) =
          straightPath (lastVec r (e + n)) (basePoint r e (n + 1))
            ((unitInterval.symm ρ', regularPaths σ hσ ⟨(_, ExtSimplex.map f s), h₂⟩), t) := by
      rintro _ _ rfl rfl h₁ h₂
      rfl
    exact key _ _ hρ hC ((fibre_timeChangeSimplex σ hσ _ _ _ (isTimeChangeInto_stage σ.I c)
      (ExtSimplex.map f s)).subset hv).1
      ((fibre_timeChangeSimplex (TangSimplex.spatial (e := e) (n := n + 1) f σ) (hσ.spatial f) _ _ _
        (isTimeChangeInto_stage _ (c ∘ f)) s).subset hv').1

end Stage

end TangleGeneral.Slices
