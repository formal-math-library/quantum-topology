import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.MorseCore

/-!
# The bands of the Morse cells

The birth of a circle and the splitting of two strands are bands growing from constants; whiskered
by elbows they join the bands of one elbow and of three.

## Main definitions

* `Bord2.birthProfile`, `Bord2.splitProfile`: the births of a circle and of two elbows.
* `Bord2.birthCoev`, `Bord2.coevMerge`, `Bord2.evBirth`, `Bord2.mergeEv`: their whiskerings.
* `Bord2.coevMotion`, `Bord2.evMotion`: the data of the two cancellations.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)

/-- An elbow moved in time by a function of height is regular. -/
theorem isRegularFunction_moving {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t, f t = 0 → deriv f t ≠ 0) {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    IsRegularFunction fun x : ℝ × ℝ ↦ f (x.2 - ℓ x.1) := by
  have hF : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ f (x.2 - ℓ x.1) :=
    hf.comp (contDiff_snd.sub (hℓ.comp contDiff_fst))
  refine ⟨hF, fun ⟨s, t⟩ hx h0 ↦ h _ hx ?_⟩
  have e := (hasDerivAt_slices hF s t).2.unique
    (((hf.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id t).sub_const (ℓ s)))
  rw [h0] at e
  simpa using e.symm

theorem deriv_elbowFn_nonpos (t : ℝ) : deriv elbowFn t ≤ 0 := by
  refine Antitone.deriv_nonpos fun x y hxy ↦ ?_
  have := smoothTransition.monotone (show 2 * x - 1 / 2 ≤ 2 * y - 1 / 2 by linarith)
  unfold elbowFn
  linarith

theorem deriv_elbowFn_ne_zero {t : ℝ} (h : elbowFn t = 0) : deriv elbowFn t ≠ 0 := by
  rw [elbowFn_eq_zero_iff.1 h, hasDerivAt_elbowFn_half.deriv]
  norm_num

theorem deriv_neg_elbowFn_ne_zero {t : ℝ} (h : -elbowFn t = 0) :
    deriv (fun s ↦ -elbowFn s) t ≠ 0 := by
  rw [deriv.fun_neg, neg_ne_zero]
  exact deriv_elbowFn_ne_zero (neg_eq_zero.1 h)

/-- The shape of the birth of a circle. -/
def birthShape (t : ℝ) : ℝ := cupCapFn t + 1

/-- The shape of the splitting of two strands. -/
def splitShape (t : ℝ) : ℝ := 1 - capCupFn t

theorem contDiff_birthShape : ContDiff ℝ ∞ birthShape := contDiff_cupCapFn.add contDiff_const

theorem contDiff_splitShape : ContDiff ℝ ∞ splitShape := contDiff_const.sub contDiff_capCupFn

theorem birthShape_mem (t : ℝ) : birthShape t ∈ Icc (0 : ℝ) 2 := by
  have := capCupFn_mem_Icc t
  constructor <;> unfold birthShape <;> rw [cupCapFn_eq] <;> linarith [this.1, this.2]

theorem splitShape_mem (t : ℝ) : splitShape t ∈ Icc (0 : ℝ) 2 := by
  have := capCupFn_mem_Icc t
  constructor <;> unfold splitShape <;> linarith [this.1, this.2]

theorem capCupFn_eq_one {t : ℝ} (h : t ≤ 1 / 4 ∨ 7 / 4 ≤ t) : capCupFn t = 1 := by
  rcases h with h | h
  · rw [capCupFn_of_le (by linarith), elbowFn_of_le h]
  · rw [capCupFn_of_ge (by linarith), elbowFn_of_ge (by linarith), neg_neg]

theorem birthShape_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 7 / 4 ≤ t) : birthShape t = 0 := by
  simp [birthShape, cupCapFn_eq, capCupFn_eq_one h]

theorem splitShape_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 7 / 4 ≤ t) : splitShape t = 0 := by
  simp [splitShape, capCupFn_eq_one h]

theorem birthFn_le (s t : ℝ) : -1 + smoothTransition s * birthShape t ≤ 1 := by
  have h₁ := birthShape_mem t
  nlinarith [smoothTransition.nonneg s, smoothTransition.le_one s, h₁.1, h₁.2]

theorem splitFn_le (s t : ℝ) : 1 + smoothTransition s * -splitShape t ≤ 1 := by
  nlinarith [smoothTransition.nonneg s, (splitShape_mem t).1]

theorem isRegularFunction_birthFn :
    IsRegularFunction fun x : ℝ × ℝ ↦ -1 + smoothTransition x.1 * birthShape x.2 :=
  isRegularFunction_birth (by norm_num) contDiff_birthShape fun t h ↦ by
    have h' : capCupFn t = 0 := by rw [birthShape, cupCapFn_eq] at h; linarith
    rw [show birthShape = fun t ↦ -capCupFn t + 1 from
      funext fun t ↦ by rw [birthShape, cupCapFn_eq], deriv_add_const, deriv.fun_neg, neg_ne_zero]
    exact deriv_capCupFn_ne_zero h'

theorem isRegularFunction_splitFn :
    IsRegularFunction fun x : ℝ × ℝ ↦ 1 + smoothTransition x.1 * -splitShape x.2 :=
  isRegularFunction_birth one_ne_zero contDiff_splitShape.neg fun t h ↦ by
    have h' : capCupFn t = 0 := by rw [splitShape] at h; linarith
    rw [show (fun t ↦ -splitShape t) = fun t ↦ capCupFn t - 1 from
      funext fun t ↦ by rw [splitShape]; ring, deriv_sub_const]
    exact deriv_capCupFn_ne_zero h'

theorem exists_bound_pairFn : ∃ B : ℝ, ∀ y, pairFn y = 0 → |y| ≤ B :=
  ⟨1, fun y h ↦ abs_le_one_of_sq_le_one (by unfold pairFn at h; linarith)⟩

theorem exists_bound_emptyFn : ∃ B : ℝ, ∀ y, emptyFn y = 0 → |y| ≤ B :=
  ⟨1, fun y h ↦ absurd h (emptyFn_pos y).ne'⟩

/-- The cylinder of length zero on the pair. -/
def pairIdProfile : CurveProfile pairFn pairFn :=
  CurveProfile.id isRegularFunction_pairFn exists_bound_pairFn

/-- The cylinder of length zero on the empty object. -/
def emptyIdProfile : CurveProfile emptyFn emptyFn :=
  CurveProfile.id isRegularFunction_emptyFn exists_bound_emptyFn

/-- The birth of a circle. -/
def birthProfile : SurfaceProfile emptyIdProfile cupCapProfile :=
  .ofSheet _ isRegularFunction_birthFn (B := 1) (fun x ↦ birthFn_le x.1 x.2)
    ⟨0, fun s t y hs ↦ by
      simp [sheet, emptyIdProfile, CurveProfile.id, emptyFn, smoothTransition.zero_of_nonpos hs.le]⟩
    ⟨1, fun s t y hs ↦ by
      simp [sheet, cupCapProfile, CurveProfile.ofBand, band,
        smoothTransition.one_of_one_le hs.le, birthShape]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, emptyFn, birthShape_eq_zero (Or.inl ht.le)]⟩
    ⟨7 / 4, fun s t y ht ↦ by simp [sheet, emptyFn, birthShape_eq_zero (Or.inr ht.le)]⟩

/-- The splitting of two strands into two elbows. -/
def splitProfile : SurfaceProfile pairIdProfile capCupProfile :=
  .ofSheet _ isRegularFunction_splitFn (B := 1) (fun x ↦ splitFn_le x.1 x.2)
    ⟨0, fun s t y hs ↦ by
      simp [sheet, pairIdProfile, CurveProfile.id, pairFn, smoothTransition.zero_of_nonpos hs.le]⟩
    ⟨1, fun s t y hs ↦ by
      simp [sheet, capCupProfile, CurveProfile.ofBand, band,
        smoothTransition.one_of_one_le hs.le, splitShape]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, pairFn, splitShape_eq_zero (Or.inl ht.le)]⟩
    ⟨7 / 4, fun s t y ht ↦ by simp [sheet, pairFn, splitShape_eq_zero (Or.inr ht.le)]⟩

/-- Three elbows in a row, as a band. -/
def tripleFn (t : ℝ) : ℝ := elbowFn t - elbowFn (t - 1) + elbowFn (t - 2)

theorem contDiff_tripleFn : ContDiff ℝ ∞ tripleFn :=
  (contDiff_elbowFn.sub (contDiff_elbowFn_shift 1)).add (contDiff_elbowFn_shift 2)

theorem tripleFn_of_le {t : ℝ} (h : t ≤ 9 / 4) : tripleFn t = capCupFn t := by
  rw [tripleFn, capCupFn, elbowFn_of_le (show t - 2 ≤ 1 / 4 by linarith)]

theorem tripleFn_of_ge {t : ℝ} (h : 7 / 4 ≤ t) : tripleFn t = elbowFn (t - 2) := by
  rw [tripleFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith),
    elbowFn_of_ge (show 3 / 4 ≤ t - 1 by linarith)]
  ring

theorem tripleFn_mem_Icc (t : ℝ) : tripleFn t ∈ Icc (-1 : ℝ) 1 := by
  rcases le_total t 2 with h | h
  · rw [tripleFn_of_le (by linarith)]; exact capCupFn_mem_Icc t
  · rw [tripleFn_of_ge (by linarith)]; exact elbowFn_mem_Icc _

theorem deriv_tripleFn_ne_zero {t : ℝ} (h : tripleFn t = 0) : deriv tripleFn t ≠ 0 := by
  rcases le_or_gt t 2 with ht | ht
  · rw [tripleFn_of_le (by linarith)] at h
    rw [(show tripleFn =ᶠ[𝓝 t] capCupFn from (eventually_lt_nhds
      (show t < 9 / 4 by linarith)).mono fun s hs ↦ tripleFn_of_le hs.le).deriv_eq]
    exact deriv_capCupFn_ne_zero h
  · rw [tripleFn_of_ge (by linarith)] at h
    rw [(show tripleFn =ᶠ[𝓝 t] fun s ↦ elbowFn (s - 2) from (eventually_gt_nhds
      (show 7 / 4 < t by linarith)).mono fun s hs ↦ tripleFn_of_ge hs.le).deriv_eq,
      deriv_comp_sub_const]
    exact deriv_elbowFn_ne_zero h

theorem tripleFn_eq_one {t : ℝ} (h : t ≤ 1 / 4) : tripleFn t = 1 := by
  rw [tripleFn_of_le (by linarith), capCupFn_eq_one (Or.inl h)]

theorem tripleFn_eq_neg_one {t : ℝ} (h : 11 / 4 ≤ t) : tripleFn t = -1 := by
  rw [tripleFn_of_ge (by linarith), elbowFn_of_ge (by linarith)]

/-- The profile of three elbows starting with an evaluation. -/
def tripleCapProfile : CurveProfile pairFn emptyFn :=
  .ofBand tripleFn 3 (by norm_num) contDiff_tripleFn (fun _ ↦ deriv_tripleFn_ne_zero)
    (fun t ↦ (tripleFn_mem_Icc t).2)
    ⟨1 / 4, by norm_num, fun t y h ↦ by simp [band, pairFn, tripleFn_eq_one h.le],
      fun t y h ↦ by simp [band, emptyFn, tripleFn_eq_neg_one (show 11 / 4 ≤ t by linarith)]⟩

/-- The profile of three elbows starting with a coevaluation. -/
def tripleCupProfile : CurveProfile emptyFn pairFn :=
  .ofBand (fun t ↦ -tripleFn t) 3 (by norm_num) contDiff_tripleFn.neg
    (fun t h ↦ by
      rw [deriv.fun_neg, neg_ne_zero]
      exact deriv_tripleFn_ne_zero (neg_eq_zero.1 h))
    (fun t ↦ neg_le.1 (tripleFn_mem_Icc t).1)
    ⟨1 / 4, by norm_num, fun t y h ↦ by simp [band, emptyFn, tripleFn_eq_one h.le],
      fun t y h ↦ by simp [band, pairFn, tripleFn_eq_neg_one (show 11 / 4 ≤ t by linarith)]⟩

/-- The time by which the coevaluation is moved by the birth of a circle before it. -/
def birthDelay (s : ℝ) : ℝ := 2 * smoothTransition (s + 2)

/-- The time by which the evaluation is moved by the merging of two elbows before it. -/
def mergeDelay (s : ℝ) : ℝ := 2 * smoothTransition (3 - s)

theorem contDiff_birthDelay : ContDiff ℝ ∞ birthDelay :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem contDiff_mergeDelay : ContDiff ℝ ∞ mergeDelay :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem birthDelay_mem (s : ℝ) : birthDelay s ∈ Icc (0 : ℝ) 2 := by
  constructor <;> unfold birthDelay <;>
    linarith [smoothTransition.nonneg (s + 2), smoothTransition.le_one (s + 2)]

theorem mergeDelay_mem (s : ℝ) : mergeDelay s ∈ Icc (0 : ℝ) 2 := by
  constructor <;> unfold mergeDelay <;>
    linarith [smoothTransition.nonneg (3 - s), smoothTransition.le_one (3 - s)]

theorem birthDelay_of_ge {s : ℝ} (h : -1 ≤ s) : birthDelay s = 2 := by
  rw [birthDelay, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem birthDelay_of_le {s : ℝ} (h : s ≤ -2) : birthDelay s = 0 := by
  rw [birthDelay, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem mergeDelay_of_le {s : ℝ} (h : s ≤ 2) : mergeDelay s = 2 := by
  rw [mergeDelay, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem mergeDelay_of_ge {s : ℝ} (h : 3 ≤ s) : mergeDelay s = 0 := by
  rw [mergeDelay, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem birthShape_before {s t : ℝ} (h : birthDelay s - 1 / 4 < t) :
    smoothTransition s * birthShape t = 0 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [smoothTransition.zero_of_nonpos hs, zero_mul]
  · rw [birthDelay_of_ge (by linarith)] at h
    rw [birthShape_eq_zero (Or.inr (by linarith)), mul_zero]

theorem splitShape_before {s t : ℝ} (h : mergeDelay s - 1 / 4 < t) :
    smoothTransition (1 - s) * splitShape t = 0 := by
  rcases le_or_gt 1 s with hs | hs
  · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [mergeDelay_of_le (by linarith)] at h
    rw [splitShape_eq_zero (Or.inr (by linarith)), mul_zero]

/-- The function of the birth of a circle before a coevaluation. -/
def birthCoevFn (x : ℝ × ℝ) : ℝ :=
  -elbowFn (x.2 - birthDelay x.1) + smoothTransition x.1 * birthShape x.2

/-- The function of the merging of two elbows after a coevaluation. -/
def coevMergeFn (x : ℝ × ℝ) : ℝ :=
  -elbowFn x.2 + smoothTransition (1 - x.1) * -splitShape (x.2 - 1)

/-- The function of the birth of a circle after an evaluation. -/
def evBirthFn (x : ℝ × ℝ) : ℝ := elbowFn x.2 + smoothTransition x.1 * birthShape (x.2 - 1)

/-- The function of the merging of two elbows before an evaluation. -/
def mergeEvFn (x : ℝ × ℝ) : ℝ :=
  elbowFn (x.2 - mergeDelay x.1) + smoothTransition (1 - x.1) * -splitShape x.2

theorem contDiff_birthCoevFn : ContDiff ℝ ∞ birthCoevFn :=
  (contDiff_elbowFn.comp (contDiff_snd.sub (contDiff_birthDelay.comp contDiff_fst))).neg.add
    ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_birthShape.comp contDiff_snd))

theorem contDiff_coevMergeFn : ContDiff ℝ ∞ coevMergeFn :=
  (contDiff_elbowFn.comp contDiff_snd).neg.add
    ((smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      (contDiff_splitShape.comp (contDiff_snd.sub contDiff_const)).neg)

theorem contDiff_evBirthFn : ContDiff ℝ ∞ evBirthFn :=
  (contDiff_elbowFn.comp contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_birthShape.comp (contDiff_snd.sub contDiff_const)))

theorem contDiff_mergeEvFn : ContDiff ℝ ∞ mergeEvFn :=
  (contDiff_elbowFn.comp (contDiff_snd.sub (contDiff_mergeDelay.comp contDiff_fst))).add
    ((smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      (contDiff_splitShape.comp contDiff_snd).neg)

/-- A function with its height and time moved affinely is regular. -/
theorem isRegularFunction_affine {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G) {k : ℝ} (hk : k ≠ 0)
    (c d : ℝ) : IsRegularFunction fun x : ℝ × ℝ ↦ G (k * x.1 + c, x.2 + d) := by
  have hθ : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ (k * x.1 + c, x.2 + d) :=
    ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk (contDiff_snd.add contDiff_const)
  have hF := hG.contDiff.comp hθ
  refine ⟨hF, fun ⟨s, t⟩ hx h0 ↦ hG.fderiv_ne_zero _ hx ?_⟩
  obtain ⟨h₁, h₂⟩ := hasDerivAt_slices hF s t
  rw [show fderiv ℝ (G ∘ fun x : ℝ × ℝ ↦ (k * x.1 + c, x.2 + d)) (s, t) = 0 from h0] at h₁ h₂
  obtain ⟨g₁, g₂⟩ := hasDerivAt_slices hG.contDiff (k * s + c) (t + d)
  have e₁ := h₁.unique (g₁.comp s (((hasDerivAt_id s).const_mul k).add_const c))
  have e₂ := h₂.unique (g₂.comp t ((hasDerivAt_id t).add_const d))
  simp only [zero_apply, mul_one] at e₁ e₂
  ext
  · simpa [hk] using e₁.symm
  · simpa using e₂.symm

theorem isRegularFunction_birthCoevFn : IsRegularFunction birthCoevFn := by
  refine isRegularFunction_of_eventuallyEq contDiff_birthCoevFn fun x _ ↦ ?_
  have hc : Continuous fun y : ℝ × ℝ ↦ y.2 - birthDelay y.1 :=
    continuous_snd.sub (contDiff_birthDelay.continuous.comp continuous_fst)
  rcases le_or_gt (x.2 - birthDelay x.1) 0 with h | h
  · refine ⟨_, isRegularFunction_birthFn, ?_⟩
    filter_upwards [hc.continuousAt.eventually
      (eventually_lt_nhds (show _ < (1 / 4 : ℝ) by linarith))]
      with y hy
    rw [birthCoevFn, elbowFn_of_le hy.le]
  · refine ⟨_, isRegularFunction_moving contDiff_elbowFn.neg (fun _ ↦ deriv_neg_elbowFn_ne_zero)
      contDiff_birthDelay, ?_⟩
    filter_upwards [hc.continuousAt.eventually
      (eventually_gt_nhds (show (-(1 / 4) : ℝ) < _ by linarith))]
      with y hy
    rw [birthCoevFn, birthShape_before (by linarith), add_zero]

theorem isRegularFunction_coevMergeFn : IsRegularFunction coevMergeFn := by
  refine isRegularFunction_of_eventuallyEq contDiff_coevMergeFn fun x _ ↦ ?_
  rcases le_or_gt x.2 1 with h | h
  · refine ⟨_, isRegularFunction_moving contDiff_elbowFn.neg (fun _ ↦ deriv_neg_elbowFn_ne_zero)
      (contDiff_const (c := (0 : ℝ))), ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_nhds (show x.2 < 5 / 4 by linarith))] with y hy
    simp [coevMergeFn, splitShape_eq_zero (Or.inl (show y.2 - 1 ≤ 1 / 4 by linarith))]
  · refine ⟨_, isRegularFunction_affine isRegularFunction_splitFn (k := -1) (by norm_num) 1 (-1),
      ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_gt_nhds (show 3 / 4 < x.2 by linarith))] with y hy
    simp [coevMergeFn, elbowFn_of_ge hy.le, neg_add_eq_sub, sub_eq_add_neg]

theorem isRegularFunction_evBirthFn : IsRegularFunction evBirthFn := by
  refine isRegularFunction_of_eventuallyEq contDiff_evBirthFn fun x _ ↦ ?_
  rcases le_or_gt x.2 1 with h | h
  · refine ⟨_, isRegularFunction_moving contDiff_elbowFn (fun _ ↦ deriv_elbowFn_ne_zero)
      (contDiff_const (c := (0 : ℝ))), ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_nhds (show x.2 < 5 / 4 by linarith))] with y hy
    simp [evBirthFn, birthShape_eq_zero (Or.inl (show y.2 - 1 ≤ 1 / 4 by linarith))]
  · refine ⟨_, isRegularFunction_affine isRegularFunction_birthFn one_ne_zero 0 (-1), ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_gt_nhds (show 3 / 4 < x.2 by linarith))] with y hy
    simp [evBirthFn, elbowFn_of_ge hy.le, sub_eq_add_neg]

theorem isRegularFunction_mergeEvFn : IsRegularFunction mergeEvFn := by
  refine isRegularFunction_of_eventuallyEq contDiff_mergeEvFn fun x _ ↦ ?_
  have hc : Continuous fun y : ℝ × ℝ ↦ y.2 - mergeDelay y.1 :=
    continuous_snd.sub (contDiff_mergeDelay.continuous.comp continuous_fst)
  rcases le_or_gt (x.2 - mergeDelay x.1) 0 with h | h
  · refine ⟨_, isRegularFunction_affine isRegularFunction_splitFn (k := -1) (by norm_num) 1 0, ?_⟩
    filter_upwards [hc.continuousAt.eventually
      (eventually_lt_nhds (show _ < (1 / 4 : ℝ) by linarith))]
      with y hy
    rw [mergeEvFn, elbowFn_of_le hy.le]
    simp [neg_add_eq_sub]
  · refine ⟨_, isRegularFunction_moving contDiff_elbowFn (fun _ ↦ deriv_elbowFn_ne_zero)
      contDiff_mergeDelay, ?_⟩
    filter_upwards [hc.continuousAt.eventually
      (eventually_gt_nhds (show (-(1 / 4) : ℝ) < _ by linarith))]
      with y hy
    rw [mergeEvFn, mul_neg, splitShape_before (by linarith), neg_zero, add_zero]

theorem abs_elbow_add_le {e u p : ℝ} (he : e ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hp : |p| ≤ 2) : e + u * p ≤ 3 ∧ -e + u * p ≤ 3 := by
  rw [abs_le] at hp
  constructor <;> nlinarith [he.1, he.2, hu.1, hu.2, hp.1, hp.2]

/-- A birth of a circle followed by a coevaluation. -/
def birthCoev : SurfaceProfile cupProfile tripleCupProfile :=
  .ofSheet _ isRegularFunction_birthCoevFn (B := 3)
    (fun x ↦ (abs_elbow_add_le (elbowFn_mem_Icc _) ⟨smoothTransition.nonneg _,
      smoothTransition.le_one _⟩ (by rw [abs_of_nonneg (birthShape_mem _).1];
                                      exact (birthShape_mem _).2)).2)
    ⟨-2, fun s t y hs ↦ by
      simp [sheet, birthCoevFn, cupProfile, CurveProfile.ofBand, band, birthDelay_of_le hs.le,
        smoothTransition.zero_of_nonpos (show s ≤ 0 by linarith)]⟩
    ⟨1, fun s t y hs ↦ by
      simp only [sheet, birthCoevFn, tripleCupProfile, CurveProfile.ofBand, band,
        birthDelay_of_ge (show -1 ≤ s by linarith), smoothTransition.one_of_one_le hs.le,
        birthShape, cupCapFn, tripleFn]
      ring⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, birthCoevFn, emptyFn, birthShape_eq_zero (Or.inl ht.le),
        elbowFn_of_le (show t - birthDelay s ≤ 1 / 4 by linarith [(birthDelay_mem s).1])]⟩
    ⟨11 / 4, fun s t y ht ↦ by
      simp [sheet, birthCoevFn, pairFn, birthShape_eq_zero (Or.inr (show 7 / 4 ≤ t by linarith)),
        elbowFn_of_ge (show 3 / 4 ≤ t - birthDelay s by linarith [(birthDelay_mem s).2])]⟩

/-- A coevaluation followed by the merging of two elbows. -/
def coevMerge : SurfaceProfile tripleCupProfile cupProfile :=
  .ofSheet _ isRegularFunction_coevMergeFn (B := 3)
    (fun x ↦ (abs_elbow_add_le (elbowFn_mem_Icc _) ⟨smoothTransition.nonneg _,
      smoothTransition.le_one _⟩ (by rw [abs_neg, abs_of_nonneg (splitShape_mem _).1];
                                      exact (splitShape_mem _).2)).2)
    ⟨0, fun s t y hs ↦ by
      simp only [sheet, coevMergeFn, tripleCupProfile, CurveProfile.ofBand, band,
        smoothTransition.one_of_one_le (show 1 ≤ 1 - s by linarith), splitShape, capCupFn, tripleFn,
        show t - 1 - 1 = t - 2 by ring]
      ring⟩
    ⟨1, fun s t y hs ↦ by
      simp [sheet, coevMergeFn, cupProfile, CurveProfile.ofBand, band,
        smoothTransition.zero_of_nonpos (show 1 - s ≤ 0 by linarith)]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, coevMergeFn, emptyFn, elbowFn_of_le ht.le,
        splitShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith))]⟩
    ⟨11 / 4, fun s t y ht ↦ by
      simp [sheet, coevMergeFn, pairFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith),
        splitShape_eq_zero (Or.inr (show 7 / 4 ≤ t - 1 by linarith))]⟩

/-- An evaluation followed by the birth of a circle. -/
def evBirth : SurfaceProfile capProfile tripleCapProfile :=
  .ofSheet _ isRegularFunction_evBirthFn (B := 3)
    (fun x ↦ (abs_elbow_add_le (elbowFn_mem_Icc _) ⟨smoothTransition.nonneg _,
      smoothTransition.le_one _⟩ (by rw [abs_of_nonneg (birthShape_mem _).1];
                                      exact (birthShape_mem _).2)).1)
    ⟨0, fun s t y hs ↦ by
      simp [sheet, evBirthFn, capProfile, CurveProfile.ofBand, band,
        smoothTransition.zero_of_nonpos hs.le]⟩
    ⟨1, fun s t y hs ↦ by
      simp only [sheet, evBirthFn, tripleCapProfile, CurveProfile.ofBand, band,
        smoothTransition.one_of_one_le hs.le, birthShape, cupCapFn, tripleFn,
        show t - 1 - 1 = t - 2 by ring]
      ring⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, evBirthFn, pairFn, elbowFn_of_le ht.le,
        birthShape_eq_zero (Or.inl (show t - 1 ≤ 1 / 4 by linarith))]⟩
    ⟨11 / 4, fun s t y ht ↦ by
      simp [sheet, evBirthFn, emptyFn, elbowFn_of_ge (show 3 / 4 ≤ t by linarith),
        birthShape_eq_zero (Or.inr (show 7 / 4 ≤ t - 1 by linarith))]⟩

/-- The merging of two elbows followed by an evaluation. -/
def mergeEv : SurfaceProfile tripleCapProfile capProfile :=
  .ofSheet _ isRegularFunction_mergeEvFn (B := 3)
    (fun x ↦ (abs_elbow_add_le (elbowFn_mem_Icc _) ⟨smoothTransition.nonneg _,
      smoothTransition.le_one _⟩ (by rw [abs_neg, abs_of_nonneg (splitShape_mem _).1];
                                      exact (splitShape_mem _).2)).1)
    ⟨0, fun s t y hs ↦ by
      simp only [sheet, mergeEvFn, tripleCapProfile, CurveProfile.ofBand, band,
        smoothTransition.one_of_one_le (show 1 ≤ 1 - s by linarith), splitShape, capCupFn, tripleFn,
        mergeDelay_of_le (show s ≤ 2 by linarith)]
      ring⟩
    ⟨3, fun s t y hs ↦ by
      simp [sheet, mergeEvFn, capProfile, CurveProfile.ofBand, band, mergeDelay_of_ge hs.le,
        smoothTransition.zero_of_nonpos (show 1 - s ≤ 0 by linarith)]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      simp [sheet, mergeEvFn, pairFn, splitShape_eq_zero (Or.inl ht.le),
        elbowFn_of_le (show t - mergeDelay s ≤ 1 / 4 by linarith [(mergeDelay_mem s).1])]⟩
    ⟨11 / 4, fun s t y ht ↦ by
      simp [sheet, mergeEvFn, emptyFn, splitShape_eq_zero (Or.inr (show 7 / 4 ≤ t by linarith)),
        elbowFn_of_ge (show 3 / 4 ≤ t - mergeDelay s by linarith [(mergeDelay_mem s).2])]⟩

/-- The cancellation on the coevaluation. -/
def coevMotion : ElbowMotion where
  f t := -elbowFn t
  P := birthShape
  Q t := splitShape (t - 1)
  start := birthDelay
  step := -2
  offset := 0
  start₀ := 2
  contDiff_f := contDiff_elbowFn.neg
  contDiff_P := contDiff_birthShape
  contDiff_Q := contDiff_splitShape.comp (contDiff_id.sub contDiff_const)
  contDiff_start := contDiff_birthDelay
  start_eq s hs := birthDelay_of_ge (by linarith [hs.1])
  mem_f t := ⟨by linarith [(elbowFn_mem_Icc t).2], by linarith [(elbowFn_mem_Icc t).1]⟩
  regular_f _ := deriv_neg_elbowFn_ne_zero
  f_low t ht := by simp [elbowFn_of_le ht, elbowFn_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  f_high t ht := by simp [elbowFn_of_ge ht, elbowFn_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
  P_nonneg t := (birthShape_mem t).1
  Q_nonneg t := (splitShape_mem _).1
  P_support t ht := birthShape_eq_zero (ht.imp (fun h ↦ h.le) fun h ↦ by linarith)
  Q_support t ht := splitShape_eq_zero (ht.imp (fun h ↦ by linarith) fun h ↦ by linarith)
  monotone_f t := by
    rw [deriv.fun_neg]
    linarith [deriv_elbowFn_nonpos t]
  before s _ t := by simp
  after s hs t := by
    rw [birthDelay_of_ge (by linarith)]
    simp only [birthShape, splitShape, cupCapFn, capCupFn, show t - 1 - 1 = t - 2 by ring]
    norm_num
  path_mem s := by
    have h₁ := birthDelay_mem s
    have h₂ := smoothTransition.nonneg (s / 3)
    have h₃ := smoothTransition.le_one (s / 3)
    rcases le_or_gt s 0 with h | h
    · rw [smoothTransition.zero_of_nonpos (show s / 3 ≤ 0 by linarith)]
      constructor <;> linarith [h₁.1, h₁.2]
    · rw [birthDelay_of_ge (by linarith)]
      constructor <;> linarith
  start_mem s := ⟨(birthDelay_mem s).1, by linarith [(birthDelay_mem s).2]⟩
  path_eq_zero s hs := by
    rcases hs with h | h
    · simp [birthDelay_of_le (show s ≤ -2 by linarith),
        smoothTransition.zero_of_nonpos (show s / 3 ≤ 0 by linarith)]
    · simp [birthDelay_of_ge (show -1 ≤ s by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ s / 3 by linarith)]

/-- The cancellation on the evaluation. -/
def evMotion : ElbowMotion where
  f := elbowFn
  P t := birthShape (t - 1)
  Q := splitShape
  start s := mergeDelay (s - 2)
  step := 2
  offset := 1
  start₀ := 2
  contDiff_f := contDiff_elbowFn
  contDiff_P := contDiff_birthShape.comp (contDiff_id.sub contDiff_const)
  contDiff_Q := contDiff_splitShape
  contDiff_start := contDiff_mergeDelay.comp (contDiff_id.sub contDiff_const)
  start_eq s hs := mergeDelay_of_le (by linarith [hs.2])
  mem_f := elbowFn_mem_Icc
  regular_f _ := deriv_elbowFn_ne_zero
  f_low t ht := by simp [elbowFn_of_le ht, elbowFn_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  f_high t ht := by simp [elbowFn_of_ge ht, elbowFn_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
  P_nonneg t := (birthShape_mem _).1
  Q_nonneg t := (splitShape_mem t).1
  P_support t ht := birthShape_eq_zero (ht.imp (fun h ↦ by linarith) fun h ↦ by linarith)
  Q_support t ht := splitShape_eq_zero (ht.imp (fun h ↦ h.le) fun h ↦ by linarith)
  monotone_f t := by linarith [deriv_elbowFn_nonpos t]
  before s hs t := by
    rw [mergeDelay_of_le (by linarith)]
    simp only [birthShape, splitShape, cupCapFn, capCupFn, show t - 1 - 1 = t - 2 by ring]
    norm_num
    ring
  after s _ t := by simp
  path_mem s := by
    have h₁ := mergeDelay_mem (s - 2)
    have h₂ := smoothTransition.nonneg (s / 3)
    have h₃ := smoothTransition.le_one (s / 3)
    rcases le_or_gt s 3 with h | h
    · rw [mergeDelay_of_le (by linarith)]
      constructor <;> linarith
    · rw [smoothTransition.one_of_one_le (show 1 ≤ s / 3 by linarith)]
      constructor <;> linarith [h₁.1, h₁.2]
  start_mem s := ⟨(mergeDelay_mem _).1, by linarith [(mergeDelay_mem (s - 2)).2]⟩
  path_eq_zero s hs := by
    rcases hs with h | h
    · simp [mergeDelay_of_le (show s - 2 ≤ 2 by linarith),
        smoothTransition.zero_of_nonpos (show s / 3 ≤ 0 by linarith)]
    · simp [mergeDelay_of_ge (show 3 ≤ s - 2 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ s / 3 by linarith)]

end Canon.Bord2
