import Canon.Lemmas.Links2.Proofs.Hyperbolic.BlochWignerDifferential
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.Coordinates
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.MaximalMap

/-!
# Maximal families are the identity in the limit

The maps of a maximal family carry most translates of large regular simplices to nearly regular
ones.  Along the translates of an axis their values therefore tend to the end of the axis, in
measure, in coordinates that depend on the isometry alone.

## Main definitions

* `KashaevVolumeConjecture.VolumeRigidity.measureLimit`: the filter of limits in measure.
* `KashaevVolumeConjecture.VolumeRigidity.HasRayLimit`: the limit along the translates of an axis.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.IsMaximalFamily.hasRayLimit`
-/

noncomputable section

open Hyperbolic FiniteTypeFoundations Filter Topology MeasureTheory Measure Canon.UpperHalfSpace3
open Manifold3.GromovThurston (v3_pos)
open PreBloch (crossRatio)
open scoped MatrixGroups OnePoint ENNReal

namespace KashaevVolumeConjecture.VolumeRigidity

attribute [local instance] borelSpecialLinear

/-- The sets of pairs `(n, a)` that for large `n` contain almost all `a`. -/
def measureLimit {α : Type*} [MeasurableSpace α] (μ : Measure α) : Filter (ℕ × α) :=
  comk (fun s => Tendsto (fun n => μ {a | (n, a) ∈ s}) atTop (𝓝 0)) (by simp)
    (fun t ht s hs => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => measure_mono fun a ha => hs ha)
    fun s hs t ht => by
      have h := hs.add ht
      rw [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun n => measure_union_le {a | (n, a) ∈ s} {a | (n, a) ∈ t}

/-- The measure of what is missing tends to zero. -/
theorem mem_measureLimit {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set (ℕ × α)} :
    s ∈ measureLimit μ ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, μ {a | (n, a) ∉ s} ≤ ε := by
  rw [measureLimit, mem_comk, ENNReal.tendsto_nhds_zero]
  rfl

variable {μ : Measure SL(2, ℂ)} [IsFiniteMeasure μ] {ψ : ℕ → Canon.UpperHalfSpace3 → OnePoint ℂ}

/-- Translates of large simplices that are nearly regular have for the most part nearly regular
images. -/
theorem IsMaximalFamily.exists_measure_le (hψ : IsMaximalFamily μ ψ) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞}
    (hη : 0 < η) : ∃ δ > 0, ∀ h : Fin 4 → SL(2, ℂ),
      v3 - δ < Complex.blochWigner (simplexShape fun k => moebiusAtInfinity (h k) ∞) →
        ∀ᶠ n in atTop,
          μ {g | ε ≤ ‖simplexShape (fun k => ψ n (g • h k • axisPoint n)) - regularShape‖} ≤ η := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_norm_sub_regularShape_lt hε
  have hη' : 0 < (min η 1).toReal :=
    ENNReal.toReal_pos (lt_min hη one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne
  set M := μ.real Set.univ
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨min v3 (δ * (min η 1).toReal / (2 * (2 * M + 1))), lt_min v3_pos (by positivity),
    fun h hh => ?_⟩
  filter_upwards [eventually_lt_straightVolume_smul h (sub_nonneg.2 (min_le_left _ _)) hh,
    hψ.eventually_integral_le (δ * (min η 1).toReal / 2) (by positivity)] with n hn hψn
  let f : SL(2, ℂ) → ℝ := fun g =>
    v3 - Complex.blochWigner (simplexShape fun k => ψ n (g • h k • axisPoint n))
  have hf : ∀ g, 0 ≤ f g ∧ f g ≤ 2 * v3 := fun g => by
    have := abs_le.1 (RepresentationVolume.abs_blochWignerHom_tupleSymbol_le
      fun k => ψ n (g • h k • axisPoint n))
    simp only [f, blochWigner_simplexShape]
    constructor <;> linarith
  have hmeas : Measurable f := fun U _ => by
    exact (Manifold3.GromovThurston.continuous_translate fun k => h k • axisPoint n).measurable
      (hψ.measurableSet n fun v => v3 - Complex.blochWigner (simplexShape v) ∈ U)
  have hint : Integrable f μ := Integrable.of_bound hmeas.aestronglyMeasurable (2 * v3)
    (.of_forall fun g => by rw [Real.norm_of_nonneg (hf g).1]; exact (hf g).2)
  have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun g => (hf g).1) hint δ
  have h2 := h1.trans (hψn fun k => h k • axisPoint n)
  have h3 : v3 - straightVolume (fun k => lorentzPoint (h k • axisPoint n)) ≤
      δ * (min η 1).toReal / (2 * (2 * M + 1)) := by
    linarith [min_le_right v3 (δ * (min η 1).toReal / (2 * (2 * M + 1)))]
  have h4 : μ.real {g | δ ≤ f g} ≤ (min η 1).toReal := by
    refine le_of_mul_le_mul_left (h2.trans ?_) hδ
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * M by positivity)
    have h6 : 2 * M * (δ * (min η 1).toReal / (2 * (2 * M + 1))) ≤ δ * (min η 1).toReal / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_pos hδ hη']
    linarith
  refine (measure_mono fun g hg => ?_).trans (((ENNReal.toReal_le_toReal (measure_ne_top μ _)
    (min_lt_of_right_lt ENNReal.one_lt_top).ne).1 h4).trans (min_le_left _ _))
  by_contra h5
  rw [Set.mem_ofPred_eq, not_le] at h5
  exact (not_lt.2 hg) (hδ' _ (by simp only [f] at h5; linarith))

/-- The shape of a simplex with a vertex at `∞`. -/
theorem crossRatio_infty_coe (a b c : ℂ) :
    crossRatio a (OnePoint.infty : OnePoint ℂ) b c = (c - a) / (b - a) := by
  simp only [PreBloch.crossRatio, PreBloch.det, PreBloch.coord, mul_one, mul_zero, zero_sub,
    mul_neg, neg_mul, one_mul, neg_div_neg_eq]

/-- The image of a point of the translate of an axis under the map with the number of the point. -/
def ray (ψ : ℕ → Canon.UpperHalfSpace3 → OnePoint ℂ) (h : SL(2, ℂ)) (t : ℕ × SL(2, ℂ)) :
    OnePoint ℂ :=
  ψ t.1 (t.2 • h • axisPoint t.1)

/-- An isometry that carries `∞` to a given number. -/
def lineMatrix (ζ : ℂ) : SL(2, ℂ) := ⟨!![ζ, -1; 1, 0], by simp⟩

/-- The image of `∞` under an isometry that moves it. -/
theorem moebiusAtInfinity_infty_of_ne {h : SL(2, ℂ)} (hh : h.1 1 0 ≠ 0) :
    moebiusAtInfinity h ∞ = (h.1 0 0 / h.1 1 0 : ℂ) :=
  (OnePoint.smul_infty_eq_ite _).trans (if_neg hh)

/-- The image of `∞` under the isometry of a number. -/
theorem moebiusAtInfinity_lineMatrix (ζ : ℂ) : moebiusAtInfinity (lineMatrix ζ) ∞ = ζ := by
  rw [moebiusAtInfinity_infty_of_ne (by simp [lineMatrix])]
  simp [lineMatrix]

/-- **Regular simplices have regular images in the limit.** -/
theorem IsMaximalFamily.tendsto_simplexShape (hψ : IsMaximalFamily μ ψ) {h : Fin 4 → SL(2, ℂ)}
    (hh : simplexShape (fun k => moebiusAtInfinity (h k) ∞) = regularShape) :
    Tendsto (fun t => simplexShape fun k => ray ψ (h k) t) (measureLimit μ) (𝓝 regularShape) := by
  refine Metric.tendsto_nhds.2 fun ε hε => mem_measureLimit.2 fun η hη => ?_
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_measure_le hε hη
  refine (hδ' h (by rw [hh, blochWigner_regularShape]; linarith)).mono fun n hn => ?_
  refine (measure_mono fun g hg => ?_).trans hn
  by_contra h
  rw [Set.mem_ofPred_eq, not_le, ← dist_eq_norm] at h
  exact hg h

/-- The regular shape is not degenerate. -/
theorem regularShape_ne : regularShape ≠ 0 ∧ regularShape ≠ 1 := by
  have h := regularShape_sq
  exact ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩

/-- The images of the points that serve as `0`, `∞` and `1` are distinct in the limit. -/
theorem IsMaximalFamily.isFrame (hψ : IsMaximalFamily μ ψ) : ∀ᶠ t in measureLimit μ,
    IsFrame (ray ψ (lineMatrix 0) t) (ray ψ 1 t) (ray ψ (lineMatrix 1) t) := by
  have h := hψ.tendsto_simplexShape (h := ![1, lineMatrix 0, lineMatrix 1, lineMatrix regularShape])
    (by simp [simplexShape, moebiusAtInfinity_lineMatrix, moebiusAtInfinity_one,
      PreBloch.crossRatio, PreBloch.det, PreBloch.coord])
  filter_upwards [h.eventually_ne regularShape_ne.1, h.eventually_ne regularShape_ne.2] with t h0 h1
  have hi := (PreBloch.injective_iff_crossRatio ![ray ψ (lineMatrix 0) t, ray ψ 1 t,
    ray ψ (lineMatrix 1) t, ray ψ (lineMatrix regularShape) t]).2 ⟨h0, h1⟩
  exact ⟨hi.ne (a₁ := 0) (a₂ := 1) (by decide), hi.ne (a₁ := 2) (a₂ := 1) (by decide),
    hi.ne (a₁ := 2) (a₂ := 0) (by decide)⟩

/-- The coordinate of the image of the points of the translate of an axis tends to a number, in
measure. -/
def HasRayLimit (μ : Measure SL(2, ℂ)) (ψ : ℕ → Canon.UpperHalfSpace3 → OnePoint ℂ)
    (h : SL(2, ℂ)) (ζ : ℂ) : Prop :=
  HasCoordinate (measureLimit μ) (ray ψ (lineMatrix 0)) (ray ψ 1) (ray ψ (lineMatrix 1)) (ray ψ h) ζ

/-- The limits on the lines over a dense set of numbers. -/
theorem IsMaximalFamily.dense (hψ : IsMaximalFamily μ ψ) :
    Dense {ζ : ℂ | HasRayLimit μ ψ (lineMatrix ζ) ζ} := by
  have h2 := regularShape_sq
  have step : ∀ α β : ℂ, HasRayLimit μ ψ (lineMatrix α) α → HasRayLimit μ ψ (lineMatrix β) β →
      HasRayLimit μ ψ (lineMatrix (α + (β - α) * regularShape)) (α + (β - α) * regularShape) :=
    fun α β ha hb => by
      rcases eq_or_ne α β with rfl | hab
      · simpa using ha
      have h := hψ.tendsto_simplexShape (h := ![1, lineMatrix α, lineMatrix β,
        lineMatrix (α + (β - α) * regularShape)]) (by
          have := sub_ne_zero.2 hab.symm
          simp [simplexShape, moebiusAtInfinity_lineMatrix, moebiusAtInfinity_one,
            PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
          rw [← neg_sub β α, neg_div_neg_eq, mul_div_cancel_left₀ _ this])
      exact ha.of_infty hψ.isFrame hb h regularShape_ne.1
  refine dense_of_regular ⟨?_, ?_⟩ ⟨?_, ?_⟩ (fun α ha β hb => step α β ha hb) fun α ha β hb => ?_
  · exact hψ.isFrame.mono fun t ht => ht.1
  · refine tendsto_const_nhds.congr fun t => ?_
    simp [PreBloch.crossRatio, (PreBloch.det_eq_zero_iff _ _).2]
  · exact hψ.isFrame.mono fun t ht => ht.2.1
  · refine tendsto_const_nhds.congr' (hψ.isFrame.mono fun t ht => ?_)
    exact (div_self (mul_ne_zero (det_ne_zero ht.2.1) (det_ne_zero ht.2.2))).symm.trans
      (congrArg (· / _) (mul_comm _ _))
  · rcases eq_or_ne α β with rfl | hab
    · simpa using ha
    have hab' := sub_ne_zero.2 hab.symm
    set γ := α + (β - α) * regularShape with hγ
    set m := α + (β - α) * ((1 + regularShape) / 3) with hm
    have e1 : γ - α = (β - α) * regularShape := add_sub_cancel_left _ _
    have e2 : γ - β = (β - α) * (regularShape - 1) := by rw [hγ]; ring
    have e3 : m - α = (β - α) * ((1 + regularShape) / 3) := add_sub_cancel_left _ _
    have e4 : m - β = (β - α) * ((regularShape - 2) / 3) := by rw [hm]; ring
    have h3 : regularShape - 1 ≠ 0 := sub_ne_zero.2 regularShape_ne.2
    have h4 : 1 + regularShape ≠ 0 := fun h => by
      have e : regularShape = -1 := by linear_combination h
      rw [e] at h2
      norm_num at h2
    have h5 : 2 * regularShape - 1 ≠ 0 := fun h => by
      have e : regularShape = 1 / 2 := by linear_combination h / 2
      rw [e] at h2
      norm_num at h2
    have e5 : (γ - α) / (γ - β) = 1 - regularShape := by
      rw [e1, e2, mul_div_mul_left _ _ hab', div_eq_iff h3]
      linear_combination h2
    have h := hψ.tendsto_simplexShape (h := ![lineMatrix α, lineMatrix β, lineMatrix γ,
        lineMatrix m]) (by
      simp only [simplexShape, Matrix.cons_val, moebiusAtInfinity_lineMatrix, crossRatio_coe, e1,
        e2, e3, e4]
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hab' (div_ne_zero h4 three_ne_zero))
        (mul_ne_zero hab' h3))]
      linear_combination (-(β - α) ^ 2 * regularShape / 3) * h2)
    have h6 : regularShape - (1 - regularShape) ≠ 0 := by
      convert h5 using 1
      ring
    have key := HasCoordinate.of_triangle hψ.isFrame ha hb (step α β ha hb)
      (sub_ne_zero.1 (e2 ▸ mul_ne_zero hab' h3)) h regularShape_ne.1
      (e5 ▸ sub_ne_zero.1 h6)
    have e6 : (regularShape * α - (1 - regularShape) * β) / (regularShape - (1 - regularShape)) =
        m := by
      rw [div_eq_iff h6, hm]
      linear_combination (-(2 * (β - α)) / 3) * h2
    rwa [e5, e6] at key

/-- Nearly regular simplices have almost maximal volume. -/
theorem continuousAt_blochWigner_regularShape :
    ContinuousAt Complex.blochWigner regularShape := by
  have h := Canon.continuousAt_blochWigner regularShape_ne.1 regularShape_ne.2
  rwa [show Canon.blochWigner = Complex.blochWigner from
    funext Published2.Links.BlochWigner.blochWigner_eq] at h

/-- **A maximal family is the identity in the limit**, in coordinates that depend on the
isometry. -/
theorem IsMaximalFamily.hasRayLimit (hψ : IsMaximalFamily μ ψ) {h : SL(2, ℂ)} (hh : h.1 1 0 ≠ 0) :
    HasRayLimit μ ψ h (h.1 0 0 / h.1 1 0) := by
  set ζ := h.1 0 0 / h.1 1 0 with hζ
  suffices H : ∀ U ∈ 𝓝 ζ, ∀ᶠ t in measureLimit μ, ray ψ h t ≠ ray ψ 1 t ∧
      crossRatio (ray ψ (lineMatrix 0) t) (ray ψ 1 t) (ray ψ (lineMatrix 1) t) (ray ψ h t) ∈ U from
    ⟨(H Set.univ univ_mem).mono fun t => And.left, fun U hU => (H U hU).mono fun t => And.right⟩
  intro U hU
  refine mem_measureLimit.2 fun η hη => ?_
  have hF : ContinuousAt (fun q : (ℂ × ℂ) × ℂ => q.1.1 + (q.1.2 - q.1.1) * q.2)
      ((ζ - regularShape, ζ - regularShape + 1), regularShape) := by fun_prop
  have hU' := hF.preimage_mem_nhds (t := U) (by simpa using hU)
  obtain ⟨V, hV, Vs, hVs, hVU⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨VA, VB, hVA, hVA', hVB, hVB', hVV⟩ := mem_nhds_prod_iff'.1 hV
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhds_iff.1
    (inter_mem hVs (isOpen_ne.mem_nhds regularShape_ne.1))
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_measure_le hρ (ENNReal.half_pos hη.ne')
  have hD : ContinuousAt (fun q : ℂ × ℂ => Complex.blochWigner ((ζ - q.1) / (q.2 - q.1)))
      (ζ - regularShape, ζ - regularShape + 1) := by
    refine ContinuousAt.comp (g := Complex.blochWigner) ?_ (ContinuousAt.div (by fun_prop)
      (by fun_prop) (by simp))
    simpa using continuousAt_blochWigner_regularShape
  have hN := (hD.eventually_const_lt (u := v3 - δ) (by
    simpa [blochWigner_regularShape] using hδ)).and
      (prod_mem_nhds (hVA.mem_nhds hVA') (hVB.mem_nhds hVB'))
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, h1, h2, h3⟩ := (hψ.dense.prod hψ.dense).inter_nhds_nonempty hN
  have hE : ∀ᶠ t in measureLimit μ, IsFrame (ray ψ (lineMatrix 0) t) (ray ψ 1 t)
      (ray ψ (lineMatrix 1) t) ∧ (ray ψ (lineMatrix a) t ≠ ray ψ 1 t ∧
        crossRatio (ray ψ (lineMatrix 0) t) (ray ψ 1 t) (ray ψ (lineMatrix 1) t)
          (ray ψ (lineMatrix a) t) ∈ VA) ∧ ray ψ (lineMatrix b) t ≠ ray ψ 1 t ∧
        crossRatio (ray ψ (lineMatrix 0) t) (ray ψ 1 t) (ray ψ (lineMatrix 1) t)
          (ray ψ (lineMatrix b) t) ∈ VB :=
    hψ.isFrame.and ((ha.1.and (ha.2 (hVA.mem_nhds h2))).and (hb.1.and (hb.2 (hVB.mem_nhds h3))))
  have e : simplexShape (fun k => moebiusAtInfinity ((![1, lineMatrix a, lineMatrix b, h] :
      Fin 4 → SL(2, ℂ)) k) OnePoint.infty) = (ζ - a) / (b - a) := by
    simp only [simplexShape, Matrix.cons_val, moebiusAtInfinity_lineMatrix, moebiusAtInfinity_one,
      moebiusAtInfinity_infty_of_ne hh, ← hζ, crossRatio_infty_coe]
  have hb' := hδ' ![1, lineMatrix a, lineMatrix b, h] (by rw [e]; exact h1)
  filter_upwards [mem_measureLimit.1 hE _ (ENNReal.half_pos hη.ne'), hb'] with n hn hn'
  refine (measure_mono (t := _ ∪ _) fun g hg => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hn hn').trans (ENNReal.add_halves η).le))
  by_contra hg'
  rw [Set.mem_union, not_or] at hg'
  obtain ⟨hg1, hg2⟩ := hg'
  obtain ⟨hf, ⟨ha1, ha2⟩, hb1, hb2⟩ := not_not.1 hg1
  have hs := hρ' (mem_ball_iff_norm.2 (not_le.1 hg2))
  obtain ⟨h4, h5⟩ := hf.eq_add_mul ha1 hb1 hs.2
  exact hg ⟨h4, Set.mem_of_eq_of_mem h5
    (hVU (Set.mk_mem_prod (hVV (Set.mk_mem_prod ha2 hb2)) hs.1))⟩

end KashaevVolumeConjecture.VolumeRigidity
