import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Jets
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Sard
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow

/-!
# Almost all perturbations of closed curves on a surface are in general position

Let finitely many closed curves on a surface depend on a parameter in a vector space `V`, with
derivative along `V` onto the tangent plane. Then for almost all trigonometric paths in `V` the
curves read along them are immersed, have transversal double points only and no triple points.
So almost all such perturbations of a framed link have a regular shadow.
-/

noncomputable section

open Set Filter Function MeasureTheory Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {q : Fin n → ℝ × V → F}

/-- The curve read along the trigonometric path with coefficients `θ i`. -/
def pathCurve (q : Fin n → ℝ × V → F) (θ : Fin n → Fin 3 → V) (i : Fin n) (t : ℝ) : F :=
  q i (t, trigPath (θ i) t)

/-- Two parameters of a family of closed curves stand for different points of the circles. -/
def IsDistinctParam (x y : Fin n × ℝ) : Prop := x.1 ≠ y.1 ∨ ∀ k : ℤ, y.2 ≠ x.2 + k

omit [FiniteDimensional ℝ V] in
/-- A parameter with two others has coefficients with any value there and zero at the others. -/
lemma exists_pathCoefficients {x y z : Fin n × ℝ} (hxy : IsDistinctParam x y)
    (hxz : IsDistinctParam x z) (v : V) :
    ∃ δ : Fin n → Fin 3 → V, trigPath (δ x.1) x.2 = v ∧ trigPath (δ y.1) y.2 = 0 ∧
      trigPath (δ z.1) z.2 = 0 := by
  classical
  have other : ∃ r : ℝ, ∀ k : ℤ, r ≠ x.2 + k := ⟨x.2 + 1 / 2, fun k h => by
    have h2 : (1 : ℝ) = 2 * k := by linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega⟩
  obtain ⟨r, hr⟩ := other
  have hp : ∀ w : Fin n × ℝ, IsDistinctParam x w →
      ∀ k : ℤ, (if x.1 = w.1 then w.2 else r) ≠ x.2 + k := fun w hw => by
    by_cases h : x.1 = w.1
    · simpa [h] using hw.resolve_left (not_not.2 h)
    · simpa [h] using hr
  obtain ⟨δ, hx, hy, hz⟩ := exists_trigPath_eq (hp y hxy) (hp z hxz) v
  refine ⟨update 0 x.1 δ, by simp [hx], ?_, ?_⟩
  · by_cases h : x.1 = y.1
    · simpa [← h] using (by simpa [h] using hy : trigPath δ y.2 = 0)
    · simp [update_of_ne (Ne.symm h), trigPath]
  · by_cases h : x.1 = z.1
    · simpa [← h] using (by simpa [h] using hz : trigPath δ z.2 = 0)
    · simp [update_of_ne (Ne.symm h), trigPath]

variable (I) in
/-- The push moves the point of curve `i` at time `t` in every direction of the surface. -/
def IsMovedAt (q : Fin n → ℝ × V → F) (θ : Fin n → Fin 3 → V) (i : Fin n) (t : ℝ) : Prop :=
  Surjective (mfderiv 𝓘(ℝ, V) I (fun v => q i (t, v)) (trigPath (θ i) t))

variable (I) in
/-- The chart coordinates at `b` of the curves. -/
def pathCoord (q : Fin n → ℝ × V → F) (b : F) (i : Fin n) (w : (Fin n → Fin 3 → V) × ℝ) : E :=
  extChartAt I b (pathCurve q w.1 i w.2)

variable {U : Set V} (hUo : IsOpen U)
  (hq : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ (q i) (univ ×ˢ U))
include hUo hq

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The family is smooth near its parameters in `U`. -/
lemma contMDiffAt_push {i : Fin n} {r : ℝ × V} (hr : r.2 ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℝ × V) I ∞ (q i) r :=
  (hq i).contMDiffAt ((isOpen_univ.prod hUo).mem_nhds ⟨trivial, hr⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The coordinates of one curve in a chart, as a function of time and push. -/
lemma contDiffAt_chart_comp {b : F} {i : Fin n} {r : ℝ × V} (hrU : r.2 ∈ U)
    (hr : q i r ∈ (extChartAt I b).source) :
    ContDiffAt ℝ ∞ (fun r => extChartAt I b (q i r)) r :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt'
        (by rwa [← extChartAt_source I])).comp r (contMDiffAt_push hUo hq hrU))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The coordinates of the curves depend smoothly on coefficients and parameter. -/
lemma contDiffAt_pathCoord {b : F} {i : Fin n} {w : (Fin n → Fin 3 → V) × ℝ}
    (hU : trigPath (w.1 i) w.2 ∈ U) (hw : pathCurve q w.1 i w.2 ∈ (extChartAt I b).source) :
    ContDiffAt ℝ ∞ (pathCoord I q b i) w :=
  (contDiffAt_chart_comp hUo hq hU hw).comp w
    (f := fun w : (Fin n → Fin 3 → V) × ℝ => (w.2, trigPath (w.1 i) w.2))
    (contDiff_snd.prodMk (contDiff_trigPath.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin 3 → V) i).contDiff.comp
        contDiff_fst).prodMk contDiff_snd))).contDiffAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The derivative of the coordinates along the coefficients. -/
lemma fderiv_pathCoord_inl {b : F} {i : Fin n} {w : (Fin n → Fin 3 → V) × ℝ}
    (hU : trigPath (w.1 i) w.2 ∈ U) (hw : pathCurve q w.1 i w.2 ∈ (extChartAt I b).source)
        (δ : Fin n → Fin 3 → V) :
    fderiv ℝ (pathCoord I q b i) w (δ, 0) =
      fderiv ℝ (fun r => extChartAt I b (q i r)) (w.2, trigPath (w.1 i) w.2)
        (0, trigPath (δ i) w.2) := by
  have hline : HasDerivAt (fun r : ℝ => w + r • (δ, (0 : ℝ))) (δ, (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δ, (0 : ℝ))).const_add w
  have h1 := (((contDiffAt_pathCoord hUo hq hU hw).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp))
  have hline' : HasDerivAt (fun r : ℝ => ((w.2, trigPath (w.1 i) w.2 + r • trigPath (δ i) w.2) :
      ℝ × V)) ((0 : ℝ), trigPath (δ i) w.2) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) w.2).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const (trigPath (δ i) w.2)).const_add (trigPath (w.1 i) w.2))
  have h2 := (((contDiffAt_chart_comp hUo hq ‹_› hw).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline' (by simp))
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
  simp [pathCoord, pathCurve, trigPath_add, trigPath_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The coordinate velocity of a curve. -/
lemma fderiv_pathCoord_inr {b : F} {i : Fin n} {w : (Fin n → Fin 3 → V) × ℝ}
    (hU : trigPath (w.1 i) w.2 ∈ U) (hw : pathCurve q w.1 i w.2 ∈ (extChartAt I b).source) :
    fderiv ℝ (pathCoord I q b i) w (0, 1) =
        mfderiv I 𝓘(ℝ, E) (extChartAt I b) (pathCurve q w.1 i w.2)
          (curveVelocity I (pathCurve q w.1 i) w.2) ∧
      fderiv ℝ (pathCoord I q b i) w (0, 1) =
        fderiv ℝ (fun r => extChartAt I b (q i r)) (w.2, trigPath (w.1 i) w.2)
          (1, trigVelocity (w.1 i) w.2) := by
  have hd := ((contDiffAt_pathCoord hUo hq hU hw).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    w.2 (f := fun r : ℝ => (w.1, r)) ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)) rfl
  constructor
  · have hγ : MDifferentiableAt 𝓘(ℝ) I (pathCurve q w.1 i) w.2 :=
      ((contMDiffAt_push hUo hq (r := (w.2, trigPath (w.1 i) w.2)) hU).comp w.2
        (f := fun t : ℝ => (t, trigPath (w.1 i) t)) ((contDiff_id.prodMk
          (contDiff_trigPath.comp (contDiff_const.prodMk contDiff_id))).contMDiff w.2)
        ).mdifferentiableAt (by simp)
    exact hd.deriv.symm.trans (mfderiv_extChartAt_curveVelocity hγ hw).symm
  · exact hd.unique (((contDiffAt_chart_comp hUo hq ‹_› hw).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt
      w.2 ((hasDerivAt_id w.2).prodMk (hasDerivAt_trigPath (w.1 i) w.2)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Countably many charts catch all the points of one curve, whatever its coefficients. -/
lemma exists_countable_charts (i : Fin n) :
    ∃ T : Set F, T.Countable ∧ ∀ (θ : Fin n → Fin 3 → V) (t : ℝ), trigPath (θ i) t ∈ U →
      ∃ b ∈ T, pathCurve q θ i t ∈ (extChartAt I b).source := by
  have hc : Continuous fun w : (Fin n → Fin 3 → V) × ℝ => (w.2, trigPath (w.1 i) w.2) := by
    unfold trigPath; fun_prop
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun b : F => (fun w : (Fin n → Fin 3 → V) × ℝ => (w.2, trigPath (w.1 i) w.2)) ⁻¹'
      ((univ ×ˢ U) ∩ q i ⁻¹' (extChartAt I b).source))
    fun b => ((hq i).continuousOn.isOpen_inter_preimage (isOpen_univ.prod hUo)
      (isOpen_extChartAt_source b)).preimage hc
  refine ⟨T, hT, fun θ t hU => ?_⟩
  have h : (θ, t) ∈ ⋃ b : F, (fun w : (Fin n → Fin 3 → V) × ℝ => (w.2, trigPath (w.1 i) w.2)) ⁻¹'
      ((univ ×ˢ U) ∩ q i ⁻¹' (extChartAt I b).source) :=
    mem_iUnion.2 ⟨pathCurve q θ i t, ⟨trivial, hU⟩, mem_extChartAt_source _⟩
  rw [← hcov] at h
  obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 h
  exact ⟨b, hb, hb'.2⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- In a chart the derivative along the push is onto where the push moves the point. -/
lemma exists_fderiv_push_eq {b : F} {i : Fin n} {t : ℝ} {v : V} (hv : v ∈ U)
    (hs : Surjective (mfderiv 𝓘(ℝ, V) I (fun v => q i (t, v)) v))
    (hw : q i (t, v) ∈ (extChartAt I b).source) (y : E) :
    ∃ a : V, fderiv ℝ (fun r => extChartAt I b (q i r)) (t, v) (0, a) = y := by
  obtain ⟨u, hu⟩ := (isInvertible_mfderiv_extChartAt (I := I) hw).surjective y
  obtain ⟨a, ha⟩ := hs u
  refine ⟨a, ?_⟩
  have hc := ((contDiffAt_chart_comp hUo hq ‹_› hw).differentiableAt (by simp)).hasFDerivAt.comp v
    (f := fun v : V => ((t, v) : ℝ × V)) (hasFDerivAt_prodMk_right t v)
  have hm := mfderiv_comp (g := extChartAt I b) (f := fun v => q i (t, v)) v
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I]))
    (((contMDiffAt_push hUo hq (r := (t, v)) hv).comp v (f := fun v : V => ((t, v) : ℝ × V))
      ((contDiff_const.prodMk contDiff_id).contMDiff v)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  rw [← hu, ← ha]
  exact (DFunLike.congr_fun hc.fderiv a).symm.trans (DFunLike.congr_fun hm a)

variable [MeasurableSpace (Fin n → Fin 3 → V)] [BorelSpace (Fin n → Fin 3 → V)]
  (μ : Measure (Fin n → Fin 3 → V)) [μ.IsAddHaarMeasure]

/-- For almost all coefficients the curves are immersed where they are moved. -/
lemma null_setOf_curveVelocity_eq_zero (hE : finrank ℝ E = 2) :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧ ∃ i t, IsMovedAt I q θ i t ∧
      curveVelocity I (pathCurve q θ i) t = 0} = 0 := by
  have hloc : ∀ i (b : F), μ {θ | (∀ j t, trigPath (θ j) t ∈ U) ∧ ∃ t, IsMovedAt I q θ i t ∧
      pathCurve q θ i t ∈ (extChartAt I b).source ∧
      curveVelocity I (pathCurve q θ i) t = 0} = 0 := by
    intro i b
    let Φ : (Fin n → Fin 3 → V) × ℝ → E := fun w => fderiv ℝ (pathCoord I q b i) w (0, 1)
    refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
      (s := {w | (∀ j t, trigPath (w.1 j) t ∈ U) ∧ IsMovedAt I q w.1 i w.2 ∧
        pathCurve q w.1 i w.2 ∈ (extChartAt I b).source})
      (by simp [hE]) (fun w hw _ => ?_) fun w hw _ => ?_)
    · rintro θ ⟨hU, t, hmv, hsrc, h0⟩
      refine ⟨t, ⟨hU, hmv, hsrc⟩, ?_, fun h => ?_⟩
      · refine ((fderiv_pathCoord_inr hUo hq (w := (θ, t)) (hU i t) hsrc).1).trans ?_
        show mfderiv I 𝓘(ℝ, E) (extChartAt I b) (pathCurve q θ i t)
          (curveVelocity I (pathCurve q θ i) t) = _
        erw [h0, map_zero]
        rfl
      · have := LinearMap.finrank_le_finrank_of_surjective
          (f := ((fderiv ℝ Φ (θ, t)).comp (ContinuousLinearMap.inr ℝ _ ℝ)).toLinearMap) h
        simp [hE] at this
    · exact ((((contDiffAt_pathCoord hUo hq (hw.1 i w.2) hw.2.2).fderiv_right (m := ∞)
          le_rfl).clm_apply
        contDiffAt_const).of_le (by simp))
    · obtain ⟨hU, hmv, hsrc⟩ := hw
      intro y
      set G := fderiv ℝ (fun r => extChartAt I b (q i r)) (w.2, trigPath (w.1 i) w.2)
      obtain ⟨a, ha⟩ := exists_fderiv_push_eq hUo hq (hU i w.2) hmv hsrc y
      obtain ⟨d, hd0, hd1⟩ := exists_trigPath_eq_zero_velocity_eq w.2 a
      let δ : Fin n → Fin 3 → V := update 0 i d
      refine ⟨δ, ?_⟩
      have hline : HasDerivAt (fun r : ℝ => w + r • (δ, (0 : ℝ))) (δ, (0 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δ, (0 : ℝ))).const_add w
      have h1 := (((((contDiffAt_pathCoord hUo hq (hU i w.2) hsrc).fderiv_right (m := ∞)
          le_rfl).clm_apply
        contDiffAt_const).differentiableAt (by simp) : DifferentiableAt ℝ Φ w)
          ).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      have h2 : HasDerivAt (fun r : ℝ => G (1, trigVelocity (w.1 i) w.2 + r • a))
          (G ((0 : ℝ), a)) 0 := by
        refine G.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (trigVelocity (w.1 i) w.2))
      refine (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))).trans ha
      have hcoef : (w + r • (δ, (0 : ℝ))).1 i = w.1 i + r • d := by simp [δ]
      have hpath : trigPath ((w + r • (δ, (0 : ℝ))).1 i) (w + r • (δ, (0 : ℝ))).2 =
          trigPath (w.1 i) w.2 := by
        rw [hcoef, trigPath_add, trigPath_smul]
        simp [hd0]
      have hpt : pathCurve q (w + r • (δ, (0 : ℝ))).1 i (w + r • (δ, (0 : ℝ))).2 =
          pathCurve q w.1 i w.2 := by
        simp only [pathCurve, hpath]; simp
      show Φ (w + r • (δ, (0 : ℝ))) = _
      simp only [Φ, (fderiv_pathCoord_inr hUo hq (hpath ▸ hU i w.2) (hpt ▸ hsrc :
        pathCurve q (w + r • (δ, (0 : ℝ))).1 i (w + r • (δ, (0 : ℝ))).2 ∈ _)).2, hcoef,
        trigVelocity_add, trigVelocity_smul]
      simp [G, hd1, hd0, trigPath_add, trigPath_smul]
  choose T hT hcov using fun i => exists_countable_charts (I := I) hUo hq i
  have : ∀ i, Countable (T i) := fun i => (hT i).to_subtype
  refine measure_mono_null (fun θ hθ => ?_)
    (measure_iUnion_null fun i => measure_iUnion_null fun b : T i => hloc i b.1)
  obtain ⟨hU, i, t, hmv, h0⟩ := hθ
  obtain ⟨b, hb, hmem⟩ := hcov i θ t (hU i t)
  exact mem_iUnion₂.2 ⟨i, ⟨b, hb⟩, hU, t, hmv, hmem, h0⟩

omit [IsManifold I ∞ F] [FiniteDimensional ℝ V] hUo hq
  [MeasurableSpace (Fin n → Fin 3 → V)] [BorelSpace (Fin n → Fin 3 → V)] in
/-- A linear map of a plane whose values on the axes are not independent is not onto a surface. -/
lemma not_surjective_of_not_linearIndependent (hE : finrank ℝ E = 2) {D : ℝ × ℝ →L[ℝ] E}
    (h : ¬LinearIndependent ℝ ![D (1, 0), -D (0, 1)]) : ¬Surjective D := by
  intro hs
  apply h
  have hinj : Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [hE])).2 hs
  rw [LinearIndependent.pair_iff]
  intro a c hac
  have hz : D (a, -c) = 0 := by
    rw [show ((a, -c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + (-c) • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, neg_smul, ← smul_neg]
    exact hac
  have := (injective_iff_map_eq_zero D).1 hinj _ hz
  simpa using this

/-- For almost all coefficients the double points with a moved branch are transversal. -/
lemma null_setOf_tangency (hE : finrank ℝ E = 2) :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧ ∃ i j s t, IsMovedAt I q θ i s ∧
      IsDistinctParam (i, s) (j, t) ∧
      pathCurve q θ i s = pathCurve q θ j t ∧ ¬LinearIndependent ℝ (M := E)
        ![curveVelocity I (pathCurve q θ i) s, curveVelocity I (pathCurve q θ j) t]} = 0 := by
  have hloc : ∀ i j (b : F), μ {θ | (∀ k t, trigPath (θ k) t ∈ U) ∧ ∃ s t,
      IsMovedAt I q θ i s ∧ IsDistinctParam (i, s) (j, t) ∧ pathCurve q θ i s = pathCurve q θ j t ∧
      pathCurve q θ i s ∈ (extChartAt I b).source ∧ ¬LinearIndependent ℝ (M := E)
        ![curveVelocity I (pathCurve q θ i) s, curveVelocity I (pathCurve q θ j) t]} = 0 := by
    intro i j b
    let Φ : (Fin n → Fin 3 → V) × ℝ × ℝ → E := fun w =>
      pathCoord I q b i (w.1, w.2.1) - pathCoord I q b j (w.1, w.2.2)
    let L₁ : (Fin n → Fin 3 → V) × ℝ × ℝ →L[ℝ] (Fin n → Fin 3 → V) × ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    let L₂ : (Fin n → Fin 3 → V) × ℝ × ℝ →L[ℝ] (Fin n → Fin 3 → V) × ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    let S : Set ((Fin n → Fin 3 → V) × ℝ × ℝ) := {w | (∀ k t, trigPath (w.1 k) t ∈ U) ∧
      IsMovedAt I q w.1 i w.2.1 ∧ IsDistinctParam (i, w.2.1) (j, w.2.2) ∧
      pathCurve q w.1 i w.2.1 ∈ (extChartAt I b).source ∧
      pathCurve q w.1 j w.2.2 ∈ (extChartAt I b).source}
    have hd : ∀ w ∈ S, ContDiffAt ℝ ∞ Φ w ∧ ∀ v,
        fderiv ℝ Φ w v = fderiv ℝ (pathCoord I q b i) (L₁ w) (L₁ v) -
          fderiv ℝ (pathCoord I q b j) (L₂ w) (L₂ v) := by
      intro w hw
      have h1 := contDiffAt_pathCoord hUo hq (b := b) (w := L₁ w) (hw.1 i w.2.1) hw.2.2.2.1
      have h2 := contDiffAt_pathCoord hUo hq (b := b) (w := L₂ w) (hw.1 j w.2.2) hw.2.2.2.2
      refine ⟨(h1.comp w L₁.contDiff.contDiffAt).sub (h2.comp w L₂.contDiff.contDiffAt), fun v =>
          ?_⟩
      have h := ((h1.differentiableAt (by simp)).hasFDerivAt.comp w L₁.hasFDerivAt).sub
        ((h2.differentiableAt (by simp)).hasFDerivAt.comp w L₂.hasFDerivAt)
      exact DFunLike.congr_fun h.fderiv v
    refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ) (s := S)
      (by simp [hE]) (fun w hw _ => (hd w hw).1.of_le (by simp)) fun w hw _ => ?_)
    · rintro θ ⟨hU, s, t, hmv, hne, he, hsrc, hli⟩
      have hsrc' : pathCurve q θ j t ∈ (extChartAt I b).source := he ▸ hsrc
      refine ⟨(s, t), ⟨hU, hmv, hne, hsrc, hsrc'⟩, by simp [Φ, pathCoord, he],
        not_surjective_of_not_linearIndependent hE fun h => hli ?_⟩
      have e1 : ((fderiv ℝ Φ (θ, s, t)).comp (ContinuousLinearMap.inr ℝ _ (ℝ × ℝ))) (1, 0) =
          mfderiv I 𝓘(ℝ, E) (extChartAt I b) (pathCurve q θ i s)
            (curveVelocity I (pathCurve q θ i) s) := by
        refine ((hd _ ⟨hU, hmv, hne, hsrc, hsrc'⟩).2 _).trans ?_
        refine Eq.trans ?_ (fderiv_pathCoord_inr hUo hq (w := (θ, s)) (hU i s) hsrc).1
        simp [L₁, L₂, Prod.mk_zero_zero]
      have e2 : -(((fderiv ℝ Φ (θ, s, t)).comp (ContinuousLinearMap.inr ℝ _ (ℝ × ℝ))) (0, 1)) =
          mfderiv I 𝓘(ℝ, E) (extChartAt I b) (pathCurve q θ j t)
            (curveVelocity I (pathCurve q θ j) t) := by
        refine (congrArg Neg.neg ((hd _ ⟨hU, hmv, hne, hsrc, hsrc'⟩).2 _)).trans ?_
        refine Eq.trans ?_ (fderiv_pathCoord_inr hUo hq (w := (θ, t)) (hU j t) hsrc').1
        simp [L₁, L₂, Prod.mk_zero_zero]
      rw [e1, e2] at h
      revert h
      generalize curveVelocity I (pathCurve q θ i) s = a
      generalize curveVelocity I (pathCurve q θ j) t = c
      revert a c
      rw [← he]
      exact fun a c h => (linearIndependent_extChartAt_pair_iff hsrc a c).1 h
    · obtain ⟨hU, hmv, hne, hsrc, hsrc'⟩ := hw
      intro y
      obtain ⟨a, ha⟩ := exists_fderiv_push_eq hUo hq (hU i w.2.1) hmv hsrc y
      obtain ⟨δ, h1, h2, -⟩ := exists_pathCoefficients (y := (j, w.2.2)) (z := (j, w.2.2)) hne hne a
      refine ⟨δ, ((hd w ⟨hU, hmv, hne, hsrc, hsrc'⟩).2 (δ, 0)).trans ?_⟩
      show fderiv ℝ (pathCoord I q b i) (L₁ w) (δ, 0) -
        fderiv ℝ (pathCoord I q b j) (L₂ w) (δ, 0) = y
      have hU₁ : trigPath ((L₁ w).1 i) (L₁ w).2 ∈ U := hU i w.2.1
      have hU₂ : trigPath ((L₂ w).1 j) (L₂ w).2 ∈ U := hU j w.2.2
      rw [fderiv_pathCoord_inl hUo hq (w := L₁ w) hU₁ hsrc,
        fderiv_pathCoord_inl hUo hq (w := L₂ w) hU₂ hsrc']
      have h1' : trigPath (δ i) (L₁ w).2 = a := h1
      have h2' : trigPath (δ j) (L₂ w).2 = 0 := h2
      rw [h1', h2', Prod.mk_zero_zero, map_zero, sub_zero]
      exact ha
  choose T hT hcov using fun i => exists_countable_charts (I := I) hUo hq i
  have : ∀ i, Countable (T i) := fun i => (hT i).to_subtype
  refine measure_mono_null (fun θ hθ => ?_) (measure_iUnion_null fun i =>
    measure_iUnion_null fun j => measure_iUnion_null fun b : T i => hloc i j b.1)
  obtain ⟨hU, i, j, s, t, hmv, hne, he, hli⟩ := hθ
  obtain ⟨b, hb, hmem⟩ := hcov i θ s (hU i s)
  exact mem_iUnion.2
    ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨b, hb⟩, hU, s, t, hmv, hne, he, hmem, hli⟩⟩⟩

/-- For almost all coefficients there are no triple points with two moved branches. -/
lemma null_setOf_triple (hE : finrank ℝ E = 2) :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧ ∃ i j k s t u, IsMovedAt I q θ j t ∧
      IsMovedAt I q θ k u ∧ IsDistinctParam (i, s) (j, t) ∧
      IsDistinctParam (i, s) (k, u) ∧ IsDistinctParam (j, t) (k, u) ∧
      pathCurve q θ i s = pathCurve q θ j t ∧ pathCurve q θ i s = pathCurve q θ k u} = 0 := by
  have hloc : ∀ i j k (b : F), μ {θ | (∀ l t, trigPath (θ l) t ∈ U) ∧ ∃ s t u,
      IsMovedAt I q θ j t ∧ IsMovedAt I q θ k u ∧ IsDistinctParam (i, s) (j, t) ∧ IsDistinctParam
          (i, s) (k, u) ∧
      IsDistinctParam (j, t) (k, u) ∧ pathCurve q θ i s = pathCurve q θ j t ∧
      pathCurve q θ i s = pathCurve q θ k u ∧
      pathCurve q θ i s ∈ (extChartAt I b).source} = 0 := by
    intro i j k b
    let Φ : (Fin n → Fin 3 → V) × ℝ × ℝ × ℝ → E × E := fun w =>
      (pathCoord I q b i (w.1, w.2.1) - pathCoord I q b j (w.1, w.2.2.1),
        pathCoord I q b i (w.1, w.2.1) - pathCoord I q b k (w.1, w.2.2.2))
    let pr : (Fin n → Fin 3 → V) × ℝ × ℝ × ℝ →L[ℝ] Fin n → Fin 3 → V :=
      ContinuousLinearMap.fst ℝ _ _
    let ρ : (Fin n → Fin 3 → V) × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ _)
    let L₁ := pr.prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let L₂ := pr.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ρ)
    let L₃ := pr.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ρ)
    let S : Set ((Fin n → Fin 3 → V) × ℝ × ℝ × ℝ) := {w | (∀ l t, trigPath (w.1 l) t ∈ U) ∧
      IsMovedAt I q w.1 j w.2.2.1 ∧ IsMovedAt I q w.1 k w.2.2.2 ∧
      IsDistinctParam (i, w.2.1) (j, w.2.2.1) ∧ IsDistinctParam (i, w.2.1) (k, w.2.2.2) ∧
      IsDistinctParam (j, w.2.2.1) (k, w.2.2.2) ∧
      pathCurve q w.1 i w.2.1 ∈ (extChartAt I b).source ∧
      pathCurve q w.1 j w.2.2.1 ∈ (extChartAt I b).source ∧
      pathCurve q w.1 k w.2.2.2 ∈ (extChartAt I b).source}
    have hd : ∀ w ∈ S, ContDiffAt ℝ ∞ Φ w ∧ ∀ v, fderiv ℝ Φ w v =
        (fderiv ℝ (pathCoord I q b i) (L₁ w) (L₁ v) - fderiv ℝ (pathCoord I q b j) (L₂ w) (L₂ v),
          fderiv ℝ (pathCoord I q b i) (L₁ w) (L₁ v) -
            fderiv ℝ (pathCoord I q b k) (L₃ w) (L₃ v)) := by
      intro w hw
      obtain ⟨hU, -, -, -, -, -, s1, s2, s3⟩ := hw
      have h1 := contDiffAt_pathCoord hUo hq (b := b) (w := L₁ w) (hU i _) s1
      have h2 := contDiffAt_pathCoord hUo hq (b := b) (w := L₂ w) (hU j _) s2
      have h3 := contDiffAt_pathCoord hUo hq (b := b) (w := L₃ w) (hU k _) s3
      refine ⟨((h1.comp w L₁.contDiff.contDiffAt).sub (h2.comp w L₂.contDiff.contDiffAt)).prodMk
        ((h1.comp w L₁.contDiff.contDiffAt).sub (h3.comp w L₃.contDiff.contDiffAt)), fun v => ?_⟩
      have h := (((h1.differentiableAt (by simp)).hasFDerivAt.comp w L₁.hasFDerivAt).sub
        ((h2.differentiableAt (by simp)).hasFDerivAt.comp w L₂.hasFDerivAt)).prodMk
        (((h1.differentiableAt (by simp)).hasFDerivAt.comp w L₁.hasFDerivAt).sub
          ((h3.differentiableAt (by simp)).hasFDerivAt.comp w L₃.hasFDerivAt))
      exact DFunLike.congr_fun h.fderiv v
    refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ) (s := S)
      (by simp [hE]) (fun w hw _ => (hd w hw).1.of_le (by simp)) fun w hw _ => ?_)
    · rintro θ ⟨hU, s, t, u, m2, m3, h1, h2, h3, e1, e2, hsrc⟩
      refine ⟨(s, t, u), ⟨hU, m2, m3, h1, h2, h3, hsrc, e1 ▸ hsrc, e2 ▸ hsrc⟩,
        by simp [Φ, pathCoord, ← e1, ← e2], fun h => ?_⟩
      have := LinearMap.finrank_le_finrank_of_surjective
        (f := ((fderiv ℝ Φ (θ, s, t, u)).comp (ContinuousLinearMap.inr ℝ _ _)).toLinearMap) h
      simp [hE] at this
    · obtain ⟨hU, m2, m3, d12, d13, d23, s1, s2, s3⟩ := hw
      rintro ⟨y, z⟩
      obtain ⟨a, ha⟩ := exists_fderiv_push_eq hUo hq (hU j w.2.2.1) m2 s2 (-y)
      obtain ⟨c, hc⟩ := exists_fderiv_push_eq hUo hq (hU k w.2.2.2) m3 s3 (-z)
      have d21 : IsDistinctParam (j, w.2.2.1) (i, w.2.1) := d12.imp Ne.symm fun h m hm =>
        h (-m) (by push_cast; linarith)
      have d31 : IsDistinctParam (k, w.2.2.2) (i, w.2.1) := d13.imp Ne.symm fun h m hm =>
        h (-m) (by push_cast; linarith)
      have d32 : IsDistinctParam (k, w.2.2.2) (j, w.2.2.1) := d23.imp Ne.symm fun h m hm =>
        h (-m) (by push_cast; linarith)
      obtain ⟨δ, h1, h2, h3⟩ := exists_pathCoefficients d21 d23 a
      obtain ⟨ε, g1, g2, g3⟩ := exists_pathCoefficients d31 d32 c
      refine ⟨δ + ε, ((hd w ⟨hU, m2, m3, d12, d13, d23, s1, s2, s3⟩).2 (δ + ε, 0)).trans ?_⟩
      have hU₁ : trigPath ((L₁ w).1 i) (L₁ w).2 ∈ U := hU i _
      have hU₂ : trigPath ((L₂ w).1 j) (L₂ w).2 ∈ U := hU j _
      have hU₃ : trigPath ((L₃ w).1 k) (L₃ w).2 ∈ U := hU k _
      show (fderiv ℝ (pathCoord I q b i) (L₁ w) (δ + ε, 0) -
          fderiv ℝ (pathCoord I q b j) (L₂ w) (δ + ε, 0),
        fderiv ℝ (pathCoord I q b i) (L₁ w) (δ + ε, 0) -
          fderiv ℝ (pathCoord I q b k) (L₃ w) (δ + ε, 0)) = (y, z)
      rw [fderiv_pathCoord_inl hUo hq (w := L₁ w) hU₁ s1,
        fderiv_pathCoord_inl hUo hq (w := L₂ w) hU₂ s2,
        fderiv_pathCoord_inl hUo hq (w := L₃ w) hU₃ s3]
      have p1 : trigPath ((δ + ε) i) (L₁ w).2 = 0 := by
        rw [Pi.add_apply, trigPath_add]
        exact (congrArg₂ (· + ·) h2 g2).trans (add_zero _)
      have p2 : trigPath ((δ + ε) j) (L₂ w).2 = a := by
        rw [Pi.add_apply, trigPath_add]
        exact (congrArg₂ (· + ·) h1 g3).trans (add_zero _)
      have p3 : trigPath ((δ + ε) k) (L₃ w).2 = c := by
        rw [Pi.add_apply, trigPath_add]
        exact (congrArg₂ (· + ·) h3 g1).trans (zero_add _)
      rw [p1, p2, p3, Prod.mk_zero_zero, map_zero, zero_sub, zero_sub]
      exact Prod.ext (neg_eq_iff_eq_neg.2 ha) (neg_eq_iff_eq_neg.2 hc)
  choose T hT hcov using fun i => exists_countable_charts (I := I) hUo hq i
  have : ∀ i, Countable (T i) := fun i => (hT i).to_subtype
  refine measure_mono_null (fun θ hθ => ?_) (measure_iUnion_null fun i =>
    measure_iUnion_null fun j => measure_iUnion_null fun k =>
      measure_iUnion_null fun b : T i => hloc i j k b.1)
  obtain ⟨hU, i, j, k, s, t, u, m2, m3, h1, h2, h3, e1, e2⟩ := hθ
  obtain ⟨b, hb, hmem⟩ := hcov i θ s (hU i s)
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, mem_iUnion.2
    ⟨⟨b, hb⟩, hU, s, t, u, m2, m3, h1, h2, h3, e1, e2, hmem⟩⟩⟩⟩

variable (hsub : ∀ i t, ∀ v ∈ U, Surjective (mfderiv 𝓘(ℝ, V) I (fun v => q i (t, v)) v))
include hsub

/-- For almost all coefficients the curves are in general position. -/
theorem null_setOf_not_general (hE : finrank ℝ E = 2) :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧ ¬((∀ i t, curveVelocity I (pathCurve q θ i) t ≠ 0) ∧
      (∀ i j s t, IsDistinctParam (i, s) (j, t) → pathCurve q θ i s = pathCurve q θ j t →
        LinearIndependent ℝ (M := E)
          ![curveVelocity I (pathCurve q θ i) s, curveVelocity I (pathCurve q θ j) t]) ∧
      ∀ i j k s t u, IsDistinctParam (i, s) (j, t) → IsDistinctParam (i, s) (k, u) →
        IsDistinctParam (j, t) (k, u) → pathCurve q θ i s = pathCurve q θ j t →
        pathCurve q θ i s ≠ pathCurve q θ k u)} = 0 := by
  refine measure_mono_null (fun θ ⟨hU, h⟩ => ?_)
    (measure_union_null (null_setOf_curveVelocity_eq_zero hUo hq μ hE)
      (measure_union_null (null_setOf_tangency hUo hq μ hE)
        (null_setOf_triple hUo hq μ hE)))
  have hmv : ∀ i t, IsMovedAt I q θ i t := fun i t => hsub i t _ (hU i t)
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, hU, hmv, implies_true, true_and, not_or, not_exists,
    not_and] at hc
  exact h ⟨hc.1, fun i j s t hd he => by_contra (hc.2.1 i j s t hd he),
    fun i j k s t u h1 h2 h3 e1 => hc.2.2 i j k s t u h1 h2 h3 e1⟩

omit hUo hq hsub [MeasurableSpace (Fin n → Fin 3 → V)] [BorelSpace (Fin n → Fin 3 → V)]
  [IsManifold I ∞ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Small coefficients keep all paths in a neighbourhood of zero. -/
theorem eventually_trigPath_mem {W : Set V} (hW : W ∈ 𝓝 (0 : V)) :
    ∀ᶠ θ : Fin n → Fin 3 → V in 𝓝 0, ∀ i t, trigPath (θ i) t ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → Fin 3 → V) (by positivity : 0 < ε / 4)]
    with θ hθ i t
  refine hball (mem_ball_zero_iff.2 ?_)
  rw [mem_ball_zero_iff] at hθ
  have h : ∀ k, ‖θ i k‖ ≤ ‖θ‖ := fun k => (norm_le_pi_norm (θ i) k).trans (norm_le_pi_norm θ i)
  calc ‖trigPath (θ i) t‖
      ≤ ‖θ i 0‖ + |Real.cos (2 * Real.pi * t)| * ‖θ i 1‖ +
          |Real.sin (2 * Real.pi * t)| * ‖θ i 2‖ := by
        simpa [trigPath, norm_smul] using
          norm_add₃_le (a := θ i 0) (b := Real.cos (2 * Real.pi * t) • θ i 1)
            (c := Real.sin (2 * Real.pi * t) • θ i 2)
    _ ≤ ‖θ‖ + 1 * ‖θ‖ + 1 * ‖θ‖ := by
        gcongr
        exacts [h 0, Real.abs_cos_le_one _, h 1, Real.abs_sin_le_one _, h 2]
    _ < ε := by linarith

end Canon.Skein

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Almost all trigonometric perturbations of a framed link have a regular shadow: let the bands
`Q i` depend on a parameter in an open set `U` of `V`, with shadows in the interior whose
derivative along `V` is onto. For almost all coefficients with paths in `U`, if the perturbed
bands form a framed link then its shadow is regular. -/
theorem null_setOf_not_isRegularShadow (hE : Module.finrank ℝ E = 2) {p : M → F}
    (hp : ContMDiff J I ∞ p) {n : ℕ} {Q : Fin n → ℝ × V → TangentBundle J M} {U : Set V}
    (hUo : IsOpen U) (hQ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × V) J.tangent ∞ (Q i) (univ ×ˢ U))
    (hint : ∀ i t, ∀ v ∈ U, I.IsInteriorPoint (p (Q i (t, v)).proj))
    (hsub : ∀ i t, ∀ v ∈ U,
      Surjective (mfderiv 𝓘(ℝ, V) I (fun v => p (Q i (t, v)).proj) v))
    [MeasurableSpace (Fin n → Fin 3 → V)] [BorelSpace (Fin n → Fin 3 → V)]
    (μ : Measure (Fin n → Fin 3 → V)) [μ.IsAddHaarMeasure] :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧
      ∃ h : IsFramedLinkBand fun i t => Q i (t, trigPath (θ i) t),
        ¬(⟨n, fun i t => Q i (t, trigPath (θ i) t), h⟩ : FramedLink J M).IsRegularShadow I p} = 0
    := by
  refine measure_mono_null ?_ (null_setOf_not_general (q := fun i r => p (Q i r).proj) hUo
    (fun i => hp.comp_contMDiffOn ((Bundle.contMDiff_proj (IB := J)
      (TangentSpace J : M → Type _)).comp_contMDiffOn (hQ i))) μ hsub hE)
  rintro θ ⟨hU, hb, hreg⟩
  refine ⟨hU, fun ⟨himm, htr, hno⟩ => hreg ?_⟩
  have hd : ∀ (i j : Fin n) (s t : ℝ),
      (Q i (s, trigPath (θ i) s)).proj ≠ (Q j (t, trigPath (θ j) t)).proj →
        IsDistinctParam (i, s) (j, t) := fun i j s t hne => by
    by_contra h
    simp only [IsDistinctParam, not_or, not_forall, not_not] at h
    obtain ⟨rfl, k, rfl⟩ := h
    have hper : Function.Periodic (fun t => (Q i (t, trigPath (θ i) t)).proj) 1 :=
      fun t => congrArg TotalSpace.proj (hb.periodic i t)
    exact hne (by simpa using (hper.int_mul k s).symm)
  refine ⟨fun i t => hint i t _ (hU i t), fun i t => himm i t,
    fun i j s t he hne => htr i j s t (hd i j s t hne) he, fun y hy z hz w hw eyz eyw => ?_⟩
  obtain ⟨i, s, rfl⟩ := mem_image_iff.1 hy
  obtain ⟨j, t, rfl⟩ := mem_image_iff.1 hz
  obtain ⟨k, u, rfl⟩ := mem_image_iff.1 hw
  by_contra hc
  simp only [not_or] at hc
  exact hno i j k s t u (hd i j s t hc.1) (hd i k s u hc.2.1) (hd j k t u hc.2.2) eyz eyw

end Canon.FramedLink

end
