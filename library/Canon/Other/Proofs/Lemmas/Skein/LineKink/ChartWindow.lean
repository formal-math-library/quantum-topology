import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.NormalCoordinates
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice

/-!
# A straight window on a band

Where a framed curve with a second field is interior and has independent velocity, framing and
second field, a chart that follows the three gives a positive embedding of space in which the
band is the vertically framed axis. It may be taken inside a given open set and off a given
closed set that misses the point.

## Main definitions

* `Canon.Skein.IsWindowFrame`: a band and a second field that span at one point.

## Main results

* `Canon.Skein.exists_bandWindow`
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

open LineKink (Space axis framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {β u : ℝ → TangentBundle I M}

/-- A smooth band and a smooth second field along it that, at the parameter `t₀`, make a frame
with the velocity. -/
structure IsWindowFrame (β u : ℝ → TangentBundle I M) (t₀ : ℝ) : Prop where
  smooth_band : ContMDiff 𝓘(ℝ) I.tangent ∞ β
  smooth : ContMDiff 𝓘(ℝ) I.tangent ∞ u
  proj : ∀ t, (u t).proj = (β t).proj
  independent : LinearIndependent ℝ (M := E)
    ![modelVec (I := I) (curveVelocity I (fun s => (β s).proj) t₀),
      modelVec (I := I) (β t₀).2, modelVec (I := I) (u t₀).2]

omit [FiniteDimensional ℝ E] in
lemma IsWindowFrame.contMDiff_curve {t₀ : ℝ} (hu : IsWindowFrame β u t₀) :
    ContMDiff 𝓘(ℝ) I ∞ fun t => (β t).proj :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hu.smooth_band

/-- The framed point turned by `φ` towards a second vector at its point and scaled by `ρ`. -/
def scaledPoint (ρ : ℝ) (p q : TangentBundle I M) (φ : ℝ) : TangentBundle I M :=
  ⟨p.proj, ((ρ * Real.cos φ) • modelVec (I := I) p.2 +
    (ρ * Real.sin φ) • modelVec (I := I) q.2 : E)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A turned and scaled framed point in a chart. -/
lemma tangentCoord_scaled (hproj : ∀ t, (u t).proj = (β t).proj) (x : M) (ρ φ t : ℝ) :
    tangentCoord I x (scaledPoint ρ (β t) (u t) φ) = (extChartAt I x ((β t).proj),
      (ρ * Real.cos φ) • (tangentCoord I x (β t)).2 +
        (ρ * Real.sin φ) • (tangentCoord I x (u t)).2) := by
  refine Prod.ext rfl ?_
  refine ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) (β t).proj).map_add _ _).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · exact (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (β t).proj).map_smul _ _
  · exact ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) (β t).proj).map_smul _ _).trans
      (congrArg ((ρ * Real.sin φ) • ·) (mfderiv_extChartAt_congr (hproj t).symm _))

/-- The turn of the outer coordinates by `0` or `π`. -/
def flipOuter (ν : ℝ) (hν : ν * ν = 1) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[ν * p 0, p 1, ν * p 2]
      map_add' := fun p q => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun c p => by ext j; fin_cases j <;> simp [mul_left_comm]
      invFun := fun p => !₂[ν * p 0, p 1, ν * p 2]
      left_inv := fun p => by ext j; fin_cases j <;> simp [← mul_assoc, hν]
      right_inv := fun p => by ext j; fin_cases j <;> simp [← mul_assoc, hν] }

lemma flipOuter_apply (ν : ℝ) (hν : ν * ν = 1) (p : Space) :
    flipOuter ν hν p = !₂[ν * p 0, p 1, ν * p 2] := rfl

lemma isPositiveEmbedding_flipOuter (ν : ℝ) (hν : ν * ν = 1) :
    IsPositiveEmbedding (standardOrientation 3) (flipOuter ν hν) := by
  have hdet : 0 < Matrix.det
      (Matrix.of fun a b => flipOuter ν hν (EuclideanSpace.single b 1) a) := by
    simp [Matrix.det_fin_three, flipOuter_apply, hν]
  have e : (fun p => (0 : Space) + flipOuter ν hν p) = flipOuter ν hν := by ext p; simp
  refine ⟨(flipOuter ν hν).toHomeomorph.isOpenEmbedding, (flipOuter ν hν).contDiff.contMDiff,
    finrank_euclideanSpace_fin, ?_⟩
  simpa only [e, zero_add] using
    Closure.isPositiveFrame_affine (0 : Space) (flipOuter ν hν) hdet finrank_euclideanSpace_fin

omit [FiniteDimensional ℝ E] in
/-- The data of a component in a chart are smooth where the curve is in the chart. -/
lemma contDiffAt_chartData {t₀ : ℝ} (hu : IsWindowFrame β u t₀) {x : M} {t : ℝ}
    (ht : (β t).proj ∈ (extChartAt I x).source) :
    ContDiffAt ℝ ∞ (fun t => extChartAt I x ((β t).proj)) t ∧
      ContDiffAt ℝ ∞ (fun t => (tangentCoord I x (β t)).2) t ∧
      ContDiffAt ℝ ∞ (fun t => (tangentCoord I x (u t)).2) t := by
  have hb := contDiffAt_tangentCoord (hu.smooth_band t) ht
  have hc := contDiffAt_tangentCoord (hu.smooth t) (x := x) (by rw [hu.proj]; exact ht)
  exact ⟨hb.fst, hb.snd, hc.snd⟩

/-- In the chart at the point of parameter `t₀`, the curve, pushed along the second normal field
in the first coordinate and along the framing in the third. -/
def chartWindow (β u : ℝ → TangentBundle I M)
    (t₀ : ℝ) (p : Space) : E :=
  extChartAt I ((β t₀).proj) ((β (t₀ + p 1)).proj) +
    p 0 • (tangentCoord I ((β t₀).proj) (u (t₀ + p 1))).2 +
    p 2 • (tangentCoord I ((β t₀).proj) (β (t₀ + p 1))).2

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_chartWindow {t₀ : ℝ} (hu : IsWindowFrame β u t₀) {p : Space}
    (hp : (β (t₀ + p 1)).proj ∈ (extChartAt I ((β t₀).proj)).source) :
    ContDiffAt ℝ ∞ (chartWindow β u t₀) p := by
  obtain ⟨h1, h2, h3⟩ := contDiffAt_chartData hu hp
  have ha : ContDiffAt ℝ ∞ (fun q : Space => t₀ + q 1) p :=
    contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt)
  exact ((h1.comp p ha).add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.smul
    (h3.comp p ha))).add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.smul
    (h2.comp p ha))

lemma bijective_fderiv_chartWindow (hE : finrank ℝ E = 3) {t₀ : ℝ} (hu : IsWindowFrame β u t₀) :
    Bijective (fderiv ℝ (chartWindow β u t₀) 0) := by
  set x := (β t₀).proj
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  set C : ℝ → E := fun t => extChartAt I x ((β t).proj) with hC
  set V : ℝ → E := fun t => (tangentCoord I x (β t)).2 with hV
  set W : ℝ → E := fun t => (tangentCoord I x (u t)).2 with hW
  set G : Space → E := chartWindow β u t₀ with hG
  have hsrc0 : (β (t₀ + (0 : Space) 1)).proj ∈ (extChartAt I x).source := by simp [x]
  obtain ⟨h1, -, -⟩ := contDiffAt_chartData hu hx
  have hd : DifferentiableAt ℝ G 0 := (contDiffAt_chartWindow hu hsrc0).differentiableAt (by simp)
  have hl : ∀ v : Space, HasDerivAt (fun s : ℝ => G (s • v)) (fderiv ℝ G 0 v) 0 := fun v => by
    have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const v)
      (by simp)
    simpa [Function.comp_def] using this
  have e1 : fderiv ℝ G 0 (EuclideanSpace.single 1 1) = deriv C t₀ := by
    refine (hl _).unique ?_
    have := (h1.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add t₀) (by simp)
    simpa [G, C, x, chartWindow, Function.comp_def] using this
  have e0 : fderiv ℝ G 0 (EuclideanSpace.single 0 1) = W t₀ := by
    refine (hl _).unique ?_
    simpa [G, chartWindow] using ((hasDerivAt_id' (0 : ℝ)).smul_const (W t₀)).const_add (C t₀)
  have e2 : fderiv ℝ G 0 (EuclideanSpace.single 2 1) = V t₀ := by
    refine (hl _).unique ?_
    simpa [G, chartWindow] using ((hasDerivAt_id' (0 : ℝ)).smul_const (V t₀)).const_add (C t₀)
  have hli : LinearIndependent ℝ ![deriv C t₀, V t₀, W t₀] := by
    have hv := mfderiv_extChartAt_curveVelocity (x := x)
      (hu.contMDiff_curve.mdifferentiableAt (x := t₀) (by simp)) hx
    set w : Fin 3 → TangentSpace I (β t₀).proj :=
      ![curveVelocity I (fun s => (β s).proj) t₀, (β t₀).2, (u t₀).2] with hw
    have h4 := (linearIndependent_extChartAt_iff (x := x) hx w).2 hu.independent
    have e : ![deriv C t₀, V t₀, W t₀] =
        fun k => mfderiv I 𝓘(ℝ, E) (extChartAt I x) (β t₀).proj (w k) := by
      funext k
      fin_cases k
      · exact hv.symm
      · rfl
      · exact mfderiv_extChartAt_congr (hu.proj t₀) _
    rw [e]; exact h4
  have hrange : ∀ y, ∃ v, fderiv ℝ G 0 v = y := by
    have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [hE])
    intro y
    have hy : y ∈ Submodule.span ℝ (Set.range ![deriv C t₀, V t₀, W t₀]) :=
      hsp ▸ Submodule.mem_top
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
    refine ⟨g 0 • EuclideanSpace.single 1 1 + g 1 • EuclideanSpace.single 2 1 +
      g 2 • EuclideanSpace.single 0 1, ?_⟩
    simp [map_add, map_smul, e0, e1, e2, Fin.sum_univ_three]
  have hd3 : finrank ℝ Space = finrank ℝ E := by rw [hE, finrank_euclideanSpace_fin]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ G 0).toLinearMap) hd3).2 hrange, hrange⟩

/-- About an interior point the chart window is, on a cube, a local diffeomorphism into the
interior of the chart, and is injective. -/
lemma exists_cube_chartWindow (hE : finrank ℝ E = 3) {t₀ : ℝ} (hu : IsWindowFrame β u t₀)
    (hint : I.IsInteriorPoint ((β t₀).proj)) :
    ∃ ε > 0, InjOn (chartWindow β u t₀) {p | ∀ k, |p k| < ε} ∧
      ∀ p : Space, (∀ k, |p k| < ε) →
        (β (t₀ + p 1)).proj ∈ (extChartAt I ((β t₀).proj)).source ∧
        chartWindow β u t₀ p ∈ interior (extChartAt I ((β t₀).proj)).target ∧
        Bijective (fderiv ℝ (chartWindow β u t₀) p) := by
  set x := (β t₀).proj
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  set G : Space → E := chartWindow β u t₀
  have hsrc0 : (β (t₀ + (0 : Space) 1)).proj ∈ (extChartAt I x).source := by simp [x]
  have hG : ContDiffAt ℝ ∞ G 0 := contDiffAt_chartWindow hu hsrc0
  have hin0 : G 0 ∈ interior (extChartAt I x).target := by
    rw [show G 0 = extChartAt I x x by simp [G, chartWindow, x]]
    exact (chartAt H x).mem_interior_extend_target
      ((chartAt H x).map_source (mem_chart_source H x)) ((isInteriorPoint_iff_extChartAt hx).1 hint)
  obtain ⟨U₀, hU₀, hinj₀⟩ := exists_injOn_of_bijective_fderiv hG
    (bijective_fderiv_chartWindow hE hu)
  have hnear : ∀ᶠ p in 𝓝 (0 : Space), p ∈ U₀ ∧ (β (t₀ + p 1)).proj ∈ (extChartAt I x).source ∧
      G p ∈ interior (extChartAt I x).target ∧ Bijective (fderiv ℝ G p) := by
    have hcur : ContinuousAt (fun p : Space => (β (t₀ + p 1)).proj) 0 :=
      (hu.contMDiff_curve.continuous.comp (continuous_const.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).continuousAt
    have hopen : IsOpen {T : Space →L[ℝ] E | Bijective T} := by
      convert ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := Space) (F := E) using 1
      ext T
      refine ⟨fun hT => ⟨(LinearEquiv.ofBijective T.toLinearMap hT).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun _ => rfl⟩, ?_⟩
      rintro ⟨T, rfl⟩
      exact T.bijective
    filter_upwards [hU₀, hcur.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hsrc0),
      hG.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hin0),
      (hG.fderiv_right (m := ∞) le_rfl).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (bijective_fderiv_chartWindow hE hu))] with p a b c d using ⟨a, b, c, d⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hcube : ∀ p : Space, (∀ k, |p k| < ε / 2) → p ∈ U₀ ∧
      (β (t₀ + p 1)).proj ∈ (extChartAt I x).source ∧
      G p ∈ interior (extChartAt I x).target ∧ Bijective (fderiv ℝ G p) := fun p hp => by
    refine hball ?_
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' hε]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), hp 0, hp 1, hp 2]
  exact ⟨ε / 2, half_pos hε, fun p hp q hq h => hinj₀ (hcube p hp).1 (hcube q hq).1 h,
    fun p hp => (hcube p hp).2⟩

/-- **Windows on bands.** About an interior point a positive window inside a given open set and off
a given closed set follows the curve, carries the framing to the third axis and the second field
to the first axis up to a sign, and meets the nearby curve only in its axis. -/
theorem exists_bandWindow (o : ManifoldOrientation I M) (hE : finrank ℝ E = 3) {t₀ : ℝ}
    (hu : IsWindowFrame β u t₀) (hint : I.IsInteriorPoint (β t₀).proj) :
    ∃ r > 0, r ≤ 1 / 4 ∧ ∀ O far : Set M, IsOpen O → IsClosed far → (β t₀).proj ∈ O →
      (β t₀).proj ∉ far → ∃ (ν δ : ℝ) (φ : Space → M), (ν = 1 ∨ ν = -1) ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧
        δ ≤ r ∧ IsPositiveEmbedding o φ ∧ range φ ⊆ O ∧
        (∀ σ, |σ| ≤ 1 → ∀ (a b : ℝ) (φ' : ℝ),
          δ * Real.cos φ' = δ * b → δ * Real.sin φ' = δ * ν * a →
          scaledPoint δ (β (t₀ + δ * σ)) (u (t₀ + δ * σ)) φ' =
            framed I φ (axis σ, !₂[a, 0, b])) ∧
        Disjoint (φ '' modelBox) far ∧
        ∀ s, |s| < r → (β (t₀ + s)).proj ∈ φ '' modelBox → |s| < δ := by
  classical
  obtain ⟨ε, hε, hinj, hcube⟩ := exists_cube_chartWindow hE hu hint
  set x := (β t₀).proj
  set C : ℝ → E := fun t => extChartAt I x ((β t).proj) with hC
  set V : ℝ → E := fun t => (tangentCoord I x (β t)).2 with hV
  set W : ℝ → E := fun t => (tangentCoord I x (u t)).2 with hW
  set G : Space → E := chartWindow β u t₀ with hG
  set F : Space → M := (extChartAt I x).symm ∘ G with hF
  have hGs : ∀ p : Space, (∀ k, |p k| < ε) → ContDiffAt ℝ ∞ G p := fun p hp =>
    contDiffAt_chartWindow hu (hcube p hp).1
  have hFinj : InjOn F {p | ∀ k, |p k| < ε} := fun p hp q hq h =>
    hinj hp hq ((extChartAt I x).symm.injOn
      (interior_subset (hcube p hp).2.1) (interior_subset (hcube q hq).2.1) h)
  obtain ⟨ν, hν, hpos⟩ := exists_sign_isPositiveEmbedding o (F := F) hε
    (fun p hp => (contMDiffAt_symm_comp (hGs p hp) (hcube p hp).2.1).contMDiffWithinAt) hFinj
    fun p hp => bijective_mfderiv_symm_comp (hGs p hp) (hcube p hp).2.1 (hcube p hp).2.2
  have hν2 : ν * ν = 1 := by rcases hν with h | h <;> simp [h]
  have hνabs : |ν| = 1 := by rcases hν with h | h <;> simp [h]
  have h0 : ∀ k, |(0 : Space) k| < ε := fun k => by simpa using hε
  have hF0 : F 0 = x := by simp [F, G, chartWindow, x]
  set r := min ε (1 / 4)
  have hr : 0 < r := lt_min hε (by norm_num)
  refine ⟨r, hr, min_le_right _ _, fun O far hO hfar hxO hxfar => ?_⟩
  obtain ⟨η, hη, hηfar⟩ := Metric.eventually_nhds_iff.1
    (((contMDiffAt_symm_comp (hGs 0 h0) (hcube 0 h0).2.1).continuousAt).preimage_mem_nhds
      ((hO.inter hfar.isOpen_compl).mem_nhds
        (show F 0 ∈ O ∩ farᶜ by rw [hF0]; exact ⟨hxO, hxfar⟩)))
  set δ := min (r / 3) (min (η / 6) (1 / 8))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδr : 3 * δ ≤ r := by linarith [min_le_left (r / 3) (min (η / 6) (1 / 8))]
  have hδη : 6 * δ ≤ η := by
    linarith [(min_le_right (r / 3) (min (η / 6) (1 / 8))).trans (min_le_left _ _)]
  have hδ8 : δ ≤ 1 / 8 :=
    (min_le_right (r / 3) (min (η / 6) (1 / 8))).trans (min_le_right _ _)
  have hδε : 3 * δ ≤ ε := hδr.trans (min_le_left _ _)
  set B : Space → Space := fun p => boxMap δ (ν * δ) (flipOuter ν hν2 p) with hB
  set φ : Space → M := (extChartAt I x).symm ∘ (G ∘ B) with hφdef
  have hpre := hpos δ δ hδ hδ hδε hδε
  have hφ : IsPositiveEmbedding o φ := (isPositiveEmbedding_flipOuter ν hν2).comp hpre.2.1
    hpre.1.injective hpre.isOrientationPreserving
  have hBabs : ∀ p : Space, ∀ k, |B p k| < 3 * δ := fun p k => by
    have hν0 : ν * δ ≠ 0 := by rcases hν with h | h <;> simp [h, hδ.ne']
    obtain ⟨a, b, c⟩ := abs_boxMap_lt hδ.ne' hν0 (flipOuter ν hν2 p)
    rw [abs_of_pos hδ] at a b
    rw [abs_mul, hνabs, one_mul, abs_of_pos hδ] at c
    fin_cases k
    exacts [a, b, c]
  have hBcube : ∀ p : Space, ∀ k, |B p k| < ε := fun p k => (hBabs p k).trans_le hδε
  have hline : ∀ σ, |σ| ≤ 1 → ∀ a c : ℝ, |a| ≤ 1 → |c| ≤ 1 →
      B !₂[a, σ, c] = !₂[δ * ν * a, δ * σ, δ * c] := fun σ hσ a c ha hc => by
    have sq : ∀ {y : ℝ}, |y| ≤ 1 → Torus.squash y = y := fun h => Torus.squash_eq_self h
    have hνa : |ν * a| ≤ 1 := by rwa [abs_mul, hνabs, one_mul]
    have hνc : |ν * c| ≤ 1 := by rwa [abs_mul, hνabs, one_mul]
    ext k
    fin_cases k <;> simp [B, boxMap, flipOuter_apply, sq hνa, sq hσ, sq hνc]
    · ring
    · linear_combination (δ * c) * hν2
  have hsrcδ : ∀ σ, |σ| ≤ 1 → (β (t₀ + δ * σ)).proj ∈ (extChartAt I x).source := fun σ hσ => by
    have h := (hcube _ (hBcube !₂[0, σ, 0])).1
    rw [hline σ hσ 0 0 (by simp) (by simp)] at h
    simpa using h
  -- framed points of the window, read in the chart
  have hframed : ∀ σ, |σ| ≤ 1 → ∀ a c : ℝ,
      tangentCoord I x (framed I φ (axis σ, !₂[a, 0, c])) =
        (C (t₀ + δ * σ),
          (δ * c) • V (t₀ + δ * σ) + (δ * ν * a) • W (t₀ + δ * σ)) := by
    intro σ hσ a c
    have haxis : axis σ = !₂[0, σ, 0] := by ext k; fin_cases k <;> simp [LineKink.axis]
    have hBax : B (axis σ) = !₂[0, δ * σ, 0] := by
      rw [haxis, hline σ hσ 0 0 (by simp) (by simp)]; simp
    have hf : ContDiffAt ℝ ∞ (G ∘ B) (axis σ) :=
      (hGs _ (hBcube _)).comp _
        ((contDiff_boxMap _ _).comp (flipOuter ν hν2).contDiff).contDiffAt
    rw [show framed I φ (axis σ, !₂[a, 0, c]) = tangentMap 𝓘(ℝ, Space) I
        ((extChartAt I x).symm ∘ (G ∘ B)) ⟨axis σ, !₂[a, 0, c]⟩ from rfl,
      tangentCoord_tangentMap_symm_comp hf (hcube _ (hBcube _)).2.1]
    refine Prod.ext (by simp [G, chartWindow, C, x, hBax]) ?_
    have h1 := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).smul_const (!₂[a, 0, c] : Space)).const_add (axis σ)) (by simp)
    rw [one_smul] at h1
    refine h1.unique ?_
    have h2 : HasDerivAt (fun s : ℝ => C (t₀ + δ * σ) +
        s • ((δ * c) • V (t₀ + δ * σ) + (δ * ν * a) • W (t₀ + δ * σ)))
        ((δ * c) • V (t₀ + δ * σ) + (δ * ν * a) • W (t₀ + δ * σ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
        ((δ * c) • V (t₀ + δ * σ) + (δ * ν * a) • W (t₀ + δ * σ))).const_add (C (t₀ + δ * σ))
    refine h2.congr_of_eventuallyEq ?_
    have hsmall : ∀ᶠ s : ℝ in 𝓝 0, |s * a| < 1 ∧ |s * c| < 1 :=
      (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => |s * a|)).eventually_lt_const
        (by simp) |>.and
      ((Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => |s * c|)).eventually_lt_const
        (by simp))
    filter_upwards [hsmall] with s hs
    have e : axis σ + s • (!₂[a, 0, c] : Space) = !₂[s * a, σ, s * c] := by
      rw [haxis]; ext k; fin_cases k <;> simp
    simp only [Function.comp_apply, e, hline σ hσ _ _ hs.1.le hs.2.le, G, chartWindow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    module
  have heq : ∀ σ, |σ| ≤ 1 → ∀ (a b : ℝ) (φ' : ℝ),
      δ * Real.cos φ' = δ * b → δ * Real.sin φ' = δ * ν * a →
      scaledPoint δ (β (t₀ + δ * σ)) (u (t₀ + δ * σ)) φ' =
        framed I φ (axis σ, !₂[a, 0, b]) := by
    intro σ hσ a b φ' e1 e2
    have hs := hsrcδ σ hσ
    have hc : tangentCoord I x (framed I φ (axis σ, !₂[a, 0, b])) =
        tangentCoord I x (scaledPoint δ (β (t₀ + δ * σ)) (u (t₀ + δ * σ)) φ') := by
      rw [hframed σ hσ a b, tangentCoord_scaled hu.proj, e1, e2]
    have hps : (framed I φ (axis σ, !₂[a, 0, b])).proj ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target (interior_subset (hcube _ (hBcube _)).2.1)
    rw [← tangentPoint_tangentCoord hps, hc]
    exact (tangentPoint_tangentCoord (p := scaledPoint δ (β (t₀ + δ * σ))
      (u (t₀ + δ * σ)) φ') hs).symm
  have hnear : ∀ p, φ p ∈ O ∩ farᶜ := fun p => by
    refine hηfar ?_
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' hη]
    simp only [Real.norm_eq_abs]
    nlinarith [hBabs p 0, hBabs p 1, hBabs p 2, abs_nonneg (B p 0), abs_nonneg (B p 1),
      abs_nonneg (B p 2)]
  refine ⟨ν, δ, φ, hν, hδ, hδ8, by linarith, hφ, range_subset_iff.2 fun p => (hnear p).1, heq,
    disjoint_left.2 fun y hy => ?_, fun s hs ⟨p, hp, hpe⟩ => ?_⟩
  · obtain ⟨p, -, rfl⟩ := hy
    exact (hnear p).2
  have hbax : ∀ l, |axis s l| < ε := fun l => by
    have := hs.trans_le (min_le_left ε (1 / 4))
    fin_cases l <;> simp [LineKink.axis, hε, this]
  have hFb : F (axis s) = (β (t₀ + s)).proj := by
    have hsrc := (hcube _ hbax).1
    simp [LineKink.axis] at hsrc
    simp [F, G, chartWindow, x, LineKink.axis, hsrc]
  have hBb : B p = axis s := hFinj (hBcube p) hbax (by rw [hFb, ← hpe]; rfl)
  have hq : ∀ k, |flipOuter ν hν2 p k| < 1 := fun k => by
    fin_cases k <;> simp [flipOuter_apply, abs_mul, hνabs, hp _]
  have h1 := congrArg (fun q : Space => q 1) hBb
  simp only [hB, boxMap_of_mem hq] at h1
  simp [LineKink.axis] at h1
  rw [← h1, abs_mul, abs_of_pos hδ]
  nlinarith [hq 1]

end Canon.Skein
