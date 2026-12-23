import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Clearance
import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Coordinates
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap

/-!
# Straightening an arc at one of its ends

An isotopy makes an arc straight, horizontal and vertically framed near one of its ends, and can
move that end to any height, as long as no other end of the edge lies at a height between.

## Main definitions

* `Canon.Skein.IsStraightEnd`

## Main results

* `Canon.Skein.exists_isStraightEnd`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- Near its end the arc leaves the edge of the chart straight at the position `a` and the height
`h`, with a vertical vector of length `k`. -/
def IsStraightEnd (ψ : EuclideanHalfSpace 2 → F) {m : ℕ} (arc : Fin m → ℝ → FramedPoint F)
    (i : Fin m) (b : Bool) (a h k : ℝ) : Prop :=
  ∃ η ∈ Ioc (0 : ℝ) 1, ∃ κ > 0, ∀ t ∈ Icc (0 : ℝ) 1, endParam b t ≤ η →
    arc i t = halfChartFrame ψ !₂[κ * endParam b t, a] h (0, k)

/-- A smooth step from zero to one. -/
def endStep (η u : ℝ) : ℝ := Real.smoothTransition (2 * u / η - 1)

lemma endStep_eq_zero {η u : ℝ} (hη : 0 < η) (hu : u ≤ η / 2) : endStep η u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hη]; linarith)

lemma endStep_eq_one {η u : ℝ} (hη : 0 < η) (hu : η ≤ u) : endStep η u = 1 :=
  Real.smoothTransition.one_of_one_le
    (by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith)

lemma endStep_mem (η u : ℝ) : endStep η u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma contDiff_endStep (η : ℝ) : ContDiff ℝ ∞ (endStep η) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const η).sub contDiff_const)

lemma deriv_endStep_nonneg {η : ℝ} (hη : 0 < η) (u : ℝ) : 0 ≤ deriv (endStep η) u :=
  Monotone.deriv_nonneg fun x y h => Real.smoothTransition.monotone (by gcongr)

/-- The weight of the original data at the stage `σ`. -/
def stageWeight (η σ u : ℝ) : ℝ := 1 - σ * (1 - endStep η u)

lemma stageWeight_mem {η σ u : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    stageWeight η σ u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := endStep_mem η u
  obtain ⟨h3, h4⟩ := hσ
  constructor <;> simp only [stageWeight] <;> nlinarith

lemma hasDerivAt_stageWeight (η σ u : ℝ) :
    HasDerivAt (stageWeight η σ) (σ * deriv (endStep η) u) u := by
  have := ((((contDiff_endStep η).differentiable (by simp) u).hasDerivAt.const_sub 1).const_mul
    σ).const_sub 1
  simp only [mul_neg, neg_neg] at this
  exact this

lemma stageWeight_eq_one {η σ u : ℝ} (hη : 0 < η) (hu : η ≤ u) : stageWeight η σ u = 1 := by
  simp [stageWeight, endStep_eq_one hη hu]

lemma stageWeight_eq_zero {η u : ℝ} (hη : 0 < η) (hu : u ≤ η / 2) : stageWeight η 1 u = 0 := by
  simp [stageWeight, endStep_eq_zero hη hu]

@[simp] lemma stageWeight_zero (η u : ℝ) : stageWeight η 0 u = 1 := by simp [stageWeight]

/-- The blend of two points by a weight. -/
def blend {V : Type*} [AddCommGroup V] [Module ℝ V] (L P : V) (φ : ℝ) : V := L + φ • (P - L)

/-- An end near which nothing else of the tangle lies between two heights: a neighbourhood of the
segment between the two heights. -/
lemma exists_clear_segment [T2Space F] (T : Tangle F) (i : Fin T.numArcs) (b : Bool) {a h h' δ : ℝ}
    (hδ : 0 < δ) (hψ : IsPositiveHalfPlaneChart o ψ)
    (hgap : ∀ r, r ≠ (i, b) → SameBoundaryEdge (ψ (planeCoords 0 a)) (T.endPoint r).proj.1 →
      (T.endPoint r).height ∉ uIcc h h') :
    ∃ ε > 0, ∀ (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ), dist v !₂[0, a] < ε →
      z ∈ Ioo (min h h' - ε) (max h h' + ε) →
      (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, (j = i → δ ≤ endParam b u) →
        (ψ (planeCoords (v 0) (v 1)), z) ≠ (T.arc j u).proj) ∧
      ∀ j u, (ψ (planeCoords (v 0) (v 1)), z) ≠ (T.loop j u).proj := by
  obtain ⟨ε, hε, hclear⟩ := exists_clearance T hψ
    (J := fun j => {u | j = i → δ ≤ endParam b u})
    (fun j => by
      by_cases hj : j = i
      · simp only [hj, forall_true_left]
        exact isClosed_le continuous_const (continuous_endParam b)
      · simp [hj])
    (C := {(!₂[0, a] : EuclideanSpace ℝ (Fin 2))} ×ˢ uIcc h h')
    (isCompact_singleton.prod isCompact_uIcc) (fun x hx => by rw [hx.1]; simp)
    (fun r hr x hx e => by
      obtain ⟨v, z⟩ := x
      obtain ⟨rfl, hz⟩ : v = !₂[0, a] ∧ z ∈ uIcc h h' := hx
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
      by_cases hrb : r = (i, b)
      · subst hrb
        have := hr rfl
        rw [endParam_endTime] at this
        linarith
      · refine hgap r hrb ?_ ?_
        · rw [e]
          exact mem_connectedComponentIn (hψ.isBoundaryPoint (planeCoords_zero le_rfl))
        · show (T.endPoint r).proj.2 ∈ _
          rw [e]
          exact hz)
  refine ⟨ε, hε, fun v z hv hz => hclear v z ?_⟩
  obtain ⟨z₀, hz₀, hd⟩ : ∃ z₀ ∈ uIcc h h', dist z z₀ < ε := by
    rcases le_total z (min h h') with h1 | h1
    · refine ⟨min h h', ⟨le_rfl, min_le_max⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hz.1]
    · rcases le_total z (max h h') with h2 | h2
      · exact ⟨z, ⟨h1, h2⟩, by rwa [dist_self]⟩
      · refine ⟨max h h', ⟨min_le_max, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hz.2]
  exact ⟨(!₂[0, a], z₀), ⟨rfl, hz₀⟩, hv, hd⟩

/-- An isotopy straightens an arc at an end and can move the end vertically past no other one; it
changes the arc only at times near the end. -/
theorem exists_isStraightEnd [T2Space F] (hψ : IsPositiveHalfPlaneChart o ψ) (T : Tangle F)
    (i : Fin T.numArcs) (b : Bool) {a h h' k η₀ : ℝ}
    (ha : (T.endPoint (i, b)).proj = (ψ (planeCoords 0 a), h)) (hh' : h' ∈ Ioo (0 : ℝ) 1)
    (hk : 0 < k) (hη₀ : 0 < η₀)
    (hgap : ∀ r, r ≠ (i, b) → SameBoundaryEdge (ψ (planeCoords 0 a)) (T.endPoint r).proj.1 →
      (T.endPoint r).height ∉ uIcc h h') :
    ∃ (arc' : Fin T.numArcs → ℝ → FramedPoint F) (hb : IsTangleBand T.loop arc'),
      (∀ σ : T.End → ℤˣ, StatedTangle.IsIsotopic (⟨T, σ⟩ : StatedTangle F)
        ⟨⟨T.numLoops, T.numArcs, T.loop, arc', hb⟩, σ⟩) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (j = i → η₀ ≤ endParam b t) → arc' j t = T.arc j t) ∧
      IsStraightEnd ψ arc' i b a h' k := by
  obtain ⟨δ, hδ, Q, Z, W, hQ, hZ, hW, hframe, hQ0, hZ0, hW0, hW20, hX0⟩ :=
    exists_endCoordinates hψ T (i, b) (congrArg Prod.fst ha)
  have hZh : Z 0 = h := hZ0.trans (congrArg Prod.snd ha)
  set X := fun u => Q u 0
  have hX : ContDiffOn ℝ ∞ X (Icc 0 δ) := (contDiff_piLp_apply 2).comp_contDiffOn hQ
  set X' := derivWithin X (Icc 0 δ)
  set Z' := derivWithin Z (Icc 0 δ)
  set c := X' 0 / 2 with hcdef
  have hc : 0 < c := half_pos hX0
  have hX'c : ContinuousOn X' (Icc 0 δ) := hX.continuousOn_derivWithin (uniqueDiffOn_Icc hδ.1)
    (by simp)
  have hZ'c : ContinuousOn Z' (Icc 0 δ) := hZ.continuousOn_derivWithin (uniqueDiffOn_Icc hδ.1)
    (by simp)
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
  have hZI : Z 0 ∈ Ioo (0 : ℝ) 1 := hZ0 ▸ T.isTangleBand.arc_height i _ (endTime_mem b)
  have hX00 : X 0 = 0 := by simp [X, hQ0]
  -- a time up to which the coordinates leave the edge with speed more than `c`
  have hev : ∀ᶠ u in 𝓝[Icc 0 δ] 0, c < X' u ∧ 0 < (W u).2 ∧
      0 < X' u * (W u).2 - Z' u * (W u).1 0 ∧ Z u ∈ Ioo (0 : ℝ) 1 := by
    have hWc := hW.continuousOn 0 h0
    have h4 : ContinuousWithinAt (fun u => X' u * (W u).2 - Z' u * (W u).1 0) (Icc 0 δ) 0 :=
      ((hX'c 0 h0).mul hWc.snd).sub ((hZ'c 0 h0).mul
        ((PiLp.continuous_apply 2 _ 0).continuousAt.comp_continuousWithinAt hWc.fst))
    exact ((hX'c 0 h0).eventually_const_lt (show c < X' 0 by linarith)).and
      ((hWc.snd.eventually_const_lt hW20).and ((h4.eventually_const_lt (by
        simp only [hW0, PiLp.zero_apply, mul_zero, sub_zero]
        exact mul_pos hX0 hW20)).and
        ((hZ.continuousOn 0 h0).eventually_mem (isOpen_Ioo.mem_nhds hZI))))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set δ₁ := min δ r
  have hδ₁ : 0 < δ₁ := lt_min hδ.1 hr
  have hgood : ∀ u ∈ Ico 0 δ₁, c < X' u ∧ 0 < (W u).2 ∧
      0 < X' u * (W u).2 - Z' u * (W u).1 0 ∧ Z u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    hr' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans_le (min_le_right _ _))
      ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
  have hsub : Ico 0 δ₁ ⊆ Icc 0 δ := fun u hu => ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
  -- the shorter time in which the change takes place
  obtain ⟨ε, hε, hclear⟩ := exists_clear_segment T i b hδ₁ hψ hgap
  have hev₂ : ∀ᶠ u in 𝓝[Icc 0 δ] 0, Q u ∈ Metric.ball (!₂[0, a] : EuclideanSpace ℝ (Fin 2)) ε ∧
      Z u ∈ Ioo (min h h' - ε) (max h h' + ε) :=
    ((hQ.continuousOn 0 h0).eventually_mem
      (Metric.isOpen_ball.mem_nhds (hQ0 ▸ Metric.mem_ball_self hε))).and
      ((hZ.continuousOn 0 h0).eventually_mem (isOpen_Ioo.mem_nhds (by
        rw [hZh]
        constructor <;> linarith [min_le_left h h', le_max_left h h'])))
  obtain ⟨r₂, hr₂, hnear⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev₂)
  set η := min (min η₀ (δ₁ / 2)) (min r₂ (ε / c)) with hηdef
  have hη : 0 < η := lt_min (lt_min hη₀ (half_pos hδ₁)) (lt_min hr₂ (div_pos hε hc))
  have hηδ : η < δ₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)
  -- the family
  let σ₁ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s)
  let σ₂ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  have hσ₁ : ∀ s, σ₁ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ₂ : ∀ s, σ₂ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let φ₁ : ℝ → ℝ → ℝ := fun s => stageWeight η (σ₁ s)
  let φ₂ : ℝ → ℝ → ℝ := fun s => stageWeight (η / 2) (σ₂ s)
  have hφ₁ : ∀ s u, φ₁ s u ∈ Icc (0 : ℝ) 1 := fun s u => stageWeight_mem (hσ₁ s)
  have hφ₂ : ∀ s u, φ₂ s u ∈ Icc (0 : ℝ) 1 := fun s u => stageWeight_mem (hσ₂ s)
  let L : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => !₂[c * u, a]
  let q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    blend (L (endParam b p.2)) (Q (endParam b p.2)) (φ₂ p.1 (endParam b p.2))
  let z : ℝ × ℝ → ℝ := fun p => blend h' (Z (endParam b p.2)) (φ₂ p.1 (endParam b p.2))
  let w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun p =>
    blend ((0 : EuclideanSpace ℝ (Fin 2)), k) (W (endParam b p.2)) (φ₁ p.1 (endParam b p.2))
  have hzone : ∀ t ∈ endZone b δ₁, endParam b t ∈ Ico 0 δ₁ := fun t ht =>
    ⟨endParam_nonneg ht.1, ht.2⟩
  have harc : ∀ t ∈ endZone b δ₁, halfChartFrame ψ (Q (endParam b t)) (Z (endParam b t))
      (W (endParam b t)) = T.arc i t := fun t ht => by
    have e := (hframe _ (hsub (hzone t ht))).2
    rwa [endParam_endParam] at e
  have hone : ∀ s t, η ≤ endParam b t → q (s, t) = Q (endParam b t) ∧
      z (s, t) = Z (endParam b t) ∧ w (s, t) = W (endParam b t) := fun s t ht => by
    simp [q, z, w, φ₁, φ₂, blend, stageWeight_eq_one hη ht,
      stageWeight_eq_one (half_pos hη) (by linarith : η / 2 ≤ endParam b t)]
  -- derivatives of the first coordinate and of the height at a stage
  have hcover : ∀ u ∈ Ico 0 δ₁, c * u ≤ X u := by
    intro u hu
    have hmono : MonotoneOn (fun u => X u - c * u) (Ico 0 δ₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) (f' := fun u => X' u - c * 1)
        ((hX.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id))
        (fun x hx => ?_) fun x hx => ?_
      · exact (((hX.differentiableOn (by simp) x (hsub (interior_subset hx))).hasDerivWithinAt).mono
          (interior_subset.trans hsub)).sub ((hasDerivWithinAt_id _ _).const_mul c)
      · linarith [(hgood x (interior_subset hx)).1]
    have := hmono ⟨le_rfl, hδ₁⟩ hu hu.1
    simp only [hX00, mul_zero, sub_zero] at this
    linarith
  let Xs : ℝ → ℝ → ℝ := fun s u => c * u + φ₂ s u * (X u - c * u)
  let Zs : ℝ → ℝ → ℝ := fun s u => h' + φ₂ s u * (Z u - h')
  let Xs' : ℝ → ℝ → ℝ := fun s u =>
    c + (σ₂ s * deriv (endStep (η / 2)) u * (X u - c * u) + φ₂ s u * (X' u - c))
  let Zs' : ℝ → ℝ → ℝ := fun s u =>
    σ₂ s * deriv (endStep (η / 2)) u * (Z u - h') + φ₂ s u * Z' u
  have hq0 : ∀ s t, q (s, t) 0 = Xs s (endParam b t) := fun s t => by
    simp [q, Xs, L, X, blend]
  have hXs : ∀ s, ∀ u ∈ Ico 0 δ₁, HasDerivWithinAt (Xs s) (Xs' s u) (Icc 0 δ) u := fun s u hu => by
    have h1 := (hX.differentiableOn (by simp) u (hsub hu)).hasDerivWithinAt
    have h2 := (hasDerivWithinAt_id u (Icc 0 δ)).const_mul c
    simp only [mul_one] at h2
    exact h2.add ((hasDerivAt_stageWeight (η / 2) (σ₂ s) u).hasDerivWithinAt.mul (h1.sub h2))
  have hZs : ∀ s, ∀ u ∈ Ico 0 δ₁, HasDerivWithinAt (Zs s) (Zs' s u) (Icc 0 δ) u := fun s u hu =>
    ((hasDerivAt_stageWeight (η / 2) (σ₂ s) u).hasDerivWithinAt.mul
      ((hZ.differentiableOn (by simp) u (hsub hu)).hasDerivWithinAt.sub_const h')).const_add h'
  have hXs' : ∀ s, ∀ u ∈ Ico 0 δ₁, 0 < Xs' s u := fun s u hu => by
    have h1 : 0 ≤ σ₂ s * deriv (endStep (η / 2)) u * (X u - c * u) :=
      mul_nonneg (mul_nonneg (hσ₂ s).1 (deriv_endStep_nonneg (half_pos hη) u))
        (sub_nonneg.2 (hcover u hu))
    have h2 := mul_nonneg (hφ₂ s u).1 (sub_nonneg.2 (hgood u hu).1.le)
    simp only [Xs']
    linarith
  have hmem : ∀ t ∈ endZone b δ₁, MapsTo (endParam b) (endZone b δ₁) (Icc 0 δ) ∧
      UniqueDiffWithinAt ℝ (endZone b δ₁) t := fun t ht =>
    ⟨fun v hv => hsub (hzone v hv), (uniqueDiffOn_Icc zero_lt_one t ht.1).mono_nhds
      (le_inf inf_le_left (le_principal_iff.2 (endZone_mem_nhdsWithin ht.2)))⟩
  have hdq : ∀ s, ∀ t ∈ endZone b δ₁, derivWithin (fun v => q (s, v) 0) (endZone b δ₁) t =
      Xs' s (endParam b t) * cond b (-1) 1 := fun s t ht => by
    refine ((hXs s _ (hzone t ht)).comp t (hasDerivAt_endParam b t).hasDerivWithinAt
      (hmem t ht).1 |>.congr (fun v _ => hq0 s v) (hq0 s t)).derivWithin (hmem t ht).2
  have hdz : ∀ s, ∀ t ∈ endZone b δ₁, derivWithin (fun v => z (s, v)) (endZone b δ₁) t =
      Zs' s (endParam b t) * cond b (-1) 1 := fun s t ht =>
    ((hZs s _ (hzone t ht)).comp t (hasDerivAt_endParam b t).hasDerivWithinAt
      (hmem t ht).1).derivWithin (hmem t ht).2
  have hsmooth : MapsTo (fun p : ℝ × ℝ => endParam b p.2) (univ ×ˢ endZone b δ₁) (Icc 0 δ) :=
    fun p hp => hsub (hzone p.2 hp.2)
  have hep : ContDiff ℝ ∞ fun p : ℝ × ℝ => endParam b p.2 := by
    cases b <;> unfold endParam <;> simp only [cond_false, cond_true] <;> fun_prop
  have hφs₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ₁ p.1 (endParam b p.2) :=
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      (contDiff_const.sub ((contDiff_endStep η).comp hep)))
  have hφs₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ₂ p.1 (endParam b p.2) :=
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
      (contDiff_const.sub ((contDiff_endStep (η / 2)).comp hep)))
  have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L (endParam b p.2) := by
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    · simpa [L] using contDiff_const.mul hep
    · simpa [L] using contDiff_const
  -- the data keep clear of the rest
  have hball : ∀ s, ∀ t ∈ endZone b δ₁, endParam b t < η →
      dist (q (s, t)) !₂[0, a] < ε ∧ z (s, t) ∈ Ioo (min h h' - ε) (max h h' + ε) := by
    intro s t ht htη
    obtain ⟨hQb, hZb⟩ := hnear (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (endParam_nonneg ht.1)]
      exact htη.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (hsub (hzone t ht))
    refine ⟨(convex_ball _ ε).add_smul_sub_mem ?_ hQb (hφ₂ s _),
      (convex_Ioo _ _).add_smul_sub_mem ?_ hZb (hφ₂ s _)⟩
    · rw [Metric.mem_ball, dist_eq_norm, show L (endParam b t) - !₂[0, a] =
        (c * endParam b t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
          ext l; fin_cases l <;> simp [L], norm_smul]
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hc.le (endParam_nonneg ht.1))]
      have := (mul_lt_mul_of_pos_left (htη.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hc)
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    · constructor <;> linarith [min_le_right h h', le_max_right h h']
  have hR : IsEndReshaping T ψ i b η δ₁ q z w := by
    refine ⟨hη, hηδ, (min_le_left _ _).trans hδ.2, ?_, ?_, ?_, fun t ht => ?_,
      fun s t ht htη => ?_, fun s => ?_, fun s t ht htp => ?_, fun s t ht v hv e => ?_,
      fun s t ht => ?_, fun s t ht => ?_, fun s => ?_, fun s t ht htη j u hu hju => ?_,
      fun s t ht htη j u => ?_, fun s r hr hre => ?_⟩
    · exact hL.contDiffOn.add (hφs₂.contDiffOn.smul
        ((hQ.comp hep.contDiffOn hsmooth).sub hL.contDiffOn))
    · exact contDiffOn_const.add (hφs₂.contDiffOn.smul
        ((hZ.comp hep.contDiffOn hsmooth).sub contDiffOn_const))
    · exact contDiffOn_const.add (hφs₁.contDiffOn.smul
        ((hW.comp hep.contDiffOn hsmooth).sub contDiffOn_const))
    · simp only [q, z, w, φ₁, φ₂, σ₁, σ₂, mul_zero, zero_sub, blend,
        Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
        Real.smoothTransition.zero, stageWeight_zero, one_smul, add_sub_cancel]
      exact harc t ht
    · obtain ⟨e1, e2, e3⟩ := hone s t htη
      rw [e1, e2, e3]
      exact harc t ht
    · rw [hq0, endParam_endTime]
      simp [Xs, hX00]
    · rw [hq0]
      have hpos := hcover _ (hzone t ht)
      have := mul_pos hc htp
      have := mul_nonneg (hφ₂ s (endParam b t)).1 (sub_nonneg.2 hpos)
      simp only [Xs]
      linarith
    · have hmono : StrictMonoOn (Xs s) (Ico 0 δ₁) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _) (f' := Xs' s)
          (fun x hx => ((hXs s x hx).continuousWithinAt).mono hsub) (fun x hx =>
            (hXs s x (interior_subset hx)).mono (interior_subset.trans hsub))
          fun x hx => hXs' s x (interior_subset hx)
      have e' : Xs s (endParam b t) = Xs s (endParam b v) := by simpa [hq0] using e
      rw [← endParam_endParam b t, hmono.injOn (hzone t ht) (hzone v hv) e', endParam_endParam]
    · exact (convex_Ioo _ _).add_smul_sub_mem hh' (hgood _ (hzone t ht)).2.2.2 (hφ₂ s _)
    · rw [hdq s t ht, hdz s t ht]
      obtain ⟨-, hw2, hdet, -⟩ := hgood _ (hzone t ht)
      set u := endParam b t
      have hpos := hXs' s u (hzone t ht)
      have key : 0 < Xs' s u * (k + φ₁ s u * ((W u).2 - k)) -
          Zs' s u * (φ₁ s u * (W u).1 0) := by
        by_cases hcase : σ₂ s = 0 ∨ η / 2 ≤ u
        · have hd : σ₂ s * deriv (endStep (η / 2)) u = 0 := by
            rcases hcase with h1 | h1
            · rw [h1, zero_mul]
            · refine mul_eq_zero_of_right _ (IsLocalMax.deriv_eq_zero (.of_forall fun v => ?_))
              rw [endStep_eq_one (half_pos hη) h1]
              exact (endStep_mem _ v).2
          have h2 : φ₂ s u = 1 := by
            rcases hcase with h1 | h1
            · simp [φ₂, h1]
            · exact stageWeight_eq_one (half_pos hη) h1
          have eX : Xs' s u = X' u := by simp [Xs', hd, h2]
          have eZ : Zs' s u = Z' u := by simp [Zs', hd, h2]
          have h3 := mul_pos (lt_trans hc (hgood u (hzone t ht)).1) hk
          rw [eX, eZ]
          have : X' u * (k + φ₁ s u * ((W u).2 - k)) - Z' u * (φ₁ s u * (W u).1 0) =
              (1 - φ₁ s u) * (X' u * k) +
                φ₁ s u * (X' u * (W u).2 - Z' u * (W u).1 0) := by ring
          rw [this]
          rcases eq_or_lt_of_le (hφ₁ s u).1 with h4 | h4
          · rw [← h4]
            linarith
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (by linarith [(hφ₁ s u).2]) h3.le) (mul_pos h4 hdet)
        · push Not at hcase
          have hs : 0 < 2 * s - 1 := by
            by_contra hn
            exact hcase.1 (Real.smoothTransition.zero_of_nonpos (not_lt.1 hn))
          have h1 : φ₁ s u = 0 := by
            simp only [φ₁, σ₁, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s by linarith)]
            exact stageWeight_eq_zero hη hcase.2.le
          simp [h1, mul_pos hpos hk]
      simp only [w, blend, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, PiLp.smul_apply, zero_add, sub_zero, smul_eq_mul]
      cases b <;> simp only [cond_true, cond_false] <;> intro e <;> linarith
    · simp only [w, endParam_endTime, blend, hW0, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_zero, smul_zero, add_zero,
        true_and]
      exact (convex_Ioi (0 : ℝ)).add_smul_sub_mem hk hW20 (hφ₁ s 0)
    · rw [proj_halfChartFrame]
      exact (hclear _ _ (hball s t ht htη).1 (hball s t ht htη).2).1 j u hu hju
    · rw [proj_halfChartFrame]
      exact (hclear _ _ (hball s t ht htη).1 (hball s t ht htη).2).2 j u
    · intro e
      refine hgap r hr ((hψ.sameBoundaryEdge (planeCoords_zero le_rfl)
        (q := halfPlanePoint 0) (by simp [halfPlanePoint])).trans hre) ?_
      rw [← e]
      simp only [z, endParam_endTime, blend, hZh]
      exact (convex_uIcc h h').add_smul_sub_mem right_mem_uIcc left_mem_uIcc (hφ₂ s 0)
  refine ⟨hR.arc 1, hR.isTangleBand hψ 1, fun σ => hR.isIsotopic hψ σ, fun j t ht hj =>
    hR.arc_eq 1 ht fun e => ((min_le_left _ _).trans (min_le_left _ _)).trans (hj e),
    η / 4, ⟨by linarith, by linarith [(min_le_left δ r).trans hδ.2]⟩, c, hc, fun t ht htη => ?_⟩
  rw [hR.arc_pos 1 (by linarith)]
  have e1 : φ₁ 1 (endParam b t) = 0 := by
    simp only [φ₁, σ₁, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num)]
    exact stageWeight_eq_zero hη (by linarith)
  have e2 : φ₂ 1 (endParam b t) = 0 := by
    simp only [φ₂, σ₂, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num)]
    exact stageWeight_eq_zero (half_pos hη) (by linarith)
  simp [q, z, w, L, blend, e1, e2]

end Canon.Skein
