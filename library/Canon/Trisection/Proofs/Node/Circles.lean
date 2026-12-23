/-
The cores and the normal directions of the tubes of a node of a diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Trisection.Proofs.Node.Dynamics

/-!
# The tubes of a node of a diagram field

The core of a tube of a node of a diagram field is a curve of the last colour in the centre of
the tube of the diagram.  Some direction of the disc of the tube leaves the surface there: carried
along the flow to the saddle it leaves the face, to which the flow carries the surface.

## Main results

* `HandleCalculus.fderiv_axis_eq_zero`: a function vanishing on the late orbits of the
  first axis of a box.
* `HandleCalculus.IsDiagramField.exists_normalDirection`: the direction off the surface.
* `HandleCalculus.IsDiagramField.exists_tubeCircles`: the tubes and the curves correspond.
-/

open Set Filter Metric Topology Function
open Canon (IsFlowOf IsFlowCut IsLinearZero differential)
open Canon.FlowHandle (IsFlowBox boxDomain boxFlow boxFlow_apply isOpen_boxDomain)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- A smooth function at the origin which along every orbit of the first axis vanishes at the end
has no rate along that axis at the origin. -/
theorem fderiv_axis_eq_zero {h : ℂ × ℂ → ℝ} (hh : DifferentiableAt ℝ h 0) (h0 : h 0 = 0)
    (hev : ∀ z : ℂ, ‖z‖ < 2 → ∀ᶠ t in atTop, h (Real.exp (-t) • z, 0) = 0) (z : ℂ) :
    fderiv ℝ h 0 (z, 0) = 0 := by
  set a : ℝ := (‖z‖ + 1)⁻¹
  have ha : 0 < a := by positivity
  have hz : ‖a • z‖ < 2 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ (by positivity)]
    linarith [norm_nonneg z]
  have hd : HasDerivAt (fun r : ℝ => h (r • ((a • z, 0) : ℂ × ℂ)))
      (fderiv ℝ h 0 (a • z, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hh.hasFDerivAt
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((a • z, 0) : ℂ × ℂ)) (by simp)
  have hzero : ∀ᶠ r in 𝓝[>] (0 : ℝ), slope (fun r : ℝ => h (r • ((a • z, 0) : ℂ × ℂ))) 0 r = 0 := by
    filter_upwards [(tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually
      (hev _ hz), eventually_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [comp_apply, neg_neg, Real.exp_log hr0] at hr
    rw [slope_def_field, zero_smul, h0, Prod.smul_mk, smul_zero, hr]
    simp
  have h1 : fderiv ℝ h 0 (a • z, 0) = 0 :=
    tendsto_nhds_unique (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ)))
      (tendsto_const_nhds.congr' (hzero.mono fun r hr => hr.symm))
  rw [show ((a • z, 0) : ℂ × ℂ) = a • (z, 0) by simp, map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left ha.ne'

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
  {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}
  {τ : X.carrier → ℝ} {Z : X.carrier → EuclideanSpace ℝ (Fin 4)}
  {χ : ℝ → X.carrier → X.carrier}

namespace IsDiagramField

variable (hZ : IsDiagramField T τ A J V p Z χ) (h : IsDiagramTube T X Φ piece)
  (hJ : IsFaceMap T Φ piece c A U J) (hV : IsFaceField T c A ψ V φ p)
include hZ h hJ hV

/-- Some direction of the disc of a tube about the crossings of the side of a box at a saddle
leaves the surface. -/
theorem exists_normalDirection {S : ℝ × ℂ → X.carrier} (hS : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ S)
    {cb : ℂ × ℂ → X.carrier} (hcb : IsFlowBox χ cb) {l : Fin T.genus} (hl : cb 0 = J (p l))
    (hlev : ∀ q, τ (S q) = 0)
    (hside : ∀ s w, ∃ t, χ t (cb ((Circle.exp s : ℂ), Cerf.squash w)) = S (s, w))
    (hcore : ∀ s, ∃ x ∈ range (T.curve 2 l), Φ (x, 0) = S (s, 0)) :
    ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ s x v, Φ (x, 0) = S (s, 0) →
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) S (s, 0) ((0 : ℝ), ξ) ≠
        mfderiv (𝓡 2) (𝓡 4) (fun y => Φ (y, 0)) x v := by
  obtain ⟨θ, hθ, hθJ, -⟩ := hZ.exists_chart l
  set L := hθ.localInverse
  set η : X.carrier → ℝ := fun x => (L x).2
  have hθ0 : θ (p l, 0) = J (p l) := hθJ.self_of_nhds
  have hLo : IsOpen L.source := hθ.localInverse_open_source
  have hLs : J (p l) ∈ L.source := hθ0 ▸ hθ.localInverse_mem_source
  have hηs : ∀ z ∈ L.source, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ η z := fun z hz =>
    contMDiffAt_snd.comp z (hθ.contmdiffOn_localInverse.contMDiffAt (hLo.mem_nhds hz))
  -- the coordinate across the face vanishes on the face
  have hηJ : ∀ᶠ y in 𝓝 (p l), η (J y) = 0 := by
    filter_upwards [hθJ, ((continuous_id.prodMk continuous_const).tendsto (p l)).eventually
      (hθ.localInverse_eventuallyEq_left :
        ∀ᶠ z in 𝓝 (p l, (0 : ℝ)), L (θ z) = z)] with y hy hy'
    show (L (J y)).2 = 0
    rw [← hy, show L (θ (y, 0)) = (y, 0) from hy']
  -- the coordinate in the box
  set g : ℂ × ℂ → ℝ := η ∘ cb
  have h0d : (0 : ℂ × ℂ) ∈ (boxDomain : Set (ℂ × ℂ)) := by simp [boxDomain]
  have hcb0 := hcb.isLocalDiffeomorphAt 0 h0d
  have hg : ContDiffAt ℝ ∞ g 0 :=
    contMDiffAt_iff_contDiffAt.1 ((hηs _ (hl ▸ hLs)).comp (0 : ℂ × ℂ) hcb0.contMDiffAt)
  have hg0 : g 0 = 0 := by
    show η (cb 0) = 0
    rw [hl]
    exact hηJ.self_of_nhds
  have haxis : ∀ z : ℂ, ‖z‖ < 2 → ∀ᶠ t in atTop, g (Real.exp (-t) • z, 0) = 0 := fun z hz => by
    obtain ⟨a, ha, hev⟩ := hZ.eventually_mem_face hV (hl ▸ Cerf.box_tendsto_center hcb hz)
    filter_upwards [hev, ha.eventually hηJ, eventually_ge_atTop 0] with t ht hat ht0
    have e := hcb.flow_eq (z, 0) ⟨hz, by simp⟩ t ⟨by
      simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg z) (Real.exp_le_one_iff.2 (by linarith))).trans_lt
        hz, by simp⟩
    rw [ht.2, boxFlow_apply, smul_zero] at e
    show η (cb _) = 0
    rw [← e]
    exact hat
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, fderiv ℝ g 0 (0, ξ) ≠ 0 := by
    have hLd := (hθ.contmdiffOn_localInverse.contMDiffAt (hLo.mem_nhds (hl ▸ hLs))).mdifferentiableAt
      (I := 𝓡 4) (I' := (𝓡 3).prod 𝓘(ℝ, ℝ)) (n := ∞) (by simp) (x := cb 0)
    have hsurj : Surjective (differential (𝓡 4) 𝓘(ℝ, ℝ) η (cb 0)) := fun a => by
      have h1 := mfderiv_comp (p l, (0 : ℝ)) (g := η)
        (((hηs _ (by rw [hθ0]; exact hLs)).mdifferentiableAt (by simp)))
        (hθ.mdifferentiableAt (by simp))
      have he : η ∘ θ =ᶠ[𝓝 (p l, (0 : ℝ))] Prod.snd := by
        filter_upwards [hθ.localInverse_eventuallyEq_left] with w hw
        show (L (θ w)).2 = w.2
        rw [show L (θ w) = w from hw]
      rw [he.mfderiv_eq, mfderiv_snd] at h1
      refine ⟨mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (p l, 0) (0, a), ?_⟩
      have key : ∀ z, z = θ (p l, 0) → differential (𝓡 4) 𝓘(ℝ, ℝ) η z
          (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (p l, 0) (0, a)) = a := by
        rintro z rfl
        exact (DFunLike.congr_fun h1 ((0 : EuclideanSpace ℝ (Fin 3)), a)).symm
      exact key _ (hl.trans hθ0.symm)
    obtain ⟨u, hu⟩ := hsurj 1
    obtain ⟨q, rfl⟩ := (hcb0.mfderivToContinuousLinearEquiv (by simp)).surjective u
    by_contra hnone
    push Not at hnone
    have hq : fderiv ℝ g 0 q = 1 := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp (0 : ℂ × ℂ)
        ((hηs _ (hl ▸ hLs)).mdifferentiableAt (by simp)) (hcb0.mdifferentiableAt (by simp))]
      exact hu
    have key : ∀ w : ℂ × ℂ, fderiv ℝ g 0 w = 0 := fun w => by
      rw [show w = (w.1, 0) + (0, w.2) by simp, map_add,
        fderiv_axis_eq_zero (hg.differentiableAt (by simp)) hg0 haxis, hnone, add_zero]
    exact zero_ne_one ((key q).symm.trans hq)
  refine ⟨ξ, fun h0 => hξ (by rw [h0, Prod.mk_zero_zero, map_zero]), fun s x v hx => ?_⟩
  intro heq
  -- the side of the box and the time to the level
  set q₀ : ℂ × ℂ := ((Circle.exp s : ℂ), 0)
  set G : ℝ × ℂ → X.carrier := fun q => cb (Cerf.boxSide q)
  set κ : ℝ × ℂ → ℝ := fun q => -IsFlowCut.crossTime χ τ (G q)
  have hcross : ∀ q, G q ∈ IsFlowCut.crossed χ τ ∧ χ (κ q) (G q) = S q := fun q => by
    obtain ⟨t, ht⟩ := hside q.1 q.2
    exact Cerf.crossPoint_eq_of_flow_eq hZ.isFlowCut hZ.isFlow ht (hlev q)
  have hκ : ContDiff ℝ ∞ κ := contMDiff_iff_contDiff.1 fun q =>
    ((hZ.isFlowCut.contMDiffAt_crossTime hZ.isFlow (hcross q).1).2.comp (f := G) q
      ((hcb.isLocalDiffeomorphAt _ (Cerf.boxSide_mem_boxDomain q)).contMDiffAt.comp q
        Cerf.contDiff_boxSide.contMDiff.contMDiffAt)).neg
  set κ₀ : ℝ := κ (s, 0)
  -- the point of the surface
  obtain ⟨x', hx', hx'S⟩ := hcore s
  obtain rfl : x' = x := congrArg Prod.fst (h.isOpenEmbedding.injective (hx'S.trans hx.symm))
  have hA : c (x', 0) ∈ A := (hJ.mem_iff x' 0).2 (by simp)
  have hlim : Tendsto (fun t => φ t (c (x', 0))) atTop (𝓝 (p l)) := (hV.tendsto_iff l x').2 hx'
  have hJlim : Tendsto (fun t => J (φ t (c (x', 0)))) atTop (𝓝 (J (p l))) :=
    (hJ.contMDiffAt (hV.saddle l).1).continuousAt.tendsto.comp hlim
  -- a late time
  have hshift : Tendsto (fun t : ℝ => t + κ₀) atTop atTop :=
    tendsto_atTop_add_const_right _ κ₀ tendsto_id
  have hqlim : Tendsto (fun t : ℝ => ((Real.exp (-t) • (Circle.exp s : ℂ), 0) : ℂ × ℂ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t) • (Circle.exp s : ℂ)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (Circle.exp s : ℂ)
    have h2 := h1.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
    rwa [Prod.mk_zero_zero] at h2
  have hgd : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), DifferentiableAt ℝ g q :=
    ((hg.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq =>
      hq.differentiableAt one_ne_zero
  have hne : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), fderiv ℝ g q (0, ξ) ≠ 0 :=
    (((hg.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt).eventually_ne hξ
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (haxis (Circle.exp s : ℂ) (by simp))
  obtain ⟨t, htL, htA, hts, ht0, htgd, htne, htax⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and ((hlim.eventually hηJ.eventually_nhds).and
      ((hJlim.eventually (hLo.mem_nhds hLs)).and ((hshift.eventually (eventually_ge_atTop 0)).and
        (((hqlim.comp hshift).eventually hgd).and (((hqlim.comp hshift).eventually hne).and
          (hshift.eventually (eventually_gt_atTop t₁)))))))).exists
  set L' : ℝ := t + κ₀
  set qL : ℂ × ℂ := (Real.exp (-L') • (Circle.exp s : ℂ), 0)
  have hχx : χ t (Φ (x', 0)) = J (φ t (c (x', 0))) := by
    rw [← hJ.apply_center, hJ.flow_apply hV hZ hA htL]
  have hχs : MDifferentiable (𝓡 4) (𝓡 4) (χ t) := fun z =>
    (hZ.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (η ∘ χ t) (Φ (x', 0)) :=
    MDifferentiableAt.comp _ ((hηs _ (by rw [hχx]; exact hts)).mdifferentiableAt (by simp)) (hχs _)
  -- along the surface the coordinate of the flowed point stays zero
  have hzero : differential (𝓡 4) 𝓘(ℝ, ℝ) (η ∘ χ t) (Φ (x', 0))
      (mfderiv (𝓡 2) (𝓡 4) (fun y => Φ (y, 0)) x' v) = 0 := by
    have hF : MDifferentiableAt (𝓡 2) (𝓡 4) (fun y : T.surface.carrier => Φ (y, 0)) x' :=
      (h.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp x' hE hF
    have he : ((η ∘ χ t) ∘ fun y : T.surface.carrier => Φ (y, 0)) =ᶠ[𝓝 x'] fun _ => (0 : ℝ) := by
      have hc : Continuous fun y : T.surface.carrier => φ t (c (y, 0)) :=
        hV.isFlow.continuous.comp (continuous_const.prodMk
          (hJ.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)))
      filter_upwards [(hc.tendsto x').eventually htA] with y hy
      show η (χ t (Φ (y, 0))) = 0
      rw [← hJ.apply_center, hJ.flow_apply hV hZ ((hJ.mem_iff y 0).2 (by simp)) htL]
      exact hy
    rw [he.mfderiv_eq, mfderiv_const] at h1
    exact (DFunLike.congr_fun h1 v).symm
  -- along the direction it moves
  have hd1 : HasDerivAt (fun r : ℝ => η (χ t (S (s, r • ξ)))) 0 0 := by
    have hcur : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun r : ℝ => (s, r • ξ)) (0 : ℝ)
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), ξ)) := by
      refine HasFDerivAt.hasMFDerivAt ?_
      have hξ' : HasDerivAt (fun r : ℝ => r • ξ) ξ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
      exact ((hasDerivAt_const (0 : ℝ) s).prodMk hξ').hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun (r : ℝ) => rfl)
    have hE' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (η ∘ χ t) (S (s, (0 : ℝ) • ξ)) := by
      rw [zero_smul, ← hx]
      exact hE
    have h1 := HasMFDerivAt.comp (f := fun r : ℝ => S (s, r • ξ)) (0 : ℝ) hE'.hasMFDerivAt
      (HasMFDerivAt.comp (f := fun r : ℝ => (s, r • ξ)) (0 : ℝ)
        (hS.mdifferentiableAt (by simp)).hasMFDerivAt hcur)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun r : ℝ => η (χ t (S (s, r • ξ))))
        ((differential (𝓡 4) 𝓘(ℝ, ℝ) (η ∘ χ t) (S (s, (0 : ℝ) • ξ))).comp
          ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) S (s, (0 : ℝ) • ξ)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), ξ)))) 0 := h1
    refine h2.hasDerivAt.congr_deriv ?_
    have key : ∀ (w : ℂ) (z : X.carrier), w = 0 → z = Φ (x', 0) →
        differential (𝓡 4) 𝓘(ℝ, ℝ) (η ∘ χ t) z
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) S (s, w) ((0 : ℝ), ξ)) = 0 := by
      rintro w z rfl rfl
      exact (congrArg _ heq).trans hzero
    refine Eq.trans ?_ (key ((0 : ℝ) • ξ) (S (s, (0 : ℝ) • ξ)) (zero_smul _ _)
      (by rw [zero_smul, ← hx]))
    show differential (𝓡 4) 𝓘(ℝ, ℝ) (η ∘ χ t) (S (s, (0 : ℝ) • ξ))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) S (s, (0 : ℝ) • ξ) ((1 : ℝ) • ((0 : ℝ), ξ))) = _
    rw [one_smul]
  -- the same curve read in the box
  have hsq : HasDerivAt (fun r : ℝ => Cerf.squash (r • ξ)) ξ 0 := by
    have hc : DifferentiableAt ℝ (fun r : ℝ => (√(1 + ‖r • ξ‖ ^ 2))⁻¹) 0 :=
      ((differentiableAt_const (1 : ℝ)).add
        ((differentiableAt_id.smul_const ξ).norm_sq ℝ)).sqrt (by simp) |>.inv (by simp)
    refine (hc.hasDerivAt.smul ((hasDerivAt_id (0 : ℝ)).smul_const ξ)).congr_deriv ?_
    simp
  obtain ⟨k, hk⟩ : ∃ k, HasDerivAt (fun r : ℝ => t + κ (s, r • ξ)) k 0 :=
    ⟨_, ((differentiableAt_const t).add ((hκ.differentiable (by simp)).differentiableAt.comp
      (0 : ℝ) ((differentiableAt_const s).prodMk (differentiableAt_id.smul_const ξ)))).hasDerivAt⟩
  set Θ : ℝ → ℂ × ℂ := fun r => boxFlow (t + κ (s, r • ξ)) (Cerf.boxSide (s, r • ξ))
  have hΘ : HasDerivAt Θ (-k • (Real.exp (-L') • (Circle.exp s : ℂ)), Real.exp L' • ξ) 0 := by
    simp only [Θ, boxFlow_apply, Cerf.boxSide]
    refine HasDerivAt.prodMk ((hk.neg.exp.smul_const (Circle.exp s : ℂ)).congr_deriv ?_)
      ((hk.exp.smul hsq).congr_deriv ?_)
    · rw [← mul_smul]
      congr 1
      simp [L', κ₀]
      ring
    · simp [L', κ₀]
  have hΘ0 : Θ 0 = qL := by
    simp [Θ, qL, L', κ₀, boxFlow_apply, Cerf.boxSide]
  have heqv : (fun r : ℝ => η (χ t (S (s, r • ξ)))) =ᶠ[𝓝 0] g ∘ Θ := by
    have hmem : Θ 0 ∈ (boxDomain : Set (ℂ × ℂ)) := by
      rw [hΘ0]
      exact ⟨by
        rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, Circle.norm_coe, mul_one]
        exact (Real.exp_le_one_iff.2 (by linarith [ht0])).trans_lt one_lt_two, by simp [qL]⟩
    filter_upwards [hΘ.continuousAt.preimage_mem_nhds (isOpen_boxDomain.mem_nhds hmem)]
      with r hr
    show η (χ t (S (s, r • ξ))) = η (cb (Θ r))
    rw [← (hcross (s, r • ξ)).2, ← hZ.isFlow.map_add,
      hcb.flow_eq _ (Cerf.boxSide_mem_boxDomain _) _ hr]
  have hcomp : HasDerivAt (g ∘ Θ)
      (fderiv ℝ g qL (-k • (Real.exp (-L') • (Circle.exp s : ℂ)), Real.exp L' • ξ)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (DifferentiableAt.hasFDerivAt htgd) hΘ hΘ0.symm
  have hval := (hd1.congr_of_eventuallyEq heqv.symm).unique hcomp
  -- along the axis the coordinate stays zero
  have haxis0 : fderiv ℝ g qL (Real.exp (-L') • (Circle.exp s : ℂ), 0) = 0 := by
    have hcur : HasDerivAt (fun r : ℝ => ((Real.exp (-r) • (Circle.exp s : ℂ), 0) : ℂ × ℂ))
        (-Real.exp (-L') • (Circle.exp s : ℂ), 0) L' := by
      refine (((hasDerivAt_neg L').exp.smul_const (Circle.exp s : ℂ)).congr_deriv ?_).prodMk
        (hasDerivAt_const L' (0 : ℂ))
      simp
    have h1 := HasFDerivAt.comp_hasDerivAt L' (DifferentiableAt.hasFDerivAt htgd) hcur
    have h2 : HasDerivAt (g ∘ fun r : ℝ => ((Real.exp (-r) • (Circle.exp s : ℂ), 0) : ℂ × ℂ))
        0 L' := (hasDerivAt_const L' (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_gt_nhds htax).mono fun r hr => ht₁ r hr.le)
    have h3 := h1.unique h2
    rw [show ((-Real.exp (-L') • (Circle.exp s : ℂ), 0) : ℂ × ℂ) =
      -(Real.exp (-L') • (Circle.exp s : ℂ), 0) by simp, map_neg, neg_eq_zero] at h3
    exact h3
  rw [show ((-k • (Real.exp (-L') • (Circle.exp s : ℂ)), Real.exp L' • ξ) : ℂ × ℂ) =
      (-k) • ((Real.exp (-L') • (Circle.exp s : ℂ), 0) : ℂ × ℂ) + Real.exp L' • ((0 : ℂ), ξ) by
    simp, map_add, map_smul, map_smul, haxis0, smul_zero, zero_add, smul_eq_mul] at hval
  exact htne ((mul_eq_zero.1 hval.symm).resolve_left (Real.exp_pos L').ne')

/-- **The tubes and the curves.**  The tubes of the definition are about the curves of the last colour
and have directions off the surface. -/
theorem exists_tubeCircles {N : Cerf.Node X.carrier} (hN : Cerf.IsFieldNode Z χ N)
    (hcut : N.cut = τ)
    (hcirc : ∀ i z, τ z = 0 → (Tendsto (fun t => χ t z) atTop (𝓝 (J (p i))) ↔
      ∃ x ∈ range (T.curve 2 i), Φ (x, 0) = z)) :
    ∃ σ : Fin N.count ≃ Fin T.genus, ∀ i,
      (∀ s, ∃ x ∈ range (T.curve 2 (σ i)), Φ (x, 0) = N.tube i (s, 0)) ∧
      ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ s x v, Φ (x, 0) = N.tube i (s, 0) →
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) (s, 0) ((0 : ℝ), ξ) ≠
          mfderiv (𝓡 2) (𝓡 4) (fun y => Φ (y, 0)) x v := by
  obtain ⟨cb, hcb, hdis, hcen, hside⟩ := hN.exists_boxes
  choose σ hσ using fun i => (hZ.two_iff (cb i 0)).1 ((hcen _).2 ⟨i, rfl⟩)
  have h0d : (0 : ℂ × ℂ) ∈ (boxDomain : Set (ℂ × ℂ)) := by simp [boxDomain]
  have hinj : Injective σ := fun i j e => by
    by_contra hij
    exact disjoint_left.1 (hdis hij) (mem_image_of_mem (cb i) h0d)
      ⟨0, h0d, (hσ j).symm.trans ((congrArg (fun l => J (p l)) e).symm.trans (hσ i))⟩
  have hsurj : Surjective σ := fun l => by
    obtain ⟨i, hi⟩ := (hcen (J (p l))).1 ((hZ.two_iff _).2 ⟨l, rfl⟩)
    exact ⟨i, hV.injective (hJ.injOn (hJ.subset (hV.saddle _).1) (hJ.subset (hV.saddle _).1)
      ((hσ i).trans hi))⟩
  refine ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, fun i => ?_⟩
  have hlev : ∀ q, τ (N.tube i q) = 0 := fun q => hcut ▸ hN.isTubeSystem.mem i q
  have hcore : ∀ s, ∃ x ∈ range (T.curve 2 (σ i)), Φ (x, 0) = N.tube i (s, 0) := fun s => by
    obtain ⟨t, ht⟩ := hside i s 0
    refine (hcirc (σ i) _ (hlev _)).1 ?_
    rw [hσ i, ← ht, Cerf.squash_zero]
    refine ((Cerf.box_tendsto_center (hcb i) (x := (Circle.exp s : ℂ)) (by simp)).comp
      (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun r => ?_
    exact hZ.isFlow.map_add r t _
  refine ⟨hcore, hZ.exists_normalDirection h hJ hV ?_ (hcb i) (hσ i).symm hlev (hside i) hcore⟩
  have hs := hN.isTubeSystem.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs

end IsDiagramField

end HandleCalculus

end
