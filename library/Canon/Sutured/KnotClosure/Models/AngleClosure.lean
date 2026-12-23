/-
The closure of a knot whose complement has an angle without critical points.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Capping
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollapsedAngle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCapping

/-!
# The closure of a knot with an angle

The complement of a fibred knot in a closed 3-manifold has an angle without critical points that
near the knot is the direction.  Its closed fibre over `1` is a Seifert surface.  Over the closure
of the exterior by an annulus the angle extends as the first coordinate of the torus, still without
critical points.

## Main results

* `InstantonKnot.isSeifertSurface_page`: the closed fibre.
* `InstantonKnot.isCircleMap_cappedFun_id`, `InstantonKnot.mfderiv_cappedFun_id_ne_zero`: the angle
  on the closure.
* `Supplements.isSeifertCapping_collapse`: the closed fibre capped off.
* `InstantonKnot.isOddSurface_dual`, `InstantonKnot.isOddSurface_cappedFun_id`: the surface of the
  closure and the fibre of the angle are odd for the diagonal curve.
-/

noncomputable section

open Set Filter Function Topology Metric
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The collapse of a map to the circle is regular where the imaginary part of the map is. -/
theorem angularForm_collapse_ne_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ψ : N → ℂ} {y : N} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ψ y) (h1 : ψ y = 1)
    (hr : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (ψ x).im) y ≠ 0) :
    Manifold.angularForm (𝓡 3) (fun x => collapse δ (ψ x)) y ≠ 0 := by
  intro h0
  refine hr (ContinuousLinearMap.ext fun v => ?_)
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (collapse δ) (ψ y) :=
    ((contDiffAt_collapse hδ hδ1 (by rw [h1, norm_one])).differentiableAt
      (by simp)).mdifferentiableAt
  have hd := (hc.comp y hψ).hasMFDerivAt
  have h2 : (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (collapse δ (ψ y)) *
      mvfderiv (𝓡 3) (fun x => collapse δ (ψ x)) y v).im = 0 :=
    DFunLike.congr_fun h0 fun _ => v
  rw [h1, collapse_one hδ, map_one, one_mul, mul_eq_zero,
    or_iff_right (inv_ne_zero (by positivity))] at h2
  have e1 := (h1 ▸ hasFDerivAt_im_collapse hδ : HasFDerivAt (fun z => (collapse δ z).im)
    Complex.imCLM (ψ y)).hasMFDerivAt.comp y hψ.hasMFDerivAt
  have e2 := Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp y hd
  have e3 := (Complex.imCLM.hasFDerivAt (x := ψ y)).hasMFDerivAt.comp y hψ.hasMFDerivAt
  have e4 := hasMFDerivAt_unique e1 e2
  exact (DFunLike.congr_fun e3.mfderiv v).trans ((DFunLike.congr_fun e4 v).trans h2)

/-- Where a map to the circle is `1`, only its imaginary part moves. -/
theorem _root_.Supplements.mfderiv_im_ne_zero_of_norm {θ : M → ℂ} {y : M}
    (hn : ∀ᶠ x in 𝓝 y, ‖θ x‖ = 1) (h1 : θ y = 1) (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ y)
    (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (θ x).im) y ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y
  refine fun h => h0 (ContinuousLinearMap.ext fun v => Complex.ext ?_ ?_)
  · have h2 := ((hasStrictFDerivAt_norm_sq (θ y)).hasFDerivAt.hasMFDerivAt.comp y
      hd.hasMFDerivAt).mfderiv
    rw [EventuallyEq.mfderiv_eq (f := fun _ => (1 : ℝ)) (hn.mono fun x hx => by simp [hx]),
      mfderiv_const] at h2
    have h3 : (0 : ℝ) = 2 • inner ℝ (θ y) (L v) := DFunLike.congr_fun h2 v
    rw [h1, Complex.inner, map_one, mul_one, two_nsmul] at h3
    show (L v).re = 0
    linarith
  · have h2 := (Complex.imCLM.hasFDerivAt (x := θ y)).hasMFDerivAt.comp y hd.hasMFDerivAt
    exact DFunLike.congr_fun (h2.mfderiv.symm.trans h) v

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- **The surface of the closure is odd** for a circle over the middle of the annulus. -/
theorem isOddSurface_dual [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation oM) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    (p : C^∞⟮𝓡 1, Circle; 𝓡 1, Circle⟯) :
    IsOddSurface (range (middleCircle T p)) (annulusClosure hT hY).dual 1 := by
  have h1 : {y | (annulusClosure hT hY).dual y = 1} = (annulusClosure hT hY).surface :=
    ext fun y => (annulusClosure hT hY).dual_eq_one y
  have h2 := meetsOddly_middleCircle T p hT hY
  exact ⟨⟨(annulusClosure hT hY).contMDiff_dual, (annulusClosure hT hY).norm_dual⟩,
    fun y hy => mfderiv_ne_zero_of_angularForm_ne_zero ((annulusClosure hT hY).dual_regular y hy),
    h1 ▸ isOfType_surface hT hY, h2.1, h2.2⟩

section Angle

variable {θ : M → ℂ}
  (hθ : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
  (hT : ∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ))
include hθ hT

/-- **The closed fibre of the angle is a Seifert surface** if it is a surface of some genus. -/
theorem isSeifertSurface_page [CompactSpace M]
    (hg : ∃ g, Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0) :
    Knot.IsSeifertSurface K (K.carrier ∪ {x | θ x = 1}) := by
  refine ⟨hg, ?_, fun p hp => ?_⟩
  · rintro p ⟨hp | hp, hpK⟩
    · exact absurd hp hpK
    have hK : IsOpen K.carrierᶜ := (GaugeAnalysis.isCompact_carrier K).isClosed.isOpen_compl
    have hc : ContinuousOn (fun x => (θ x).re) K.carrierᶜ := fun x hx =>
      (Complex.continuous_re.continuousAt.comp (hθ x hx).1.continuousAt).continuousWithinAt
    refine Knot.isSurfaceAt_of_levelSet (hc.isOpen_inter_preimage hK isOpen_Ioi)
      ⟨hpK, show 0 < (θ p).re by rw [show θ p = 1 from hp]; exact one_pos⟩
      (f := fun x => (θ x).im) (fun x hx =>
        (Complex.imCLM.contMDiff.contMDiffAt.comp x (hθ x hx.1).1).contMDiffWithinAt)
      (Supplements.mfderiv_im_ne_zero_of_norm
        (eventually_of_mem (hK.mem_nhds hpK) fun x hx => (hθ x hx).2.1) hp
        ((hθ p hpK).1.mdifferentiableAt (by simp)) (hθ p hpK).2.2) (ext fun x => ?_)
    refine and_congr_left fun hx => ⟨?_, fun h => Or.inr ?_⟩
    · rintro (h | h)
      · exact absurd h hx.1
      · show (θ x).im = 0
        rw [show θ x = 1 from h, Complex.one_im]
    · have h1 := Complex.sq_norm (θ x)
      rw [(hθ x hx.1).2.1, Complex.normSq_apply, show (θ x).im = 0 from h] at h1
      have h2 : 0 < (θ x).re := hx.2
      exact Complex.ext (by rw [Complex.one_re]; nlinarith) h
  · have hK (t : ℝ) (w : ℂ) : T 0 (t, w) ∈ K.carrier ↔ w = 0 := by
      rw [GaugeAnalysis.carrier_eq_range]
      refine ⟨fun h => not_not.1 fun hw => T.apply_mem_compl_range 0 t hw h, fun h => ?_⟩
      rw [h, T.core]
      exact mem_range_self t
    obtain ⟨t, rfl⟩ : ∃ t, T 0 (t, 0) = p := by
      rw [GaugeAnalysis.carrier_eq_range] at hp
      exact hp.imp fun t ht => (T.core 0 t).trans ht
    have hU : IsOpen (range (T 0)) := (T.isOpenMap 0).isOpen_range
    have hs (L : ℂ →L[ℝ] ℝ) : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => L (discCoord T x))
        (range (T 0)) := fun x hx =>
      (L.contMDiff.contMDiffAt.comp x (contMDiffAt_discCoord T hx)).contMDiffWithinAt
    have hm (L : ℂ →L[ℝ] ℝ) (v : ℂ) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => L (discCoord T x))
        (T 0 (t, 0)) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, 0) ((0 : ℝ), v)) = L v := by
      have h1 := mfderiv_comp_apply (t, (0 : ℂ)) (((hs L).contMDiffAt
        (hU.mem_nhds (mem_range_self _))).mdifferentiableAt (by simp))
        ((T.contMDiff 0 (t, 0)).mdifferentiableAt (by simp)) ((0 : ℝ), v)
      rw [show (fun x => L (discCoord T x)) ∘ T 0 = fun q => L q.2 from
        funext fun q => congrArg L (discCoord_apply T q.1 q.2)] at h1
      have h2 := (L.hasFDerivAt.hasMFDerivAt.comp (t, (0 : ℂ))
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (t, (0 : ℂ)))).mfderiv
      exact h1.symm.trans (DFunLike.congr_fun h2 ((0 : ℝ), v))
    refine Knot.isSurfaceWithEdgeAt_of_levelSet hU (mem_range_self _) (hs Complex.imCLM)
      (hs Complex.reCLM) (fun h => one_ne_zero (α := ℝ) ((hm Complex.imCLM Complex.I).symm.trans h))
      (hm Complex.imCLM 1) (fun h => one_ne_zero (α := ℝ) ((hm Complex.reCLM 1).symm.trans h))
      (ext fun x => and_congr_left ?_) (ext fun x => and_congr_left ?_)
    · rintro ⟨⟨s, w⟩, rfl⟩
      show T 0 (s, w) ∈ K.carrier ∨ θ (T 0 (s, w)) = 1 ↔
        (discCoord T (T 0 (s, w))).im = 0 ∧ 0 ≤ (discCoord T (T 0 (s, w))).re
      rw [hK, discCoord_apply]
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      rw [or_iff_right hw, hT 0 s w hw,
        div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
      exact ⟨fun h => ⟨congrArg Complex.im h,
          (norm_nonneg w).trans_eq (congrArg Complex.re h).symm⟩,
        fun h => Complex.eq_coe_norm_of_nonneg (Complex.nonneg_iff.2 ⟨h.2, h.1.symm⟩)⟩
    · rintro ⟨⟨s, w⟩, rfl⟩
      show T 0 (s, w) ∈ K.carrier ↔
        (discCoord T (T 0 (s, w))).im = 0 ∧ (discCoord T (T 0 (s, w))).re = 0
      rw [hK, discCoord_apply, Complex.ext_iff, and_comm]
      rfl

omit hθ in
/-- The angle on the closure is the first coordinate of the torus. -/
theorem cappedFun_id_inr (y : piece) :
    cappedFun T θ id ((gluing T).inr y) = (torusCoord 0 y.1 : ℂ) :=
  cappedFun_inr T (fun t w hw _ => hT 0 t w hw) y

omit hθ hT in
/-- The points of the closure in the exterior are off the knot. -/
theorem _root_.Supplements.notMem_carrier_of_exteriorInterior (x : exteriorInterior T) :
    x.1 ∉ K.carrier :=
  notMem_carrier ((mem_exterior_iff T _).2 (le_of_lt x.2))

/-- The angle on the closure is a map to the circle. -/
theorem isCircleMap_cappedFun_id : IsCircleMap (cappedFun T θ id) := by
  have h0 := Supplements.notMem_carrier_of_exteriorInterior (T := T)
  refine ⟨contMDiff_glueFun T
    (fun x => (hθ _ (h0 x)).1.comp x (contMDiff_subtype_val x))
    ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)).comp contMDiff_subtype_val)
    fun x hx => ?_, fun p => ?_⟩
  · obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
    have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h₁)
    show (torusCoord 0 (toPiece T x.1).1 : ℂ) = θ x.1
    rw [← e, coe_toPiece T h₁.le h₂, torusCoord_zero_toTorus, coe_phase hw, hT 0 t w hw]
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · exact (hθ _ (h0 x)).2.1
    · exact (congrArg norm (cappedFun_id_inr hT y)).trans (Circle.norm_coe _)

/-- The angle on the closure has no critical points. -/
theorem mfderiv_cappedFun_id_ne_zero (p : Closed T) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (cappedFun T θ id) p ≠ 0 := by
  have hd := (isCircleMap_cappedFun_id hθ hT).contMDiff.mdifferentiable (by simp)
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · intro h0
    have hx := hθ _ (Supplements.notMem_carrier_of_exteriorInterior x)
    have h1 := mfderiv_comp x (hd _)
      (((gluing T).contMDiff_inl (isSmooth_gluing T) x).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp x (hx.1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h2
    refine hx.2.2 (h2.symm.trans (h1.trans ?_))
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (cappedFun T θ id) ((gluing T).inl x) = 0 from h0]
    exact ContinuousLinearMap.zero_comp _
  · set γ : ℝ → T3 := fun s =>
      torusPoint (torusCoord 0 y.1 * Circle.exp s) (torusCoord 1 y.1) (torusCoord 2 y.1)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := fun s =>
      contMDiffAt_torusPoint ((contMDiff_const.mul contMDiff_circleExp) s) contMDiffAt_const
        contMDiffAt_const
    have hγ0 : γ 0 = y.1 := by simp [γ, torusPoint_torusCoord]
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun z : T3 => (torusCoord 0 z : ℂ) :=
      contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)
    refine mfderiv_ne_zero_of_angularForm_ne_zero (angularForm_ne_zero_of_comp
      (f := (gluing T).inr) (x := y) (hd _)
      (((gluing T).contMDiff_inr (isSmooth_gluing T) y).mdifferentiableAt (by simp))
      (Eventually.of_forall (cappedFun_id_inr hT)) ?_)
    refine angularForm_comp_ne_zero (F := fun z : T3 => (torusCoord 0 z : ℂ))
      (hs.mdifferentiable (by simp) _) ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt
        (by simp)) (fun v => ⟨v, by rw [Manifold.mfderiv_opens_subtype_val]; rfl⟩) ?_
    refine hγ0 ▸ angularForm_ne_zero_of_curve (c := (torusCoord 0 y.1 : ℂ)) (Circle.norm_coe _)
      (hγ.mdifferentiable (by simp) 0) (hs.mdifferentiable (by simp) _)
      (Eventually.of_forall fun s => ?_)
    simp [γ]

omit hθ in
/-- On the closure the extension of the collapse of the angle is the collapse of the extension. -/
theorem _root_.Supplements.cappedFun_collapse (p : Closed T) :
    cappedFun T (fun y => collapse 1 (θ y)) (collapse 1) p = collapse 1 (cappedFun T θ id p) := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · rfl
  · exact (cappedFun_inr T (fun t w hw _ => congrArg (collapse 1) (hT 0 t w hw)) y).trans
      (congrArg (collapse 1) (cappedFun_id_inr hT y).symm)

variable [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M} (ho : T.PreservesOrientation oM)
  {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) {g : ℕ}
  (hg : Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0)
include ho hY hg

/-- **The collapse of the angle on the closure is dual to the closed fibre capped off.** -/
theorem _root_.Supplements.isSeifertCapping_collapse :
    (annulusClosure ho hY).IsSeifertCapping K Shell.val (K.carrier ∪ {x | θ x = 1})
      (cappedFun T (fun y => collapse 1 (θ y)) (collapse 1)) oM := by
  have h1 (y) (hy : y ∉ K.carrier) : collapse 1 (θ y) = 1 ↔ θ y = 1 :=
    collapse_eq_one_iff one_pos le_rfl (hθ y hy).2.1
  refine isSeifertCapping_cappedFun ho hY (isSeifertSurface_page hθ hT ⟨g, hg⟩) one_pos le_rfl
    (fun y hy => ((contDiffAt_collapse one_pos le_rfl (hθ y hy).2.1).contMDiffAt.comp y
      (hθ y hy).1).contMDiffWithinAt) (fun y hy => norm_collapse one_pos le_rfl (hθ y hy).2.1)
    (fun y hy => (h1 y hy).trans (or_iff_right hy).symm) (fun y hy h => ?_)
    fun t w hw _ => congrArg (collapse 1) (hT 0 t w hw)
  have hK : IsOpen K.carrierᶜ := (GaugeAnalysis.isCompact_carrier K).isClosed.isOpen_compl
  rw [h1 y hy] at h
  have hd := (hθ y hy).1.mdifferentiableAt (by simp)
  exact angularForm_collapse_ne_zero one_pos le_rfl hd h (Supplements.mfderiv_im_ne_zero_of_norm
    (eventually_of_mem (hK.mem_nhds hy) fun x hx => (hθ x hx).2.1) h hd (hθ y hy).2.2)

/-- The fibre of the angle on the closure is odd for the diagonal curve. -/
theorem isOddSurface_cappedFun_id :
    IsOddSurface (range (middleCircle T .id)) (cappedFun T θ id) (g + 1) := by
  have hE := isCircleMap_cappedFun_id hθ hT
  have h1 : {p | cappedFun T (fun y => collapse 1 (θ y)) (collapse 1) p = 1} =
      {p | cappedFun T θ id p = 1} := ext fun p => by
    rw [mem_ofPred_eq, Supplements.cappedFun_collapse hT,
      collapse_eq_one_iff one_pos le_rfl (hE.norm_eq_one p)]
    rfl
  have h2 (z : Circle) : cappedFun T θ id (middleCircle T .id z) = z :=
    (cappedFun_id_inr hT _).trans (congrArg _ (torusCoord_zero _ _ _))
  refine ⟨hE, fun y _ => mfderiv_cappedFun_id_ne_zero hθ hT y,
    h1 ▸ isOfType_of_isSeifertCapping (Supplements.isSeifertCapping_collapse hθ hT ho hY hg) hg,
    isTransverseCurve_middleCircle T .id hE.contMDiff fun t ht => ⟨1, one_ne_zero, ?_⟩, ?_⟩
  · simp only [h2] at ht ⊢
    have h3 : (fun s : ℝ => (Circle.exp s : ℂ).im) = Real.sin := funext fun s => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [h3]
    refine (Real.hasDerivAt_sin t).congr_deriv ?_
    rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, ht, Complex.one_re]
  · rw [ncard_range_middleCircle_inter T .id (z₀ := 1) fun z => by rw [h2, Circle.coe_eq_one]]
    exact odd_one

end Angle

end FurtherProofs.InstantonKnot

end
