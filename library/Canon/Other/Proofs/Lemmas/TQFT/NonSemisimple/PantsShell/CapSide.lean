import Canon.Other.Proofs.Lemmas.Manifold.Radial.Time
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedLines
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.CapBall
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Outside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Recollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseDiffeomorphic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReversePlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.UnitCap

/-!
# The cap outside the large sphere in the shell

The ball with one arc read backwards is, up to diffeomorphism, the outside of the large sphere seen
in the shell, planar, with an adapted collar along the radii and with the arc outside as its
graph.

## Main results

* `Canon.PantsShell.exists_capSide`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open DecoratedSurface (gradingSphere)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- In the plane the changed coordinates keep the field to the left of a vector. -/
theorem planeFraming_fderiv_toShell {p w : E3} (hp : p ≠ focus) (h1 : p 1 = 0) (hw : w 1 = 0) :
    planeFraming (fderiv ℝ toShell p w) = fderiv ℝ toShell p (planeFraming w) := by
  obtain ⟨q, rfl⟩ : ∃ q, slicePoint q = p := ⟨_, slicePoint_sliceCoord h1⟩
  obtain ⟨z, rfl⟩ : ∃ z, slicePoint z = w := ⟨_, slicePoint_sliceCoord hw⟩
  have hq : q ≠ (√3 : ℝ) := fun e ↦ hp (by subst e; ext i; fin_cases i <;> simp [focus])
  have hI : ∀ u : ℂ, planeFraming (slicePoint u) = slicePoint (I * u) := fun u ↦ by
    ext i; fin_cases i <;> simp [planeFraming]
  rw [fderiv_toShell_slicePoint hq, hI, hI, fderiv_toShell_slicePoint hq]
  ring_nf

/-- The arc outside is the image of the arc across the ball. -/
theorem shellCap_eq (t : ℝ) :
    shellCap t = toShellSlice (4 / starRingEnd ℂ (ballCurve (1 - t))) := by
  rw [shellCap, capArc, ballCurve, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  congr 1
  push_cast
  rw [← div_div, div_inv_eq_mul]

/-- The ball's velocity carried outside is the velocity backwards of the arc outside. -/
theorem slicePoint_deriv_shellCap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slicePoint (deriv shellCap t) = -(fderiv ℝ outside (slicePoint (ballCurve (1 - t)))
      (slicePoint (deriv ballCurve (1 - t)))) := by
  have hs : (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0 : ballCurve (1 - t) ≠ 0 := fun e ↦ by
    simpa [e] using (im_ballCurve_pos hs).ne'
  have h2 : ‖ballCurve (1 - t)‖ < 2 := by
    rw [norm_ballCurve hs]
    linarith [(RoundPants.bend_mem hs).1]
  set v := fderiv ℝ outside (slicePoint (ballCurve (1 - t)))
    (slicePoint (deriv ballCurve (1 - t))) with hv
  have hc : Continuous fun u : ℝ ↦ ballCurve (1 - u) :=
    contDiff_ballCurve.continuous.comp (continuous_const.sub continuous_id)
  have hev : ∀ᶠ u in 𝓝 t, ballCurve (1 - u) ≠ 0 ∧ ‖ballCurve (1 - u)‖ < 2 :=
    (hc.continuousAt.eventually (isOpen_ne.eventually_mem h0)).and
      (hc.continuousAt.eventually ((isOpen_lt continuous_norm continuous_const).eventually_mem h2))
  have hd : HasDerivAt (fun u ↦ slicePoint (ballCurve (1 - u)))
      (-slicePoint (deriv ballCurve (1 - t))) t := by
    have h := slicePoint.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_ballCurve.differentiable (by simp) (1 - t)).hasDerivAt.scomp t
        ((hasDerivAt_id' t).const_sub 1))
    simpa [Function.comp_def] using h
  have ho := ((contDiffAt_outside (v := slicePoint (ballCurve (1 - t)))
    (by simpa using h2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  rw [map_neg, ← hv] at ho
  have hS : HasDerivAt (fun u ↦ slicePoint (shellCap u)) (-v) t :=
    ho.congr_of_eventuallyEq (hev.mono fun u hu ↦ by
      simp only [comp_apply, shellCap_eq, outside_slicePoint hu.1 hu.2])
  have hC : DifferentiableAt ℝ shellCap t := by
    have h := (sliceCoord.hasFDerivAt.comp_hasDerivAt t hS).differentiableAt
    simpa [Function.comp_def] using h
  exact (slicePoint.hasFDerivAt.comp_hasDerivAt t hC.hasDerivAt).unique hS

/-- The cap is, up to diffeomorphism, the outside of the large sphere with the arc outside, with
an adapted collar along the radii. -/
theorem exists_capSide (r : ℕ) [r.AtLeastTwo] :
    ∃ (C : DecoratedCobordism (gradingSphere r 0) (DecoratedSurface.empty r))
      (ι : C.Carrier → E3),
      (DoubledBall.cap r).IsDiffeomorphic C ∧ C.graph.numCoupons = 0 ∧
      C.IsPlanarIn (outside '' closedBall 0 1) ι ∧ C.HasAdaptedInCollar ∧
      (∀ y, ι (C.bordism.inFace y) = toShell ((4 : ℝ) • Subtype.val y)) ∧
      (∀ y, ∀ᶠ p in 𝓝 (y, 0), ι (C.bordism.inCollar p) =
        toShell (RadialCollar.radius 1 4 (halfLineCoord p.2) • Subtype.val p.1)) ∧
      ι '' C.graph.image = slicePoint '' (shellCap '' Icc 0 1) ∧
      ∀ q ∈ C.graph.strandsAlong (𝓡 3) ι univ, ∃ t ∈ Icc (0 : ℝ) 1,
        q.2.1.proj = slicePoint (shellCap t) ∧ q.1 = BallArc.colour r ∧
        slicePoint (deriv shellCap t) ∈ q.2.2 := by
  obtain ⟨X, ι, i₀, hX, hpl, hout, hcol, hedge, hcolour, himg, hcur⟩ :=
    exists_isUnitBall_ballCurve r
  have hc0 : X.graph.numCoupons = 0 := hX.2.2.2.1
  have : IsEmpty (Fin X.graph.numCoupons) := by rw [hc0]; infer_instance
  have : PreconnectedSpace X.Carrier := by
    refine ⟨?_⟩
    rw [← (hpl.1.continuous.isClosedEmbedding hpl.2.1).isInducing.isPreconnected_image,
      image_univ, hpl.2.2.2.2.1]
    exact (convex_closedBall (0 : E3) 1).isPreconnected
  have hconn : ∀ x : X.Carrier, ¬ Disjoint (connectedComponent x) X.bordism.outBoundary :=
    fun x ↦ by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact not_disjoint_iff.2
        ⟨_, mem_univ (X.bordism.outFace SphereCurves.southPole), SphereCurves.southPole, rfl⟩
  let M := X.reverse hc0 hconn
  have hball : ∀ x : (DoubledBall.ball r).Carrier,
      ¬ Disjoint (connectedComponent x) (DoubledBall.ball r).bordism.outBoundary := fun x ↦ by
    have : PreconnectedSpace (DoubledBall.ball r).Carrier :=
      Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact not_disjoint_iff.2 ⟨_,
      mem_univ ((DoubledBall.ball r).bordism.outFace SphereCurves.southPole),
      SphereCurves.southPole, rfl⟩
  have hcap : (DoubledBall.cap r).IsDiffeomorphic M :=
    (DecoratedCobordism.isDiffeomorphic_reverse_relabel (M := DoubledBall.ball r) _ rfl hball
        (DoubledBall.state_components r)).symm.trans
      ((((DecoratedCobordism.IsUnitBall.isDiffeomorphic_ballArc hX).symm.trans
        (DoubledBall.isDiffeomorphic_ball r)).symm).reverse _ _ _ _)
  have hn2 : ∀ y ∈ closedBall (0 : E3) 1, ‖y‖ < 2 := fun y hy ↦
    (mem_closedBall_zero_iff.1 hy).trans_lt one_lt_two
  have hM : M.IsPlanarIn (outside '' closedBall 0 1) (outside ∘ ι) :=
    hpl.reverseWith_comp (rev := X.graph.label) isEmptyElim isEmptyElim
      (fun x hx ↦ (hconn x hx).elim) (fun y hy ↦ contDiffAt_outside (hn2 y hy))
      (injOn_outside.mono fun y hy ↦ mem_ball_zero_iff.2 (hn2 y hy))
      (fun y hy ↦ (bijective_fderiv_outside (hn2 y hy)).1)
      (fun y hy ↦ preservesOrientationAt_outside (hn2 y hy))
      (fun y hy h1 h2 ↦ ⟨by rw [outside_apply_one, h1, mul_zero],
        (outside_two_pos_iff (hn2 y hy)).2 h2,
        fun w hw ↦ fderiv_outside_planeFraming (hn2 y hy) (fun e ↦ by simp [e] at h2) h1 hw⟩)
      fun y hy ↦ (outside_two_nonpos_iff (hn2 y hy)).1
  have hface : ∀ y : UnitSphere 2, outside (y : E3) = toShell ((4 : ℝ) • (y : E3)) := fun y ↦ by
    rw [outside_eq_toShell (ne_zero_of_mem_unit_sphere y), norm_eq_of_mem_sphere y]
    norm_num
  have hradius : ∀ (s : ℝ) (y : UnitSphere 2), outside (RadialCollar.radius (-1) 1 s • (y : E3)) =
      toShell (RadialCollar.radius 1 4 s • (y : E3)) := fun s y ↦ by
    have h := RadialCollar.radius_pos (σ := -1) one_pos s
    rw [outside_eq_toShell (smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere y)), norm_smul,
      norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs, abs_of_pos h, smul_smul]
    congr 2
    rw [show (4 : ℝ) / RadialCollar.radius (-1) 1 s ^ 2 * RadialCollar.radius (-1) 1 s =
        4 * (RadialCollar.radius (-1) 1 s)⁻¹ by field_simp]
    simp [RadialCollar.radius, ← Real.exp_neg, neg_div]
  have hin : M.bordism.reverse.RunsAlongLines M.graph
      (gradingSphere r 0).startPoints (outside ∘ ι) := by
    intro j i b e he hp
    obtain rfl : i = i₀ := Sum.inr_injective (hedge (Sum.inr i))
    set y : UnitSphere 2 := (gradingSphere r 0).startPoints.point j
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hyp : (y : E3) = slicePoint (ballCurve (1 - ((b : ℕ) : ℝ))) := by
      rw [← hout y, ← (hcur _ (EmbeddedRibbonGraph.mapsTo_one_sub hb)).1]
      exact (congrArg ι hp).symm
    obtain ⟨h, hh, h0, hh0, hev⟩ := RadialCollar.exists_contDiff_radius_eq (σ := -1) (a := 1)
      one_pos (by norm_num) (f := fun u : ℝ ↦ 1 - u) (contDiff_const.sub contDiff_id) (sub_zero 1)
      (by rw [deriv_const_sub, deriv_id'']; norm_num)
    have hρ0 : RadialCollar.radius 1 4 0 = 4 := RadialCollar.radius_zero
    have hne : ∀ v : E3, ‖v‖ = 4 → v ≠ focus := fun v hv e ↦ by
      rw [e, show ‖focus‖ = √3 by simp [focus, EuclideanSpace.norm_eq, Fin.sum_univ_three]] at hv
      linarith [sqrt_three_lt_two]
    have hnorm : ‖RadialCollar.radius 1 4 0 • (y : E3)‖ = 4 := by
      rw [hρ0, norm_smul, norm_eq_of_mem_sphere y]; norm_num
    refine M.hasGraphEnds_reverse.exists_line_of_radial hM.1 hM.2.1 hM.2.2.2.2.2.2.1 hp
      (Φ := toShell) (ρ := RadialCollar.radius 1 4) (h := h) (U := Subtype.val) ?_ ?_
      (by rw [hρ0]; norm_num) ?_ hh h0 hh0 (by rw [hyp, slicePoint_one]) ?_
      (bijective_fderiv_toShell (hne _ hnorm)).1 ?_ ?_
    · have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
      exact contMDiff_coe_sphere
    · exact contDiff_const.mul (((contDiff_const.mul contDiff_collarProfile).div_const 4).exp)
    · rw [RadialCollar.deriv_radius, collarProfile_zero]
      have := deriv_collarProfile_pos 0
      positivity
    · filter_upwards [isOpen_ne.eventually_mem (hne _ hnorm)] with x hx
      exact ⟨(contDiffAt_toShell hx).differentiableAt (by simp),
        fun h1 w hw ↦ planeFraming_fderiv_toShell hx h1 hw⟩
    · refine Eventually.of_forall fun q ↦ ?_
      refine (congrArg outside (hcol q)).trans ?_
      simp only [RadialCollar.halfCollar, RadialCollar.collarMap, zero_add]
      exact hradius _ _
    · filter_upwards [nhdsWithin_le_nhds hev, Icc_mem_nhdsGE (show (0 : ℝ) < 3 / 10 by norm_num)]
        with u hu hu'
      have hball : slicePoint (ballCurve (1 - Bordism.endTime b u)) = (1 - u) • (y : E3) := by
        rw [hyp, ← map_smul]
        congr 1
        fin_cases b <;> simp [Bordism.endTime]
        · rw [ballCurve_of_ge (by linarith [hu'.2])]
          simp
        · rw [ballCurve_of_le hu'.2]
          simp
      refine (congrArg outside ?_).trans (hradius (h u) y)
      rw [hu, ← hball]
      exact (hcur _ (EmbeddedRibbonGraph.mapsTo_one_sub
        (Bordism.endTime_mem ⟨hu'.1, hu'.2.trans (by norm_num)⟩))).1
  obtain ⟨f, hf, η, hη, -, hA, hP⟩ := hM.exists_adapted hin fun j ↦ j.elim0
  refine ⟨(M.rescale hf).shrinkCollars hη, outside ∘ ι,
    hcap.trans ((DecoratedCobordism.isDiffeomorphic_rescale _ _).trans
      ((M.rescale hf).isDiffeomorphic_withCollars (M.bordism.areCollars_shrink hη))),
    hc0, hP, hA, fun y ↦ ?_, fun y ↦ ?_,
    ?_, ?_⟩
  · refine Eq.trans (congrArg (outside ∘ ι)
      (congrFun (Bordism.inFace_withCollars (M.bordism.areCollars_shrink hη)) y)) ?_
    exact (congrArg outside (hout y)).trans (hface y)
  · have hnear : ∀ᶠ p : UnitSphere 2 × EuclideanHalfSpace 1 in 𝓝 (y, 0),
        halfLineCoord p.2 < η / 8 :=
      (contMDiff_halfLineCoord (n := 1)).continuous.comp continuous_snd |>.continuousAt.eventually
        (eventually_lt_nhds (by simpa using (show (0 : ℝ) < η / 8 by linarith)))
    filter_upwards [hnear] with p hp
    show outside (ι (X.bordism.outCollar (p.1, shrinkCoord η p.2))) = _
    rw [shrinkCoord_of_le hη hp.le, hcol]
    simp only [RadialCollar.halfCollar, RadialCollar.collarMap, zero_add]
    exact hradius _ _
  · refine (congrArg (outside ∘ ι '' ·) ((M.graph.image_rescale hf).trans
      (EmbeddedRibbonGraph.image_reverseWith _ _ _))).trans ?_
    refine (image_comp outside ι X.graph.image).trans ?_
    rw [himg]
    ext v
    constructor
    · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨1 - s, EmbeddedRibbonGraph.mapsTo_one_sub hs, rfl⟩, ?_⟩
      rw [shellCap_eq, sub_sub_cancel, outside_slicePoint (fun e ↦ by
        simpa [e] using (im_ballCurve_pos hs).ne')
        (by rw [norm_ballCurve hs]; linarith [(RoundPants.bend_mem hs).1])]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hs := EmbeddedRibbonGraph.mapsTo_one_sub ht
      refine ⟨_, ⟨_, ⟨1 - t, hs, rfl⟩, rfl⟩, ?_⟩
      rw [shellCap_eq, outside_slicePoint (fun e ↦ by
        simpa [e] using (im_ballCurve_pos hs).ne')
        (by rw [norm_ballCurve hs]; linarith [(RoundPants.bend_mem hs).1])]
  · rintro q ⟨e, t, ht, -, rfl⟩
    obtain rfl : e = Sum.inr i₀ := hedge e
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have hs := EmbeddedRibbonGraph.mapsTo_one_sub ht'
    obtain ⟨hp, hv⟩ := hcur _ hs
    refine ⟨t, ht', ?_, hcolour, 1, mem_Ioi.2 one_pos, ?_⟩
    · show outside (ι (X.graph.curve (Sum.inr i₀) (1 - t))) = _
      rw [hp, shellCap_eq, outside_slicePoint (fun e ↦ by
        simpa [e] using (im_ballCurve_pos hs).ne')
        (by rw [norm_ballCurve hs]; linarith [(RoundPants.bend_mem hs).1])]
    · refine (one_smul ℝ _).trans ?_
      rw [slicePoint_deriv_shellCap ht']
      show differential (collarModel 2) (𝓡 3) (outside ∘ ι) (X.graph.curve (Sum.inr i₀) (1 - t))
        ((X.graph.reverseEdges hc0).velocity (Sum.inr i₀) t) = _
      rw [show ((X.graph.reverseEdges hc0).velocity (Sum.inr i₀) t :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          -X.graph.velocity (Sum.inr i₀) (1 - t) from
        X.graph.mfderivWithin_edge_one_sub i₀ ht',
        DecoratedCobordism.differential_comp_planar hpl
          (fun y hy ↦ contDiffAt_outside (hn2 y hy))]
      rw [← hp, ← hv, ← map_neg]
      exact congrArg (fderiv ℝ outside _) (map_neg _ _)

end Canon.PantsShell

end
