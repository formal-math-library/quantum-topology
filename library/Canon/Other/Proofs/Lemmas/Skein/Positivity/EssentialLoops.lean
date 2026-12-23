import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CurveGraph
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Invariance
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The loops of laminations are not null-homotopic

A null-homotopic simple loop deforms to a small circle, so it would have the class `-2` and the
bracelet of the lamination made of it would be a multiple of that of the empty lamination.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_small_circle`;
* `Canon.MarkedSurface.IntegerLamination.not_isNullSegment_of_basis`.
-/

noncomputable section

open Set Function Metric Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Near a free point there is a diagram of one circle with class `-2`, without crossings and
null-homotopic. -/
theorem CurveDiagram.exists_small_circle (x : S.freePoints) :
    ∃ O : CurveDiagram S, O.numCurves = 1 ∧ (∀ i, O.isArc i = false) ∧ O.crossingPoints = ∅ ∧
      ClassicalSkeinAlgebra.mk O = -2 ∧ ∀ i, RunsIn x (O.curve i) univ ∧
        segmentValue x (O.curve i) 0 1 = 1 := by
  -- coordinates on a disc of free points
  set κ := PlaneCoords.chart x.1 (.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ r →
      z ∈ κ.target ∧ κ.invFun z ∈ S.freePoints := by
    have hpos : 0 < extChartAt (𝓡∂ 2) x.1 x.1 0 := by
      have h := (ModelWithCorners.isInteriorPoint_iff (I := 𝓡∂ 2) (x := x.1)).1 x.2.1
      have hsub := interior_mono ((extChartAt_target_subset_range (I := 𝓡∂ 2) x.1)) h
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at hsub
    have h1 : ∀ᶠ z in 𝓝 0, z ∈ κ.target := by
      filter_upwards [PlaneCoords.eventually_mem_target x.1 (.refl ℝ (EuclideanSpace ℝ (Fin 2))),
        ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) =>
          (z + extChartAt (𝓡∂ 2) x.1 x.1) 0).tendsto' 0 _ (by simp)).eventually
          (lt_mem_nhds hpos)] with z hz hz'
      exact hz hz'.le
    have h2 : κ.invFun ⁻¹' S.freePoints ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
      ((κ.contMDiffOn_invFun.continuousOn.continuousAt h1).preimage_mem_nhds
        (isOpen_freePoints.mem_nhds (by
          show κ.invFun 0 ∈ S.freePoints
          rw [PlaneCoords.chart_invFun_zero]; exact x.2)))
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem h1 h2)
    exact ⟨r, hr, fun z hz => hr' (mem_closedBall_zero_iff.2 hz)⟩
  have hinj : InjOn κ.invFun κ.target := κ.toPartialEquiv.symm.injOn
  set P : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    r • planePoint (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))
  have hP : ∀ t, ‖P t‖ = r := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hPd : ContDiff ℝ ∞ P := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [P] <;> fun_prop
  have hmem : ∀ t, P t ∈ κ.target ∧ κ.invFun (P t) ∈ S.freePoints := fun t =>
    hball _ (hP t).le
  set c : ℝ → S.carrier := κ.invFun ∘ P
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c :=
    contMDiffOn_univ.1 (PlaneCoords.contMDiffOn_symm_comp hPd.contDiffOn fun t _ => (hmem t).1)
  have hper : Periodic c 1 := fun t => by
    simp only [c, P, comp_apply, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hci : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k := by
    intro s t e
    have e' := smul_right_injective _ hr.ne' (hinj (hmem s).1 (hmem t).1 e)
    have hcos := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
    have hsin := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'
    simp at hcos hsin
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
    refine ⟨-k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
    push_cast
    linarith
  have hvel : ∀ t, curveVelocityWithin S false c t ≠ 0 := fun t => by
    have hd : HasDerivAt P (deriv P t) t := (hPd.differentiable (by simp) t).hasDerivAt
    refine PlaneCoords.velocity_ne_zero (κ := κ) (v := deriv P t) hc.contMDiffOn (mem_univ t)
      (κ.map_target (hmem t).1)
      (hd.hasDerivWithinAt.congr (fun s _ => κ.right_inv (hmem s).1) (κ.right_inv (hmem t).1)) ?_
    intro h0
    have hx : HasDerivAt (fun u => Real.cos (2 * Real.pi * u)) _ t :=
      ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
    have hy : HasDerivAt (fun u => Real.sin (2 * Real.pi * u)) _ t :=
      ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
    have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt t hd)
    have h2 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt t hd)
    rw [h0, map_zero] at h1 h2
    have e1 := (hx.const_mul r).unique (h1.congr_of_eventuallyEq (.of_forall fun u => by simp [P]))
    have e2 := (hy.const_mul r).unique (h2.congr_of_eventuallyEq (.of_forall fun u => by simp [P]))
    simp [hr.ne', Real.pi_ne_zero] at e1 e2
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    simp [e1, e2] at this
  let O : CurveDiagram S :=
    { numCurves := 1
      isArc := fun _ => false
      curve := fun _ => c
      isTransverse := ⟨fun _ _ => hper, fun _ => hc.contMDiffOn, fun _ t _ => hvel t,
        fun _ h => by simp at h, fun _ t _ => (hmem t).2,
        fun i j s _ t _ e hne => absurd ⟨Subsingleton.elim i j, hci s t e⟩ hne,
        fun i j _ r _ s _ _ _ e _ => .inl ⟨Subsingleton.elim i j, hci r s e⟩,
        fun _ _ h => by simp at h⟩ }
  have hcl : O.IsCrossingless := fun i j s _ t _ e => ⟨Subsingleton.elim i j, hci s t e⟩
  refine ⟨O, rfl, fun _ => rfl, CurveDiagram.crossingPoints_eq_empty_iff.2 hcl, ?_, fun _ => ?_⟩
  · -- the circle bounds the disc
    set g : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => r • planePoint z.re z.im
    have hg : ∀ z : closedBall (0 : ℂ) 1, ‖g z‖ ≤ r := fun z => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      refine mul_le_of_le_one_right hr.le ?_
      have hz := mem_closedBall_zero_iff.1 z.2
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq] using hz
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hf : Topology.IsEmbedding fun z : closedBall (0 : ℂ) 1 => κ.invFun (g z) := by
      refine ((κ.contMDiffOn_invFun.continuousOn.comp_continuous ?_ fun z =>
        (hball _ (hg z)).1).isClosedEmbedding fun z w e => ?_).isEmbedding
      · exact ((Canon.continuous_planePoint Complex.continuous_re Complex.continuous_im).comp
          continuous_subtype_val).const_smul r
      · have e' := smul_right_injective _ hr.ne' (hinj (hball _ (hg z)).1 (hball _ (hg w)).1 e)
        exact Subtype.ext (Complex.ext
          (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e')
          (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'))
    have himg : O.image = (fun z : closedBall (0 : ℂ) 1 => κ.invFun (g z)) ''
        {z | ‖(z : ℂ)‖ = 1} := by
      refine (iUnion_const (ι := Fin 1) (O.component (0 : Fin 1))).trans ?_
      show c '' univ = _
      ext y
      constructor
      · rintro ⟨t, -, rfl⟩
        refine ⟨⟨Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I), ?_⟩, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
        · exact Complex.norm_exp_ofReal_mul_I _
        · simp [c, P, g, Complex.exp_re, Complex.exp_im]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Complex.arg z / (2 * Real.pi), trivial, ?_⟩
        simp only [c, P, g, comp_apply]
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
        have h0 : (z : ℂ) ≠ 0 := fun h => by simp [h] at hz
        simp only [mem_ofPred_eq] at hz
        rw [Complex.cos_arg h0, Complex.sin_arg, hz, div_one, div_one]
    rw [ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_zero (D' := CurveDiagram.empty S)
      ⟨_, hf, himg.ge, fun y hy => ?_, ?_, ?_, ?_⟩,
      ClassicalSkeinAlgebra.mk_empty_eq_one, mul_one]
    · rw [himg, disjoint_image_iff hf.injective, disjoint_left]
      exact fun z h1 h2 => (ne_of_lt (show ‖(z : ℂ)‖ < 1 from h1)) h2
    · convert Set.ncard_empty (α := S.carrier)
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨z, -, rfl⟩, hm⟩
      exact (hball _ (hg z)).2.2 hm
    · rw [CurveDiagram.image_empty, himg, Set.sdiff_self]
    · obtain ⟨z, -, rfl⟩ := hy; exact (hball _ (hg z)).2
  · -- the circle shrinks to the point
    show RunsIn x c univ ∧ segmentValue x c 0 1 = 1
    have hu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ‖u • P t‖ ≤ r := fun u hu t => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, hP]
      exact mul_le_of_le_one_left hr.le hu.2
    set H : ℝ → ℝ → S.carrier := fun u t => κ.invFun (u • P t)
    have hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ univ) :=
      κ.contMDiffOn_invFun.continuousOn.comp (f := fun p : ℝ × ℝ => p.1 • P p.2)
        (continuous_fst.smul (hPd.continuous.comp continuous_snd)).continuousOn
        fun p hp => (hball _ (hu p.1 hp.1 p.2)).1
    have hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ (univ : Set ℝ), H u t ∈ S.freePoints :=
      fun u h t _ => (hball _ (hu u h t)).2
    have e0 : H 0 = fun _ => x.1 := funext fun t => by
      simp only [H, zero_smul]; exact PlaneCoords.chart_invFun_zero _ _
    have e1 : H 1 = c := funext fun t => by simp [H, c]
    have hr0 : RunsIn x (H 0) univ := by
      rw [e0]
      exact ⟨continuousOn_const, fun _ _ => ⟨x.2, Joined.refl _⟩⟩
    have hr1 : RunsIn x c univ :=
      e1 ▸ RunsIn.of_family hH hU hr0 (right_mem_Icc.2 zero_le_one)
    have h := isConj_segmentValue_of_homotopy
      (hH.mono (prod_mono_right (subset_univ (uIcc (0 : ℝ) 1))))
      (fun u h t _ => hU u h t trivial) (hr0.mono (subset_univ _))
      (fun u _ => by simp [H, P, Real.cos_two_pi, Real.sin_two_pi])
    rw [segmentValue_of_const (hr0.mono (subset_univ _)) (fun t _ => by simp only [e0]), e1,
      isConj_one_right] at h
    exact ⟨hr1, h⟩

namespace IntegerLamination

/-- A loop of a lamination is not null-homotopic, if the bracelets form a basis. -/
theorem not_isNullSegment_of_basis
    (b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S))
    (hb : ∀ μ, b (Quot.mk _ μ) = μ.bracelet) (μ : IntegerLamination S) (i : Fin μ.numCurves)
    (hi : μ.isArc i = false) : ¬IsNullSegment S.freePoints (μ.curve i) 0 1 := by
  intro hnull
  set A := μ.single i
  have hA : A.IsCrossingless := fun p q s hs t ht e =>
    ⟨Subsingleton.elim (α := Fin 1) p q, (μ.isIrreducible.1 i i s hs t ht e).2⟩
  have hin : ∀ t, t ∈ innerDomain (μ.isArc i) := fun t => by rw [hi]; trivial
  set x : S.freePoints := ⟨μ.curve i 0, μ.isTransverse.mem_freePoints (hin 0)⟩
  obtain ⟨O, hn, hO, hOc, hOmk, hOv⟩ := CurveDiagram.exists_small_circle x
  have hrun : RunsIn x (μ.curve i) univ :=
    μ.runsIn_curve isPreconnected_univ (fun t _ => hin t) (mem_univ 0) (Joined.refl _)
  have hdef : A.Deforms O := by
    refine CurveDiagram.Deforms.of_segmentValue (finCongr hn.symm)
      (fun j => (hO _).trans hi.symm) (fun j _ => ?_) fun j hj =>
        absurd (hi.symm.trans hj) (by simp)
    refine ⟨x, hrun, (hOv _).1, ?_⟩
    show IsConj (segmentValue x (μ.curve i) 0 1) _
    rw [hnull.segmentValue_eq_one (hrun.mono (subset_univ _)), (hOv _).2]
  have hAm : ClassicalSkeinAlgebra.mk A = -2 := by
    have h := hdef.signedClass_eq
    rwa [A.signedClass_eq_mk (subset_empty_iff.1 ((CurveDiagram.nullCrossings_subset A).trans
        (CurveDiagram.crossingPoints_eq_empty_iff.2 hA).le)),
      O.signedClass_eq_mk (subset_empty_iff.1 ((CurveDiagram.nullCrossings_subset O).trans hOc.le)),
      hOmk] at h
  let μ₁ : IntegerLamination S :=
    { toCurveDiagram := A
      isIrreducible := ⟨hA, fun _ => μ.isIrreducible.2 i⟩
      weight := fun _ => 1
      weight_pos := fun _ => one_pos
      not_isotopic := fun p q h => absurd (Subsingleton.elim (α := Fin 1) p q) h }
  let μ₀ : IntegerLamination S :=
    { toCurveDiagram := CurveDiagram.empty S
      isIrreducible := ⟨fun p => p.elim0, fun p => p.elim0⟩
      weight := fun p => p.elim0
      weight_pos := fun p => p.elim0
      not_isotopic := fun p => p.elim0 }
  have h1 : μ₁.bracelet = -2 := by
    rw [bracelet, classicalProduct]
    refine (Fin.prod_univ_one _).trans ?_
    show aeval (ClassicalSkeinAlgebra.mk A)
      (bif μ.isArc i then X ^ 1 else Chebyshev.C ℤ (1 : ℕ)) = -2
    simp [hi, hAm]
  have h0 : μ₀.bracelet = 1 := by
    rw [bracelet, classicalProduct]
    have : IsEmpty (Fin μ₀.numCurves) := Fin.isEmpty'
    exact Fintype.prod_empty _
  have hne : Quot.mk _ μ₁ ≠ (Quot.mk _ μ₀ : Quot (IntegerLamination.IsIsotopic (S := S))) := by
    intro h
    have h' := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h)
    suffices hnum : ∀ {p q : IntegerLamination S}, p.IsIsotopic q → p.numCurves = q.numCurves from
      absurd (hnum h') one_ne_zero
    intro p q hpq
    induction hpq with
    | rel p q h => obtain ⟨-, e, -⟩ := h; simpa using Fintype.card_congr e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have heq : b (Quot.mk _ μ₁) = (-2 : ℤ) • b (Quot.mk _ μ₀) := by
    rw [hb, hb, h1, h0]; simp
  have := congrArg (fun v => b.repr v (Quot.mk _ μ₁)) heq
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
  simp at this

end IntegerLamination

end Canon.MarkedSurface
