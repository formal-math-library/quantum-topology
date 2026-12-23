import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.StraightFace
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StraightEnd
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Chords across a face

A face is crossed from one side to another by smooth embedded chords which start and end at any
given points of given half bands along the sides and run there along the fibres of the bands, at
every small speed. Outside given neighbourhoods of their ends they are straight in a given
parametrisation of the face by the disc.

## Main results

* `Canon.IdealTriangulation.exists_faceChord_near`
* `Canon.IdealTriangulation.exists_faceChord`
-/

noncomputable section

open Set Filter Metric Function Module
open scoped Manifold Topology ContDiff ComplexConjugate

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- The differentials of a face are injective inside the triangle. -/
lemma injective_mfderiv_face (f : Fin T.numFaces) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ stdTriangleInterior) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) w) := by
  set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) w
  exact MarkedSurface.injective_of_isPositiveFrame (A := A.toLinearMap)
    (u := EuclideanSpace.single 0 1) (v := EuclideanSpace.single 1 1)
    (fun z => ⟨z 0, z 1, by ext i; fin_cases i <;> simp⟩) (T.face_positive f w hw)

/-- A path of a face along a line of the disc is smooth where it runs inside. -/
lemma exists_hasMFDerivAt_face_line {f : Fin T.numFaces} {F : ℂ → EuclideanSpace ℝ (Fin 2)}
    (him : F '' ball 0 1 = stdTriangleInterior) (hd : ContDiffOn ℝ ∞ F (ball 0 1))
    (hdF : ∀ z ∈ ball (0 : ℂ) 1, Bijective (fderiv ℝ F z)) {ζ v : ℂ} (hv : v ≠ 0) {u : ℝ}
    (hu : ζ + u • v ∈ ball (0 : ℂ) 1) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => T.face f (F (ζ + t • v))) u ∧
      ∃ L, HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (fun t : ℝ => T.face f (F (ζ + t • v))) u L ∧ L 1 ≠ 0 := by
  set w := F (ζ + u • v)
  have hw : w ∈ stdTriangleInterior := him ▸ mem_image_of_mem _ hu
  have hF : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (T.face f) w :=
    (T.face_contMDiffOn f).contMDiffAt (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hw)
  have hFc := hd.contDiffAt (isOpen_ball.mem_nhds hu)
  have hline : HasDerivAt (fun t : ℝ => ζ + t • v) v u := by
    simpa using ((hasDerivAt_id u).smul_const v).const_add ζ
  have hlc : ContDiffAt ℝ ∞ (fun t : ℝ => ζ + t • v) u :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hG : HasDerivAt (fun t : ℝ => F (ζ + t • v)) (fderiv ℝ F (ζ + u • v) v) u :=
    (hFc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hline
  refine ⟨hF.comp u (hFc.comp u hlc).contMDiffAt, _,
    (hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp u hG.hasFDerivAt.hasMFDerivAt, ?_⟩
  intro h0
  refine hv ((hdF _ hu).1 (((T.injective_mfderiv_face f hw) ?_).trans (map_zero _).symm))
  exact ((congrArg _ (one_smul ℝ _).symm).trans h0).trans (map_zero _).symm

/-- Near an end of a chord of the disc the chord can be changed so that it starts along the fibre
of the band, at any small speed, without leaving a given neighbourhood of the end. -/
lemma exists_chordStart {f : Fin T.numFaces} {m : Fin 3} (B : T.HalfBand (f, m))
    {F : ℂ → EuclideanSpace ℝ (Fin 2)} (hi : InjOn F (closedBall 0 1))
    (him : F '' ball 0 1 = stdTriangleInterior) {s : ℝ} {ζ v : ℂ} (hζ : ‖ζ‖ = 1)
    (hG : ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
      Bijective (fderiv ℝ G ζ) ∧
      ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ B.lift (G w) = F w)
    (hv : (v * conj ζ).re ≠ 0) (hline : ∀ u ∈ Ioo (0 : ℝ) 1, ζ + u • v ∈ ball (0 : ℂ) 1) :
    ∃ δ₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ U ∈ 𝓝 (F ζ), ∃ δ ∈ Ioo 0 δ₁, ∃ κ₀ > (0 : ℝ),
      ∀ κ ∈ Ioc 0 κ₀, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        ContinuousOn γ (Icc 0 δ₁) ∧ InjOn γ (Icc 0 δ₁) ∧ (∀ u ∈ Icc 0 δ, γ u ∈ U) ∧
        γ 0 ∈ stdTriangleSide m ∧ (∀ u ∈ Ioc 0 δ₁, γ u ∈ stdTriangleInterior) ∧
        (∀ u ∈ Icc δ δ₁, γ u = F (ζ + u • v)) ∧
        (∀ᶠ u in 𝓝[≥] (0 : ℝ), γ u = B.lift (s, κ * u)) ∧
        ∀ u ∈ Icc 0 δ₁, ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 2) ∞ (T.face f ∘ γ) (Icc 0 δ₁) u ∧
          ∃ L, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (T.face f ∘ γ) (Icc 0 δ₁) u L ∧ L 1 ≠ 0 := by
  obtain ⟨G, hGev, hGζ, hGb, hev⟩ := hG
  have hGs : ContDiffAt ℝ ∞ G ζ := hGev.self_of_nhds
  set ℓ : ℝ → ℂ := fun u => ζ + u • v with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ0 : ℓ 0 = ζ := by simp [ℓ]
  have hℓd : HasDerivAt ℓ v 0 := by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
  have hmem : ∀ u ∈ Ico (0 : ℝ) 1, ℓ u ∈ closedBall (0 : ℂ) 1 := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · simp [ℓ, hζ]
    · exact ball_subset_closedBall (hline u ⟨h, hu.2⟩)
  -- the path read in the band
  obtain ⟨δ₀, hδ₀, hδ₀q⟩ : ∃ δ₀ ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Icc 0 δ₀,
      0 ≤ (G (ℓ u)).2 ∧ B.lift (G (ℓ u)) = F (ℓ u) ∧ ContDiffAt ℝ ∞ G (ℓ u) := by
    have h1 : Tendsto ℓ (𝓝[≥] (0 : ℝ)) (𝓝[closedBall 0 1] ζ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hℓ0 ▸ (hℓc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ico_mem_nhdsGE zero_lt_one] with u hu using hmem u hu
    obtain ⟨r, hr, hsub⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1
      ((h1.eventually (hev.and (eventually_nhdsWithin_of_eventually_nhds hGev))))
    refine ⟨min r (1 / 4), ⟨lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun u hu => ?_⟩
    obtain ⟨⟨a, b⟩, c⟩ := hsub ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    exact ⟨a, b, c⟩
  set q : ℝ → ℝ × ℝ := G ∘ ℓ with hq
  have hq0 : q 0 = (s, 0) := by simp [q, hℓ0, hGζ]
  have hqI : ContDiffOn ℝ ∞ q (Icc 0 δ₀) := fun u hu =>
    ((hδ₀q u hu).2.2.comp u
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
  -- it leaves the edge upwards
  set D := fderiv ℝ G ζ
  have hqd : HasDerivWithinAt (fun u => (q u).2) (D v).2 (Icc 0 δ₀) 0 := by
    have h : HasDerivAt q (D v) 0 :=
      (hℓ0.symm ▸ (hGs.differentiableAt (by simp)).hasFDerivAt :
        HasFDerivAt G D (ℓ 0)).comp_hasDerivAt
        0 hℓd
    exact (hasFDerivAt_snd.comp_hasDerivAt 0 h).hasDerivWithinAt
  have htan : (D (ζ * Complex.I)).2 = 0 := by
    set w : ℝ → ℂ := fun θ => ζ * Complex.exp ((θ : ℂ) * Complex.I)
    have hw : ∀ θ, ‖w θ‖ = 1 := fun θ => by simp [w, hζ, Complex.norm_exp_ofReal_mul_I]
    have hwd : HasDerivAt w (ζ * Complex.I) 0 := by
      have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
      simpa [w] using (h0.cexp).const_mul ζ
    have hw0 : w 0 = ζ := by simp [w]
    have hd' : HasDerivAt (fun θ => (G (w θ)).2) (D (ζ * Complex.I)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        ((hw0.symm ▸ (hGs.differentiableAt (by simp)).hasFDerivAt :
          HasFDerivAt G D (w 0)).comp_hasDerivAt 0 hwd)
    refine hd'.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have ht : Tendsto w (𝓝 0) (𝓝[closedBall 0 1] ζ) := tendsto_nhdsWithin_iff.2
      ⟨hw0 ▸ hwd.continuousAt.tendsto, Eventually.of_forall fun θ => by simp [hw θ]⟩
    filter_upwards [ht.eventually hev] with θ hθ
    refine le_antisymm (not_lt.1 fun hpos => ?_) hθ.1
    obtain ⟨z, hz, hzw⟩ := him.symm.subset (hθ.2 ▸ (B.lift_mem_sector hpos).1)
    have := hi (ball_subset_closedBall hz) (by simp [hw θ]) hzw
    simp [this, hw θ] at hz
  have hdec : ∀ z : ℂ, z = (z * conj ζ).re • ζ + (z * conj ζ).im • (ζ * Complex.I) := fun z => by
    have h1 : conj ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
    calc z = (z * conj ζ) * ζ := by rw [mul_assoc, h1, mul_one]
      _ = _ := by
        conv_lhs => rw [← Complex.re_add_im (z * conj ζ)]
        simp only [Complex.real_smul]
        ring
  have hval : ∀ z, (D z).2 = (z * conj ζ).re * (D ζ).2 := fun z => by
    conv_lhs => rw [hdec z, map_add, map_smul, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, htan, mul_zero, add_zero]
  have hne : (D v).2 ≠ 0 := by
    rw [hval]
    refine mul_ne_zero hv fun h0 => ?_
    obtain ⟨z, hz⟩ := hGb.2 (0, 1)
    have := hval z
    simp [D, hz, h0] at this
  have hnn : 0 ≤ (D v).2 := by
    have := (hasDerivWithinAt_iff_tendsto_slope.1 hqd)
    have hb : (𝓝[Icc 0 δ₀ \ {0}] (0 : ℝ)).NeBot := by
      rw [Icc_sdiff_left]; exact left_nhdsWithin_Ioc_neBot hδ₀.1
    refine ge_of_tendsto this ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field, show (q 0).2 = 0 by rw [hq0]]
    exact div_nonneg (by simpa [q] using (hδ₀q u hu.1).1) (by simpa using hu.1.1)
  have hd0 : 0 < derivWithin (fun u => (q u).2) (Icc 0 δ₀) 0 := by
    rw [hqd.derivWithin (uniqueDiffOn_Icc hδ₀.1 0 (left_mem_Icc.2 hδ₀.1.le))]
    exact hnn.lt_of_ne hne.symm
  obtain ⟨δ₁, hδ₁, hQ⟩ := exists_straightStart hδ₀.1 hqI hq0 hd0
  refine ⟨δ₁, ⟨hδ₁.1, hδ₁.2.trans_lt hδ₀.2⟩, fun U hU => ?_⟩
  have h0 : B.lift (s, 0) = F ζ := by
    have := (hδ₀q 0 (left_mem_Icc.2 hδ₀.1.le)).2.1
    rwa [hℓ0, hGζ] at this
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1
    ((B.continuousOn_lift (s, 0) (le_refl (0 : ℝ) :)).preimage_mem_nhdsWithin (h0.symm ▸ hU))
  obtain ⟨δ, hδ, κ₀, hκ₀, hQκ⟩ := hQ ε hε
  refine ⟨δ, hδ, κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨Q, hQs, hQ0, hQ1, hbox, hclimb, hmono⟩ := hQκ κ hκ
  have hz : Q 0 = (s, 0) := by simpa using hQ0 0 (div_nonneg hδ.1.le (by norm_num))
  have hnn' : ∀ u ∈ Icc 0 δ₁, 0 ≤ (Q u).2 := fun u hu => by
    have := hmono.monotoneOn (left_mem_Icc.2 hδ₁.1.le) hu hu.1
    simpa [hz] using this
  have hQc : ContinuousOn Q (Icc 0 δ₁) := hQs.continuousOn.mono Icc_subset_Iic_self
  refine ⟨fun u => B.lift (Q u), B.continuousOn_lift.comp hQc hnn', fun u hu t ht e => ?_,
    fun u hu => ?_, ?_, fun u hu => ?_, fun u hu => ?_, ?_, fun u hu => ?_⟩
  · exact hmono.injOn hu ht (congrArg Prod.snd (B.injOn_lift (hnn' u hu) (hnn' t ht) e))
  · obtain ⟨h1, h2⟩ := hbox u hu
    have h3 := hnn' u ⟨hu.1, hu.2.trans hδ.2.le⟩
    refine hεU ⟨?_, h3⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg h3]
    exact ⟨h1, h2⟩
  · show B.lift (Q 0) ∈ _
    rw [hz]
    exact B.lift_mem_side s
  · refine (B.lift_mem_sector ?_).1
    have := hmono (left_mem_Icc.2 hδ₁.1.le) ⟨hu.1.le, hu.2⟩ hu.1
    simpa [hz] using this
  · show B.lift (Q u) = _
    rw [hQ1 u hu.1]
    exact (hδ₀q u ⟨hδ.1.le.trans hu.1, hu.2.trans hδ₁.2⟩).2.1
  · filter_upwards [Ico_mem_nhdsGE (show (0 : ℝ) < δ / 3 by linarith [hδ.1])] with u hu
    rw [hQ0 u hu.2.le]
  · have heq : EqOn (T.face f ∘ fun u => B.lift (Q u)) (B.toFun ∘ Q) (Icc 0 δ₁) := fun t ht =>
      B.face_lift (hnn' t ht)
    have hQm : MapsTo Q (Icc 0 δ₁) {z : ℝ × ℝ | 0 ≤ z.2} := hnn'
    have hQw : ContDiffWithinAt ℝ ∞ Q (Icc 0 δ₁) u := (hQs.mono Icc_subset_Iic_self) u hu
    refine ⟨((B.contMDiffOn _ (hnn' u hu)).comp u hQw.contMDiffWithinAt hQm).congr
      (fun t ht => heq ht) (heq hu), ?_⟩
    have hd1 := (hQw.differentiableWithinAt (by simp)).hasDerivWithinAt
    refine ⟨_, (((B.contMDiffOn _ (hnn' u hu)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp u
      hd1.hasFDerivWithinAt.hasMFDerivWithinAt hQm).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht => heq ht) (heq hu), fun hL => ?_⟩
    have hQ' : derivWithin Q (Icc 0 δ₁) u = 0 := by
      refine (B.injective_mfderivWithin (Q u) (hnn' u hu)) ?_
      exact ((congrArg _ (one_smul ℝ _).symm).trans hL).trans (map_zero _).symm
    have h2 : HasDerivWithinAt (fun t => (Q t).2) (derivWithin Q (Icc 0 δ₁) u).2 (Icc 0 δ₁) u :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u hd1
    have := hclimb u hu
    rw [h2.derivWithin (uniqueDiffOn_Icc hδ₁.1 u hu), hQ'] at this
    simp at this

/-- A point of the middle line of a half band comes from the rim in a parametrisation of the
triangle by the disc. -/
lemma exists_rimPoint_lift {f : Fin T.numFaces} {F : ℂ → EuclideanSpace ℝ (Fin 2)}
    (him : F '' ball 0 1 = stdTriangleInterior) (hcl : F '' closedBall 0 1 = stdTriangle)
    {m : Fin 3} (B : T.HalfBand (f, m)) (s : ℝ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ F ζ = B.lift (s, 0) := by
  obtain ⟨ζ, hζ, e⟩ := hcl.symm.subset (stdTriangleSide_subset m (B.lift_mem_side s))
  refine ⟨ζ, le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun h => ?_), e⟩
  exact disjoint_left.1 (T.edge_face_disjoint (T.side f m) f)
    ((T.face_side f m).mapsTo (B.lift_mem_side s))
    ⟨_, him ▸ mem_image_of_mem F (mem_ball_zero_iff.2 h), congrArg (T.face f) e⟩

/-- In a straightened face two points of sides are joined, at every small speed, by a chord that
starts and ends along the fibres of the bands and is straight outside given neighbourhoods of its
ends. -/
theorem exists_faceChord_near {f : Fin T.numFaces} (B : ∀ m : Fin 3, T.HalfBand (f, m))
    {F : ℂ → EuclideanSpace ℝ (Fin 2)} (hc : ContinuousOn F (closedBall 0 1))
    (hi : InjOn F (closedBall 0 1)) (him : F '' ball 0 1 = stdTriangleInterior)
    (hd : ContDiffOn ℝ ∞ F (ball 0 1)) (hdF : ∀ z ∈ ball (0 : ℂ) 1, Bijective (fderiv ℝ F z))
    (hG : ∀ m s ζ, ‖ζ‖ = 1 → F ζ = (B m).lift (s, 0) → ∃ G : ℂ → ℝ × ℝ,
      (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧ Bijective (fderiv ℝ G ζ) ∧
      ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ (B m).lift (G w) = F w)
    {a b : Fin 3} {sa sb : ℝ} {ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (hFζ : F ζ = (B a).lift (sa, 0)) (hFη : F η = (B b).lift (sb, 0)) (hne : ζ ≠ η)
    {Wa Wb : Set (EuclideanSpace ℝ (Fin 2))} (hWa : Wa ∈ 𝓝 (F ζ)) (hWb : Wb ∈ 𝓝 (F η)) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 ∈ stdTriangleSide a ∧
      γ 1 ∈ stdTriangleSide b ∧ (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ stdTriangleInterior) ∧
      (∀ᶠ u in 𝓝[≥] (0 : ℝ), γ u = (B a).lift (sa, κ * u)) ∧
      (∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = (B b).lift (sb, κ * (1 - u))) ∧
      ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (T.face f ∘ γ) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        ∃ L, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (T.face f ∘ γ) (Icc 0 1) u L ∧ L 1 ≠ 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ Wa ∨ γ u ∈ Wb ∨ γ u = F (ζ + u • (η - ζ)) := by
  have hre : (η * conj ζ).re < 1 := by
    by_contra! h
    refine hne ?_
    have hn : ‖η * conj ζ‖ = 1 := by simp [hζ, hη]
    have h1 : (η * conj ζ).re = 1 := le_antisymm (hn ▸ Complex.re_le_norm _) h
    have h2 : (η * conj ζ).im = 0 := by
      have := Complex.sq_norm (η * conj ζ)
      rw [hn, Complex.normSq_apply, h1] at this
      simpa using this
    have h3 : η * conj ζ = 1 := Complex.ext h1 h2
    calc ζ = η * conj ζ * ζ := by rw [h3, one_mul]
      _ = η := by
        rw [mul_assoc, mul_comm (conj ζ), Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
        simp
  have hself : ∀ z : ℂ, ‖z‖ = 1 → (z * conj z).re = 1 := fun z hz => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hva : ((η - ζ) * conj ζ).re ≠ 0 := by
    rw [sub_mul, Complex.sub_re, hself ζ hζ]; linarith
  have hvb : ((ζ - η) * conj η).re ≠ 0 := by
    have : (ζ * conj η).re = (η * conj ζ).re := by simp [Complex.mul_re]; ring
    rw [sub_mul, Complex.sub_re, hself η hη, this]; linarith
  have hball : ∀ {z w : ℂ}, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w → ∀ u ∈ Ioo (0 : ℝ) 1,
      z + u • (w - z) ∈ ball (0 : ℂ) 1 := fun {z w} hz hw h u hu => by
    rw [← interior_closedBall _ (one_ne_zero (α := ℝ))]
    refine (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset (by simp [hz])
      (by simp [hw]) h ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, ?_⟩
    simp only [sub_smul, one_smul, smul_sub]
    abel
  obtain ⟨δa, hδa, hA⟩ := exists_chordStart (B a) hi him hζ
    (hG a sa ζ hζ hFζ) hva (hball hζ hη hne)
  obtain ⟨δb, hδb, hB⟩ := exists_chordStart (B b) hi him hη
    (hG b sb η hη hFη) hvb (hball hη hζ hne.symm)
  set Γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => F (ζ + u • (η - ζ)) with hΓ
  have hflip : ∀ u : ℝ, η + (1 - u) • (ζ - η) = ζ + u • (η - ζ) := fun u => by
    simp only [sub_smul, one_smul, smul_sub]; abel
  have hΓmem : ∀ u ∈ Icc (0 : ℝ) 1, ζ + u • (η - ζ) ∈ closedBall (0 : ℂ) 1 := fun u hu => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
    · simp [hζ]
    · simp [hη]
    · exact ball_subset_closedBall (hball hζ hη hne u h)
  have hΓc : ContinuousOn Γ (Icc 0 1) :=
    hc.comp (by fun_prop : Continuous fun u : ℝ => ζ + u • (η - ζ)).continuousOn hΓmem
  have hΓi : InjOn Γ (Icc 0 1) := fun u hu t ht e => by
    have := add_left_cancel (hi (hΓmem u hu) (hΓmem t ht) e)
    exact smul_left_injective ℝ (sub_ne_zero.2 hne.symm) this
  -- the ends are kept apart from each other and from the rest
  have hFne : F ζ ≠ F η := fun e => hne (hi (by simp [hζ]) (by simp [hη]) e)
  obtain ⟨Ua, Ub, hUa, hUb, haU, hbU, hdis⟩ := t2_separation hFne
  have haK : F ζ ∉ Γ '' Icc δa 1 := by
    rintro ⟨u, hu, e⟩
    have e' : Γ u = Γ 0 := by simpa [Γ] using e
    have := hΓi ⟨hδa.1.le.trans hu.1, hu.2⟩ (left_mem_Icc.2 zero_le_one) e'
    linarith [hu.1, hδa.1]
  have hbK : F η ∉ Γ '' Icc 0 (1 - δb) := by
    rintro ⟨u, hu, e⟩
    have e' : Γ u = Γ 1 := by simpa [Γ] using e
    have := hΓi ⟨hu.1, hu.2.trans (by linarith [hδb.1])⟩ (right_mem_Icc.2 zero_le_one) e'
    linarith [hu.2, hδb.1]
  have hKc : ∀ {x y : ℝ}, 0 ≤ x → y ≤ 1 → IsClosed (Γ '' Icc x y) := fun hx hy =>
    (isCompact_Icc.image_of_continuousOn (hΓc.mono (Icc_subset_Icc hx hy))).isClosed
  obtain ⟨da, hda, κa, hκa, hA'⟩ := hA _ (inter_mem (inter_mem (hUa.mem_nhds haU) hWa)
    ((hKc hδa.1.le le_rfl).isOpen_compl.mem_nhds haK))
  obtain ⟨db, hdb, κb, hκb, hB'⟩ := hB _ (inter_mem (inter_mem (hUb.mem_nhds hbU) hWb)
    ((hKc le_rfl (by linarith [hδb.1] : 1 - δb ≤ 1)).isOpen_compl.mem_nhds hbK))
  refine ⟨min κa κb, lt_min hκa hκb, fun κ hκ => ?_⟩
  obtain ⟨γa, hac, hai, haU', ha0, haint, haeq, haev, has⟩ :=
    hA' κ ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩
  obtain ⟨γb, hbc, hbi, hbU', hb0, hbint, hbeq, hbev, hbs⟩ :=
    hB' κ ⟨hκ.1, hκ.2.trans (min_le_right _ _)⟩
  have h₁ := hδa.2
  have h₂ := hδb.2
  have h₃ := hda.2
  have h₄ := hdb.2
  have h₅ := hda.1
  have h₆ := hdb.1
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u =>
    if u ≤ δa then γa u else if 1 - δb ≤ u then γb (1 - u) else Γ u with hγ
  have hγa : ∀ u ≤ δa, γ u = γa u := fun u hu => if_pos hu
  have hγb : ∀ u, 1 - δb ≤ u → γ u = γb (1 - u) := fun u hu => by
    simp only [hγ]; rw [if_neg (by linarith), if_pos hu]
  have hγm : ∀ u ∈ Icc da (1 - db), γ u = Γ u := fun u hu => by
    simp only [hγ]
    split_ifs with h h'
    · exact haeq u ⟨hu.1, h⟩
    · rw [hbeq (1 - u) ⟨by linarith [hu.2], by linarith⟩, hflip]
    · rfl
  have hγU : (∀ u ∈ Icc 0 da, γ u ∈ Ua ∩ Wa ∩ (Γ '' Icc δa 1)ᶜ) ∧
      ∀ u ∈ Icc (1 - db) 1, γ u ∈ Ub ∩ Wb ∩ (Γ '' Icc 0 (1 - δb))ᶜ := by
    constructor <;> intro u hu
    · rw [hγa u (hu.2.trans h₃.le)]
      exact haU' u hu
    · rw [hγb u (by linarith [hu.1])]
      exact hbU' (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  -- an end is disjoint from everything after its box
  have hsepA : ∀ u ∈ Icc 0 da, ∀ t ∈ Icc δa 1, γ u ≠ γ t := fun u hu t ht e => by
    obtain ⟨h, h'⟩ := hγU.1 u hu
    by_cases htb : 1 - db ≤ t
    · exact disjoint_left.1 hdis h.1 (e ▸ (hγU.2 t ⟨htb, ht.2⟩).1.1)
    · exact h' ⟨t, ht, ((e.trans (hγm t ⟨by linarith [ht.1], by linarith⟩))).symm⟩
  have hsepB : ∀ u ∈ Icc (1 - db) 1, ∀ t ∈ Icc 0 (1 - δb), γ u ≠ γ t := fun u hu t ht e => by
    obtain ⟨h, h'⟩ := hγU.2 u hu
    by_cases hta : t ≤ da
    · exact disjoint_left.1 hdis (e ▸ (hγU.1 t ⟨ht.1, hta⟩).1.1) h.1
    · exact h' ⟨t, ht, ((e.trans (hγm t ⟨by linarith, by linarith [ht.2]⟩))).symm⟩
  have hinj : InjOn γ (Icc 0 1) := by
    intro u hu t ht e
    wlog hle : u ≤ t generalizing u t
    · exact (this ht hu e.symm (by linarith)).symm
    rcases le_or_gt u da with h | h
    · rcases le_or_gt t δa with h' | h'
      · rw [hγa u (hle.trans h'), hγa t h'] at e
        exact hai ⟨hu.1, hle.trans h'⟩ ⟨ht.1, h'⟩ e
      · exact absurd e (hsepA u ⟨hu.1, h⟩ t ⟨h'.le, ht.2⟩)
    rcases le_or_gt (1 - db) t with h' | h'
    · rcases le_or_gt (1 - δb) u with h'' | h''
      · rw [hγb u h'', hγb t (h''.trans hle)] at e
        have := hbi ⟨by linarith [hu.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩ e
        linarith
      · exact absurd e.symm (hsepB t ⟨h', ht.2⟩ u ⟨hu.1, h''.le⟩)
    · rw [hγm u ⟨h.le, by linarith⟩, hγm t ⟨by linarith, h'.le⟩] at e
      exact hΓi hu ht e
  -- locally the chord is one of three paths
  have hloc : ∀ u ∈ Icc (0 : ℝ) 1, u < δa ∨ 1 - δb < u ∨ u ∈ Ioo da (1 - db) := fun u hu => by
    by_cases hu1 : u < δa
    · exact .inl hu1
    by_cases hu2 : 1 - δb < u
    · exact .inr (.inl hu2)
    exact .inr (.inr ⟨by linarith, by linarith⟩)
  have hsm : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousWithinAt γ (Icc 0 1) u ∧
      ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 2) ∞ (T.face f ∘ γ) (Icc 0 1) u ∧
      ∃ L, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (T.face f ∘ γ) (Icc 0 1) u L ∧ L 1 ≠ 0 := by
    intro u hu
    rcases hloc u hu with h | h | h
    · have hI : Icc 0 δa ∈ 𝓝[Icc 0 1] u :=
        mem_nhdsWithin.2 ⟨Iio δa, isOpen_Iio, h, fun t ht => ⟨ht.2.1, ht.1.le⟩⟩
      have hev' : γ =ᶠ[𝓝[Icc 0 1] u] γa := mem_of_superset hI fun t ht => hγa t ht.2
      obtain ⟨hs, L, hL, hL1⟩ := has u ⟨hu.1, h.le⟩
      exact ⟨((hac u ⟨hu.1, h.le⟩).mono_of_mem_nhdsWithin hI).congr_of_eventuallyEq hev'
          (hγa u h.le),
        (hs.mono_of_mem_nhdsWithin hI).congr_of_eventuallyEq
          (hev'.fun_comp (T.face f)) (congrArg (T.face f) (hγa u h.le)),
        L, (hL.mono_of_mem_nhdsWithin hI).congr_of_eventuallyEq
          (hev'.fun_comp (T.face f)) (congrArg (T.face f) (hγa u h.le)), hL1⟩
    · set σ : ℝ → ℝ := fun t => 1 - t
      have hσm : MapsTo σ (Icc (1 - δb) 1) (Icc 0 δb) := fun t ht =>
        ⟨by simp [σ]; linarith [ht.2], by simp [σ]; linarith [ht.1]⟩
      have hσu : σ u ∈ Icc 0 δb := hσm ⟨h.le, hu.2⟩
      have hI : Icc (1 - δb) 1 ∈ 𝓝[Icc 0 1] u :=
        mem_nhdsWithin.2 ⟨Ioi (1 - δb), isOpen_Ioi, h, fun t ht => ⟨le_of_lt ht.1, ht.2.2⟩⟩
      have hev' : γ =ᶠ[𝓝[Icc 0 1] u] γb ∘ σ := mem_of_superset hI fun t ht => hγb t ht.1
      obtain ⟨hs, L, hL, hL1⟩ := hbs (σ u) hσu
      have hσd : HasDerivWithinAt σ (-1) (Icc (1 - δb) 1) u :=
        ((hasDerivAt_id u).const_sub 1).hasDerivWithinAt
      have hσs : ContDiff ℝ ∞ σ := contDiff_const.sub contDiff_id
      refine ⟨(((hbc (σ u) hσu).comp hσs.continuous.continuousWithinAt hσm)
          |>.mono_of_mem_nhdsWithin hI).congr_of_eventuallyEq hev' (hγb u h.le),
        ((hs.comp u hσs.contDiffAt.contDiffWithinAt.contMDiffWithinAt hσm).mono_of_mem_nhdsWithin hI
          |>.congr_of_eventuallyEq (hev'.fun_comp (T.face f))
            (congrArg (T.face f) (hγb u h.le))),
        _, ((hL.comp u hσd.hasFDerivWithinAt.hasMFDerivWithinAt hσm).mono_of_mem_nhdsWithin
          hI).congr_of_eventuallyEq (hev'.fun_comp (T.face f))
            (congrArg (T.face f) (hγb u h.le)), fun h0 => hL1 ?_⟩
      have h0' : L (-1) = 0 := (congrArg L (one_smul ℝ (-1 : ℝ)).symm).trans h0
      exact (neg_eq_zero.1 ((map_neg L 1).symm.trans h0'))
    · have hev' : γ =ᶠ[𝓝 u] Γ :=
        mem_of_superset (Ioo_mem_nhds h.1 h.2) fun t ht => hγm t ⟨ht.1.le, ht.2.le⟩
      have hin : ζ + u • (η - ζ) ∈ ball (0 : ℂ) 1 :=
        hball hζ hη hne u ⟨by linarith [h.1], by linarith [h.2]⟩
      obtain ⟨hs, L, hL, hL1⟩ := exists_hasMFDerivAt_face_line (T := T) (f := f) him hd hdF
        (sub_ne_zero.2 hne.symm) hin
      exact ⟨(((hd.contDiffAt (isOpen_ball.mem_nhds hin)).continuousAt.comp
          (g := F) (f := fun t : ℝ => ζ + t • (η - ζ)) (by fun_prop)).congr
          hev'.symm).continuousWithinAt,
        (hs.congr_of_eventuallyEq (hev'.fun_comp (T.face f))).contMDiffWithinAt,
        L, (hL.congr_of_eventuallyEq (hev'.fun_comp (T.face f))).hasMFDerivWithinAt, hL1⟩
  refine ⟨γ, fun u hu => (hsm u hu).1, hinj, ?_, ?_, fun u hu => ?_, ?_, ?_,
    fun u hu => (hsm u hu).2.1, fun u hu => (hsm u hu).2.2, fun u hu => ?_⟩
  · rw [hγa 0 hδa.1.le]; exact ha0
  · rw [hγb 1 (by linarith [hδb.1]), sub_self]; exact hb0
  · rcases hloc u (Ioo_subset_Icc_self hu) with h | h | h
    · rw [hγa u h.le]; exact haint u ⟨hu.1, h.le⟩
    · rw [hγb u h.le]; exact hbint _ ⟨by linarith [hu.2], by linarith⟩
    · rw [hγm u (Ioo_subset_Icc_self h)]
      exact him ▸ mem_image_of_mem F (hball hζ hη hne u hu)
  · filter_upwards [haev, Ico_mem_nhdsGE hδa.1] with u hu hu'
    rw [hγa u hu'.2.le, hu]
  · have ht : Tendsto (fun u : ℝ => 1 - u) (𝓝[≤] 1) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto' _ _ (sub_self 1)).mono_left
          nhdsWithin_le_nhds
      · exact sub_nonneg.2 (mem_Iic.1 hu)
    filter_upwards [ht.eventually hbev,
      Ioc_mem_nhdsLE (by linarith [hδb.1] : 1 - δb < (1 : ℝ))] with u hu hu'
    rw [hγb u hu'.1.le, hu]
  · rcases le_or_gt u da with h | h
    · exact .inl (hγU.1 u ⟨hu.1, h⟩).1.2
    rcases le_or_gt (1 - db) u with h' | h'
    · exact .inr (.inl (hγU.2 u ⟨h', hu.2⟩).1.2)
    · exact .inr (.inr (hγm u ⟨h.le, h'.le⟩))

/-- A face is crossed from one side to another by a chord that starts and ends at given points of
given half bands along the fibres, at every small speed: an embedded path of the triangle, inside
between its ends, whose image in the surface is smooth and immersed up to the ends. -/
theorem exists_faceChord (f : Fin T.numFaces) (B : ∀ m : Fin 3, T.HalfBand (f, m)) {a b : Fin 3}
    (hab : a ≠ b) (sa sb : ℝ) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 ∈ stdTriangleSide a ∧
      γ 1 ∈ stdTriangleSide b ∧ (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ stdTriangleInterior) ∧
      (∀ᶠ u in 𝓝[≥] (0 : ℝ), γ u = (B a).lift (sa, κ * u)) ∧
      (∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = (B b).lift (sb, κ * (1 - u))) ∧
      ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (T.face f ∘ γ) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        ∃ L, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (T.face f ∘ γ) (Icc 0 1) u L ∧ L 1 ≠ 0 := by
  obtain ⟨F, hc, hi, him, hcl, hd, hdF, hG⟩ := T.exists_straightFace f B
  obtain ⟨ζ, hζ, hFζ⟩ := exists_rimPoint_lift him hcl (B a) sa
  obtain ⟨η, hη, hFη⟩ := exists_rimPoint_lift him hcl (B b) sb
  have hne : ζ ≠ η := fun e => hab (by
    refine eq_of_mem_side_of_mem_closedSector ((B a).lift_mem_side sa) ?_
    rw [← hFζ, e, hFη]
    exact (B b).lift_mem_closedSector le_rfl)
  obtain ⟨κ₀, hκ₀, hγ⟩ := exists_faceChord_near B hc hi him hd (fun z hz => (hdF z hz).1) hG hζ hη
    hFζ hFη hne (Wa := univ) (Wb := univ) univ_mem univ_mem
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := hγ κ hκ
  exact ⟨γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

end IdealTriangulation

end Canon
