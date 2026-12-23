/-
Seam discs in given neighbourhoods and in the second glueing of a pair which commutes.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleDiscs

/-!
# Seam discs of commuting glueings

Discs with coordinates about a seam shrink into any neighbourhoods of the two points.  For two
glueings at disjoint pairs of points made in either order, such discs of the second pair give
those of the second glueing after the first: the discs over them, with the coordinates lifted
through the collapse of the other order.  So these discs are those of a handle.

## Main results

* `FarTopology.ConformalBlocks.SeamDiscs.exists_range_subset`: small seam discs.
* `FarTopology.ConformalBlocks.SeamDiscs.exists_of_isCommuting`: seam discs of the later glueing.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.SeamDiscs

open SeamDiscsExist

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'}

/-- The plane shrunk to the disc of radius `k`. -/
def contraction (k : ℝ) (z : ℂ) : ℂ :=
  k • (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z

/-- The coordinates about a seam shrunk to the strip of width `k`. -/
def stripContraction (k : ℝ) (ζ : ℂ) : ℂ :=
  ⟨k * squeeze ζ.re, ζ.im⟩

theorem norm_contraction_lt {k : ℝ} (hk : 0 < k) (z : ℂ) : ‖contraction k z‖ < k := by
  rw [contraction, norm_smul, Real.norm_of_nonneg hk.le]
  have h := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at h
  exact mul_lt_of_lt_one_right hk h

theorem contraction_seamTurn (k : ℝ) (ζ : ℂ) :
    contraction k (seamTurn ζ) = seamTurn (stripContraction k ζ) := by
  simp only [contraction, seamTurn, stripContraction,
    univUnitBall_mul (Complex.norm_exp_ofReal_mul_I _), Complex.real_smul, Complex.ofReal_mul]
  ring

theorem contraction_neg_conj (k : ℝ) (z : ℂ) :
    contraction k (-starRingEnd ℂ z) = -starRingEnd ℂ (contraction k z) := by
  simp [contraction, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]

theorem hasFDerivAt_contraction (k : ℝ) :
    HasFDerivAt (contraction k) (k • ContinuousLinearMap.id ℝ ℂ) 0 :=
  hasFDerivAt_univUnitBall.const_smul k

theorem isLocalDiffeomorphAt_contraction {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (contraction k) z :=
  IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ (isLocalDiffeomorphAt_univUnitBall z)
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 k hk) : ℂ ≃L[ℝ] ℂ).toDiffeomorph.isLocalDiffeomorph
      _)

theorem isLocalDiffeomorphAt_stripContraction {k : ℝ} (hk : 0 < k) (ζ : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (stripContraction k) ζ ∧
      planeOrientation.PreservesAt planeOrientation (stripContraction k) ζ := by
  obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_squeeze ζ.re
  have he : stripContraction k = fun z : ℂ =>
      Complex.equivRealProdCLM.symm (k * squeeze z.re, z.im) := funext fun z =>
    Complex.ext (by simp [stripContraction]) (by simp [stripContraction])
  have hsm : ContDiff ℝ ∞ (stripContraction k) := by
    rw [he]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul (contDiff_squeeze.comp Complex.reCLM.contDiff)).prodMk
        Complex.imCLM.contDiff)
  let L : ℂ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (((k * d) • Complex.reCLM).prod Complex.imCLM)
  have hL : HasFDerivAt (stripContraction k) L ζ := by
    rw [he]
    exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp ζ
      (((hdd.const_mul k).comp_hasFDerivAt ζ Complex.reCLM.hasFDerivAt).prodMk
        Complex.imCLM.hasFDerivAt)
  have hdet : 0 < (L : ℂ →ₗ[ℝ] ℂ).det := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [L, LinearMap.toMatrix_apply, mul_pos hk hd]
  refine ⟨Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun y => hsm.contDiffAt) hL ?_,
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by rw [hL.fderiv]; exact hdet)⟩
  exact (LinearMap.equivOfDetNeZero _ hdet.ne').bijective

theorem isMarkedDisc_contraction {x : S.points} {P : ℂ → S.surface.carrier}
    (hP : IsMarkedDisc S x P) {k : ℝ} (hk : 0 < k) :
    IsMarkedDisc S x (P ∘ contraction k) ∧
      ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (P ∘ contraction k) 0 v : EuclideanSpace ℝ (Fin 2)) =
        k • (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 v : EuclideanSpace ℝ (Fin 2)) := by
  have h0 : contraction k 0 = 0 := by simp [contraction]
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P (contraction k 0) :=
    (hP.2.1 _).mdifferentiableAt (by simp)
  have hd : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (P ∘ contraction k) 0 v :
      EuclideanSpace ℝ (Fin 2)) = k • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 v := fun v => by
    rw [mfderiv_comp 0 hPd (hasFDerivAt_contraction k).differentiableAt.mdifferentiableAt, h0,
      mfderiv_eq_fderiv, (hasFDerivAt_contraction k).fderiv]
    exact map_smul (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0) k v
  obtain ⟨hne, hray⟩ := hP.2.2.2.2.1
  refine ⟨⟨(congrArg P h0).trans hP.1, fun z =>
    (isLocalDiffeomorphAt_contraction hk.ne' z).comp (K := 𝓡 2) (P := S.surface.carrier)
      (hP.2.1 _),
    fun z w h => OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (smul_right_injective ℂ hk.ne' (hP.2.2.1 h)), ?_,
    ⟨by rw [hd]; exact smul_ne_zero hk.ne' hne, ?_⟩,
    fun y hy => hP.2.2.2.2.2 y (range_comp_subset_range _ _ hy)⟩, hd⟩
  · exact (h0.symm ▸ hP.2.2.2.1).comp
      (preservesAt_of_hasFDerivAt_smul hk.ne' (hasFDerivAt_contraction k)) hPd
      (hasFDerivAt_contraction k).differentiableAt.mdifferentiableAt
  · rw [← hray]
    refine (ray_eq_iff _ _).2 ?_
    rw [hd]
    exact SameRay.sameRay_pos_smul_left _ hk

/-- **Seam discs in given neighbourhoods of the two points.** -/
theorem exists_range_subset (K : SeamDiscs G) {U V : Set S.surface.carrier}
    (hU : U ∈ 𝓝 (p : S.surface.carrier)) (hV : V ∈ 𝓝 (q : S.surface.carrier)) :
    ∃ K' : SeamDiscs G, range K'.P ⊆ U ∧ range K'.Q ⊆ V := by
  obtain ⟨hP, hQ, hd, hc⟩ := K.isGlueingDiscs
  have hnear : K.P ⁻¹' U ∩ K.Q ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
    inter_mem (hP.continuous.continuousAt.preimage_mem_nhds (hP.1 ▸ hU))
      (hQ.continuous.continuousAt.preimage_mem_nhds (hQ.1 ▸ hV))
  obtain ⟨k, hk, hball⟩ := Metric.mem_nhds_iff.1 hnear
  obtain ⟨hP', dP⟩ := isMarkedDisc_contraction hP hk
  obtain ⟨hQ', dQ⟩ := isMarkedDisc_contraction hQ hk
  have hmem : ∀ z, contraction k z ∈ ball (0 : ℂ) k := fun z =>
    mem_ball_zero_iff.2 (norm_contraction_lt hk z)
  refine ⟨{
    P := K.P ∘ contraction k
    Q := K.Q ∘ contraction k
    coord := K.coord ∘ stripContraction k
    isGlueingDiscs := ⟨hP', hQ', hd.mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _), fun z h₁ h₂ => ?_⟩
    regular_coord := fun ζ => (isLocalDiffeomorphAt_stripContraction hk ζ).1.comp (K := 𝓡 2)
      (P := S'.surface.carrier) (K.regular_coord _)
    preserves_coord := fun ζ => (K.preserves_coord _).comp
      (isLocalDiffeomorphAt_stripContraction hk ζ).2 ((K.regular_coord _).mdifferentiableAt
        (by simp)) ((isLocalDiffeomorphAt_stripContraction hk ζ).1.mdifferentiableAt (by simp))
    coord_mem_seam := fun ζ h => K.coord_mem_seam _ (by simp [stripContraction, h, squeeze])
    exists_coord_eq := fun u => ?_
    collapse_pos := fun ζ h => ?_
    collapse_neg := fun ζ h => ?_
    exp_eq_of_coord_eq := fun ζ ζ' h h' e =>
      K.exp_eq_of_coord_eq (stripContraction k ζ) (stripContraction k ζ')
      (by simp [stripContraction, h, squeeze]) (by simp [stripContraction, h', squeeze]) e },
    range_subset_iff.2 fun z => (hball (hmem z)).1,
    range_subset_iff.2 fun z => (hball (hmem z)).2⟩
  · have n₁ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) K.P 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
      rw [dP, h, smul_zero] at h₁
      exact h₁ rfl
    have n₂ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) K.Q 0 (starRingEnd ℂ z) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
      fun h => by
        rw [dQ, h, smul_zero] at h₂
        exact h₂ rfl
    refine ((congrArg c ((ray_eq_iff h₁ n₁).2 ?_)).trans (hc z n₁ n₂)).trans
      ((ray_eq_iff n₂ h₂).2 ?_)
    · rw [dP]
      exact SameRay.sameRay_pos_smul_left (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)) _ hk
    · rw [dQ]
      exact SameRay.sameRay_pos_smul_right (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)) _ hk
  · obtain ⟨θ, hθ⟩ := K.exists_coord_eq u
    refine ⟨θ, Eq.trans (congrArg K.coord ?_) hθ⟩
    exact Complex.ext (by simp [stripContraction, squeeze]) (by simp [stripContraction])
  · simp only [comp_apply, contraction_seamTurn]
    exact K.collapse_pos _ (mul_pos hk (squeeze_pos h))
  · simp only [comp_apply, contraction_neg_conj, contraction_seamTurn]
    exact K.collapse_neg _ (mul_neg_of_pos_of_neg hk (squeeze_neg h))

variable {S₁ S₂ S₁₂ : MarkedSurface} {a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
  {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}

/-- **Seam discs of the later glueing**: the discs over seam discs of the second pair are seam
discs after the first glueing. -/
theorem exists_of_isCommuting (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) (K : SeamDiscs G₂)
    {P Q : ℂ → S₁.surface.carrier} (hd : IsGlueingDiscs d₁ P Q)
    (hP : ∀ z, G₁.collapse (P z) = K.P z ∧ P z ∉ range G₁.seam)
    (hQ : ∀ z, G₁.collapse (Q z) = K.Q z ∧ Q z ∉ range G₁.seam) :
    ∃ K' : SeamDiscs G₁₂, K'.P = P ∧ K'.Q = Q := by
  obtain ⟨hap, haq, hbp, hbq⟩ := h.points_ne
  obtain ⟨hKP, hKQ, -, -⟩ := K.isGlueingDiscs
  -- the coordinates avoid the points of the other pair
  have havoid : ∀ ζ, K.coord ζ ∈
      ({(p₂ : S₂.surface.carrier), (q₂ : S₂.surface.carrier)}ᶜ : Set _) := by
    intro ζ hm
    have key : ∀ (y : S₂.points) (x : S.points), G₂.collapse y = x → (x : S.surface.carrier) ≠ a →
        (x : S.surface.carrier) ≠ b → K.coord ζ ≠ y := by
      intro y x hx ha hb e
      rcases lt_trichotomy ζ.re 0 with hr | hr | hr
      · have e' := K.collapse_neg ζ hr
        rw [e, hx] at e'
        exact hb (congrArg Subtype.val (hKQ.2.2.2.2.2 x ⟨_, e'.symm⟩))
      · exact ((G₂.mem_points_iff _).1 y.2).1 (e ▸ K.coord_mem_seam ζ hr)
      · have e' := K.collapse_pos ζ hr
        rw [e, hx] at e'
        exact ha (congrArg Subtype.val (hKP.2.2.2.2.2 x ⟨_, e'.symm⟩))
    rcases hm with e | e
    exacts [key p₂ p h.collapse_p hap.symm hbp.symm e, key q₂ q h.collapse_q haq.symm hbq.symm e]
  choose g hg hgc using fun ζ => G₂₁.bijOn_collapse.surjOn (havoid ζ)
  have hgloc : ∀ ζ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g ζ := fun ζ =>
    G₂₁.isLocalDiffeomorphAt_lift (K.regular_coord ζ) (Eventually.of_forall hg)
      (Eventually.of_forall hgc)
  -- off the axis the point is off the last seam and lies over the disc
  have hoff : ∀ ζ (R : ℂ → S.surface.carrier) (R' : ℂ → S₁.surface.carrier) (w : ℂ),
      (∀ z, G₁.collapse (R' z) = R z ∧ R' z ∉ range G₁.seam) →
      G₂.collapse (K.coord ζ) = R w → R w ≠ a → G₁₂.collapse (g ζ) = R' w := by
    intro ζ R R' w hR e hne
    have h12 : g ζ ∉ range G₁₂.seam := fun hm => by
      have hm' := h.collapse_mem_seam hm
      rw [hgc, G₂.mem_range_seam_iff, e] at hm'
      exact hne hm'
    have h1 : G₁₂.collapse (g ζ) ∉ range G₁.seam := fun hm =>
      hg ζ ((h.collapse_mem_seam_iff h12).1 hm)
    refine G₁.bijOn_collapse.injOn h1 (hR w).2 ?_
    rw [h.collapse_comp _ h12 h1, hgc, e, (hR w).1]
  have hseam : ∀ ζ : ℂ, ζ.re = 0 → g ζ ∈ range G₁₂.seam := fun ζ hr =>
    (h.symm.collapse_mem_seam_iff (hg ζ)).1 (by rw [hgc]; exact K.coord_mem_seam ζ hr)
  have hturn : ∀ ζ : ℂ, ζ.re ≠ 0 → seamTurn ζ ≠ 0 := fun ζ hr e => by
    simpa [norm_seamTurn, hr] using congrArg norm e
  refine ⟨{
    P := P
    Q := Q
    coord := g
    isGlueingDiscs := hd
    regular_coord := hgloc
    preserves_coord := fun ζ => ?_
    coord_mem_seam := hseam
    exists_coord_eq := fun u => ?_
    collapse_pos := fun ζ hr => ?_
    collapse_neg := fun ζ hr => ?_
    exp_eq_of_coord_eq := fun ζ ζ' hr hr' e => K.exp_eq_of_coord_eq ζ ζ' hr hr'
      (by rw [← hgc ζ, ← hgc ζ', e]) }, rfl, rfl⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (G₂₁.preservesAt_collapse _ (hg ζ)) ?_
      ((G₂₁.contMDiffAt_collapse (hg ζ)).mdifferentiableAt (by simp))
      ((hgloc ζ).mdifferentiableAt (by simp))
    rw [show G₂₁.collapse ∘ g = K.coord from funext hgc]
    exact K.preserves_coord ζ
  · obtain ⟨v, hv⟩ := h.collapse_mem_seam ⟨u, rfl⟩
    obtain ⟨θ, hθ⟩ := K.exists_coord_eq v
    refine ⟨θ, G₂₁.bijOn_collapse.injOn (hg _) (h.notMem_range_seam ⟨u, rfl⟩) ?_⟩
    rw [hgc, hθ, hv]
  · exact hoff ζ K.P P _ hP (K.collapse_pos ζ hr) fun e =>
      hturn ζ hr.ne' (hKP.2.2.1 (e.trans hKP.1.symm))
  · refine hoff ζ K.Q Q _ hQ (K.collapse_neg ζ hr) fun e => ?_
    exact disjoint_left.1 K.isGlueingDiscs.2.2.1 ⟨0, hKP.1⟩ ⟨_, e⟩

end FarTopology.ConformalBlocks.SeamDiscs

end
