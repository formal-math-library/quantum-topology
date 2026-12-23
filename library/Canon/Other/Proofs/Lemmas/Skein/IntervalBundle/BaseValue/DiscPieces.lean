import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Definition
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeBasic
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs

/-!
# The shadow of a link over a disc of a window

Seen in the coordinates of a window, a link without crossing over the unit disc consists of arcs
between the points of the rim and of circles, and each circle bounds a disc in the surface.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

variable (W : FibreWindow I o p) {L : FramedLink J M}

/-- The plane coordinate of the shadow of a component in a window, as a complex number. -/
def shadowCoord (L : FramedLink J M) (i : Fin L.numComponents) (t : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (planeProj (W.coord L i t))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The plane coordinate gives back the shadow. -/
lemma base_shadowCoord {i : Fin L.numComponents} {t : ℝ} (h : p (L.curve i t) ∈ range W.base) :
    W.base (Complex.equivRealProdCLM (W.shadowCoord L i t)) = p (L.curve i t) := by
  rw [shadowCoord, ContinuousLinearEquiv.apply_symm_apply, ← W.proj_space, W.space_coord L h]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The squared modulus of the plane coordinate is the squared distance from the axis. -/
lemma normSq_shadowCoord (i : Fin L.numComponents) (t : ℝ) :
    ‖W.shadowCoord L i t‖ ^ 2 = axisDistSq (W.coord L i t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [shadowCoord, axisDistSq, planeProj, sq]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The plane coordinate is smooth where the component runs over the window. -/
lemma contDiffAt_shadowCoord {i : Fin L.numComponents} {t : ℝ}
    (h : p (L.curve i t) ∈ range W.base) : ContDiffAt ℝ ∞ (W.shadowCoord L i) t :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp t
    (contDiff_planeProj.contDiffAt.comp t (W.contDiffAt_coord L h))

omit [IsManifold I ∞ F] in
/-- The plane coordinate moves where the shadow moves. -/
lemma deriv_shadowCoord_ne_zero (hp : Continuous p) (hE : Module.finrank ℝ E = 2)
    {i : Fin L.numComponents}
    {t : ℝ} (h : p (L.curve i t) ∈ range W.base) (hv : L.shadowVelocity I p i t ≠ 0) :
    deriv (W.shadowCoord L i) t ≠ 0 := by
  have hev : ∀ᶠ u in 𝓝 t, p (L.curve i u) ∈ range W.base :=
    (hp.comp (L.continuous_curve i)).continuousAt.eventually_mem
      ((W.isSurfaceWindow.isOpen_range hE).mem_nhds h)
  have hd : HasDerivAt (W.shadowCoord L i)
      (Complex.equivRealProdCLM.symm (deriv (fun u => planeProj (W.coord L i u)) t)) t :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_planeProj.contDiffAt.comp t (W.contDiffAt_coord L h)).differentiableAt
        (by simp)).hasDerivAt
  rw [hd.deriv]
  intro h0
  have hz : deriv (fun u => planeProj (W.coord L i u)) t = 0 :=
    Complex.equivRealProdCLM.symm.injective (h0.trans (map_zero _).symm)
  exact hv ((W.shadowVelocity_eq L hev).trans ((congrArg _ hz).trans (map_zero _)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Over the window equal plane coordinates mean equal shadows. -/
lemma shadowCoord_eq_iff {i j : Fin L.numComponents} {s t : ℝ}
    (hs : p (L.curve i s) ∈ range W.base) (ht : p (L.curve j t) ∈ range W.base) :
    W.shadowCoord L i s = W.shadowCoord L j t ↔ p (L.curve i s) = p (L.curve j t) := by
  rw [← W.base_shadowCoord hs, ← W.base_shadowCoord ht,
    W.isSurfaceWindow.2.1.eq_iff, Complex.equivRealProdCLM.injective.eq_iff]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point over the open unit disc. -/
lemma norm_shadowCoord_lt {i : Fin L.numComponents} {t : ℝ}
    (h : L.curve i t ∈ W.openTube 1) : ‖W.shadowCoord L i t‖ < 1 := by
  obtain ⟨q, hq, e⟩ := h
  have hc : W.coord L i t = q := by
    simp only [coord, ← e, leftInverse_invFun W.isPositiveEmbedding.1.injective q]
  have := W.normSq_shadowCoord (L := L) i t
  rw [hc] at this
  have h' : axisDistSq q < 1 ^ 2 := hq
  nlinarith [norm_nonneg (W.shadowCoord L i t)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point over the unit circle. -/
lemma norm_shadowCoord_rim {i : Fin L.numComponents} {t : ℝ}
    (h : L.curve i t ∈ W.rim L) : ‖W.shadowCoord L i t‖ = 1 := by
  obtain ⟨-, q, hq, e⟩ := h
  have hc : W.coord L i t = q := by
    simp only [coord, ← e, leftInverse_invFun W.isPositiveEmbedding.1.injective q]
  have := W.normSq_shadowCoord (L := L) i t
  rw [hc, show axisDistSq q = 1 from hq] at this
  nlinarith [norm_nonneg (W.shadowCoord L i t)]

variable [T2Space F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A component inside the open cylinder of a link without crossing bounds a disc over the unit
disc of the window. -/
theorem exists_disc_shadowRange (hc : L.shadowCrossings p = ∅) {i : Fin L.numComponents}
    (hi : range (L.curve i) ⊆ W.openTube 1) :
    ∃ f : Metric.closedBall (0 : ℂ) 1 → F, IsEmbedding f ∧ range f ⊆ W.closedDisc 1 ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = L.shadowRange p i := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hW : ∀ t, p (L.curve i t) ∈ range W.base := fun t =>
    W.proj_mem_range_of_mem_tube (W.openTube_subset_tube 1 (hi ⟨t, rfl⟩))
  have hper : Periodic (W.shadowCoord L i) 1 := fun t => by
    simp only [shadowCoord, W.periodic_coord L i t]
  let e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  let γ : Circle → ℂ := fun z => hper.lift (e z)
  have hγ : Continuous γ :=
    (show Continuous hper.lift from (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
      (continuous_iff_continuousAt.2 fun t =>
        (W.contDiffAt_shadowCoord (hW t)).continuousAt)).comp e.continuous
  have hinj : Injective γ := fun z w h => by
    refine e.injective ?_
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e z)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e w)
    simp only [γ, ← hs, ← ht, Periodic.lift_coe] at h ⊢
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i s t
      (FramedLink.injOn_of_shadowCrossings_eq_empty hc (FramedLink.mem_image_iff.2 ⟨i, s, rfl⟩)
        (FramedLink.mem_image_iff.2 ⟨i, t, rfl⟩) ((W.shadowCoord_eq_iff (hW s) (hW t)).1 h))
    rw [hk, AddCircle.coe_add]
    simp
  obtain ⟨P, hPc, hPi, hPγ, hPo, hPb, hPf⟩ := exists_jordan_disc_param hγ hinj
  have hγ1 : range γ ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e z)
    rw [mem_closedBall_zero_iff]
    simp only [γ, ← ht, Periodic.lift_coe]
    exact (W.norm_shadowCoord_lt (hi ⟨t, rfl⟩)).le
  have hP1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, P z ∈ Metric.closedBall 0 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact closure_subset_of_frontier_subset Metric.isBounded_closedBall
        (isPreconnected_compl_closedBall 0 1) hPo hPb (hPf ▸ hγ1)
        (subset_closure ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
    · exact hγ1 ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, (hPγ _).symm⟩
  let f : Metric.closedBall (0 : ℂ) 1 → F := fun z => W.base (Complex.equivRealProdCLM (P z))
  have hfc : Continuous f := W.isSurfaceWindow.1.continuous.comp
    (Complex.equivRealProdCLM.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hPc))
  have hfi : Injective f := fun a b h => Subtype.ext
    (hPi a.2 b.2 (Complex.equivRealProdCLM.injective (W.isSurfaceWindow.2.1 h)))
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 (hP1 z hz)
    show (Complex.equivRealProdCLM (P z)).1 ^ 2 + (Complex.equivRealProdCLM (P z)).2 ^ 2 ≤ 1 ^ 2
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at h1
    simpa [sq] using h1
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)
    refine ⟨t, ?_⟩
    show p (L.curve i t) = W.base (Complex.equivRealProdCLM (P z))
    rw [show P z = _ from hPγ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩]
    simp only [γ, ← ht, Periodic.lift_coe, W.base_shadowCoord (hW t)]
  · rintro _ ⟨t, rfl⟩
    refine ⟨⟨(e.symm (t : AddCircle (1 : ℝ)) : ℂ), ?_⟩, Circle.norm_coe _, ?_⟩
    · exact mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
    · simp only [f, hPγ, γ, e.apply_symm_apply, Periodic.lift_coe, W.base_shadowCoord (hW t)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A component inside the open cylinder of a link without crossing bounds a disc in the
surface. -/
theorem isDiscBoundary_shadowRange (hc : L.shadowCrossings p = ∅) {i : Fin L.numComponents}
    (hi : range (L.curve i) ⊆ W.openTube 1) : IsDiscBoundary (L.shadowRange p i) :=
  let ⟨f, hf, _, hfi⟩ := W.exists_disc_shadowRange hc hi
  ⟨f, hf, hfi⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point of a link over the closed disc lies on a circle there or is joined to a rim point. -/
theorem exists_isJoined_rim [T2Space M] (hp : Continuous p) {i : Fin L.numComponents} {t : ℝ}
    (ht : L.curve i t ∈ W.tube 1) (hi : ¬range (L.curve i) ⊆ W.openTube 1) :
    ∃ y ∈ W.rim L, W.IsJoined L y (L.curve i t) := by
  have hmem : L.curve i t ∈ L.image ∩ W.tube 1 := ⟨L.proj_band_mem_image i t, ht⟩
  by_cases hty : L.curve i t ∈ W.openTube 1
  swap
  · exact ⟨_, (W.rim_eq L).symm.subset ⟨hmem, hty⟩, mem_connectedComponentIn hmem⟩
  obtain ⟨_, ⟨t', rfl⟩, hout⟩ := not_subset.1 hi
  obtain ⟨t'', ⟨hlt, -⟩, he⟩ := (L.periodic_curve i).exists_mem_Ico one_pos t' t
  set S := {u | t ≤ u ∧ L.curve i u ∉ W.openTube 1}
  have hS : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    ((W.isOpen_openTube 1).preimage (L.continuous_curve i)).isClosed_compl
  have hne : S.Nonempty := ⟨t'', hlt, by rwa [← he]⟩
  have hbdd : BddBelow S := ⟨t, fun u hu => hu.1⟩
  obtain ⟨hu₀, hu₁⟩ : sInf S ∈ S := hS.csInf_mem hne hbdd
  set u := sInf S
  have hsub : L.curve i '' Icc t u ⊆ L.image ∩ W.tube 1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨L.proj_band_mem_image i v, ?_⟩
    have hcl : IsClosed (L.curve i ⁻¹' W.tube 1) :=
      (W.isClosed_tube hp 1).preimage (L.continuous_curve i)
    have hlt' : t < u := hu₀.lt_of_ne fun e => hu₁ (e ▸ hty)
    refine hcl.closure_subset_iff.2 (fun v (hv : v ∈ Ioo t u) =>
      W.openTube_subset_tube 1 (by_contra fun hn =>
      (csInf_le hbdd ⟨hv.1.le, hn⟩).not_gt hv.2)) ?_
    rwa [closure_Ioo hlt'.ne]
  have hu : L.curve i u ∈ W.rim L :=
    (W.rim_eq L).symm.subset ⟨hsub ⟨u, right_mem_Icc.2 hu₀, rfl⟩, hu₁⟩
  refine ⟨_, hu, ?_⟩
  exact (isPreconnected_Icc.image _ (L.continuous_curve i).continuousOn).subset_connectedComponentIn
    ⟨u, right_mem_Icc.2 hu₀, rfl⟩ hsub ⟨t, left_mem_Icc.2 hu₀, rfl⟩

end FibreWindow

end Canon
