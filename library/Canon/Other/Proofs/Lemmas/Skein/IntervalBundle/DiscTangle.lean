import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingChart

/-!
# The part of a link over a disc of a window

Where a link crosses the cylinder over the circle of radius one of a window transversally, its
part over the disc consists of arcs, which join the crossing points in pairs, and of whole
components. Two links that agree outside a smaller cylinder have the same crossing points.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The squared distance of a point of space from the vertical axis. -/
def axisDistSq (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- The squared distance from the axis is smooth. -/
lemma contDiff_axisDistSq : ContDiff ℝ ∞ axisDistSq := by
  unfold axisDistSq; fun_prop

namespace FibreWindow

variable (W : FibreWindow I o p)

/-- The open solid cylinder over the disc of radius `r` of a window. -/
def openTube (r : ℝ) : Set M := W.space '' {q | axisDistSq q < r ^ 2}

/-- The solid cylinder over the disc of radius `r` of a window. -/
def tube (r : ℝ) : Set M := W.space '' {q | axisDistSq q ≤ r ^ 2}

/-- The points of a link on the cylinder over the unit circle of a window. -/
def rim (L : FramedLink J M) : Set M := L.image ∩ W.space '' {q | axisDistSq q = 1}

/-- Two links agree outside the cylinder of radius `r`. -/
def AgreesOutside (r : ℝ) (L L' : FramedLink J M) : Prop :=
  L.support \ TotalSpace.proj ⁻¹' W.tube r = L'.support \ TotalSpace.proj ⁻¹' W.tube r

/-- The link meets the cylinder over the unit circle transversally. -/
def IsTransverseToRim (L : FramedLink J M) : Prop :=
  ∀ i t, L.curve i t ∈ W.rim L → deriv (fun u => axisDistSq (W.coord L i u)) t ≠ 0

/-- Two points are joined by the link inside the cylinder of radius one. -/
def IsJoined (L : FramedLink J M) (y z : M) : Prop :=
  z ∈ connectedComponentIn (L.image ∩ W.tube 1) y

/-- The number of components inside the open cylinder of radius one. -/
def discCircles (L : FramedLink J M) : ℕ := {i | range (L.curve i) ⊆ W.openTube 1}.ncard

/-- The part of the link over the unit disc has no crossing. -/
def IsSimpleOverDisc (L : FramedLink J M) : Prop := InjOn p (L.image ∩ W.tube 1)

/-- Two links join the points of the rim of the first in the same way. -/
def HasSamePairing (L L' : FramedLink J M) : Prop :=
  ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, W.IsJoined L y z ↔ W.IsJoined L' y z

/-- The open cylinder is open. -/
lemma isOpen_openTube (r : ℝ) : IsOpen (W.openTube r) :=
  W.isPositiveEmbedding.1.isOpenMap _ (isOpen_lt contDiff_axisDistSq.continuous continuous_const)

/-- The open cylinder lies in the closed one. -/
lemma openTube_subset_tube (r : ℝ) : W.openTube r ⊆ W.tube r :=
  image_mono fun q (hq : axisDistSq q < r ^ 2) => hq.le

/-- A cylinder lies over the window. -/
lemma proj_mem_range_of_mem_tube {r : ℝ} {y : M} (hy : y ∈ W.tube r) : p y ∈ range W.base := by
  obtain ⟨q, -, rfl⟩ := hy
  exact ⟨planeProj q, (W.proj_space q).symm⟩

/-- A point of a link in the window is on the rim if it has distance one from the axis. -/
lemma space_mem_rim_iff {L : FramedLink J M} {q : EuclideanSpace ℝ (Fin 3)}
    (h : W.space q ∈ L.image) : W.space q ∈ W.rim L ↔ axisDistSq q = 1 := by
  simp [rim, h, W.isPositiveEmbedding.1.injective.mem_set_image]

/-- The rim is the part of the link in the closed cylinder and not in the open one. -/
lemma rim_eq (L : FramedLink J M) : W.rim L = (L.image ∩ W.tube 1) \ W.openTube 1 := by
  ext y
  constructor
  · rintro ⟨hy, q, hq, rfl⟩
    refine ⟨⟨hy, q, by simpa using hq.le, rfl⟩, ?_⟩
    rintro ⟨q', hq', e⟩
    rw [W.isPositiveEmbedding.1.injective e] at hq'
    exact absurd hq' (by simpa using hq.ge)
  · rintro ⟨⟨hy, q, hq, rfl⟩, hn⟩
    refine ⟨hy, q, ?_, rfl⟩
    by_contra hne
    exact hn ⟨q, show axisDistSq q < 1 ^ 2 from lt_of_le_of_ne hq (by simpa using hne), rfl⟩

variable [T2Space F]

/-- The cylinders of a window are closed. -/
lemma isClosed_tube (hp : Continuous p) (r : ℝ) : IsClosed (W.tube r) := by
  have hset : W.tube r = p ⁻¹' (W.base '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2}) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨planeProj q, hq, (W.proj_space q).symm⟩
    · rintro ⟨z, hz, e⟩
      obtain ⟨q, rfl, -⟩ := W.exists_space_eq ⟨z, e⟩
      refine ⟨q, ?_, rfl⟩
      rw [← W.planeProj_eq e.symm] at hz
      exact hz
  rw [hset]
  refine ((Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ?_).image W.isSurfaceWindow.1.continuous).isClosed.preimage hp
  refine isBounded_iff_forall_norm_le.2 ⟨|r|, fun z (hz : z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2) => ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, ← sq_le_sq, ← sq_le_sq]
  constructor <;> nlinarith

omit [T2Space F] in
/-- Links that agree outside a smaller cylinder have the same points on the rim. -/
lemma AgreesOutside.rim_eq {r : ℝ} (hr : r ^ 2 < 1) {L L' : FramedLink J M}
    (h : W.AgreesOutside r L L') : W.rim L = W.rim L' := by
  suffices key : ∀ L L' : FramedLink J M, W.AgreesOutside r L L' → W.rim L ⊆ W.rim L' from
    (key L L' h).antisymm (key L' L h.symm)
  rintro L L' h y ⟨⟨z, hz, rfl⟩, q, hq, e⟩
  refine ⟨⟨z, (h.subset ⟨hz, ?_⟩).1, rfl⟩, q, hq, e⟩
  rintro ⟨q', hq', e'⟩
  rw [W.isPositiveEmbedding.1.injective (e'.trans e.symm)] at hq'
  exact absurd ((hq.symm.le).trans hq') (not_le.2 hr)

variable [T2Space M] {L : FramedLink J M} (hp : Continuous p) (hL : W.IsTransverseToRim L)
include hp hL

/-- From a point of the rim one piece of a component runs, forwards or backwards and over less than
one period, through the open cylinder to the rim, and this arc is the component of the point in the
cylinder. -/
theorem exists_rimArc {y : M} (hy : y ∈ W.rim L) :
    ∃ (i : Fin L.numComponents) (t₀ σ u₁ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < u₁ ∧ u₁ < 1 ∧
      L.curve i t₀ = y ∧ L.curve i (t₀ + σ * u₁) ∈ W.rim L ∧
      (∀ u ∈ Ioo 0 u₁, L.curve i (t₀ + σ * u) ∈ W.openTube 1) ∧
      connectedComponentIn (L.image ∩ W.tube 1) y =
        (fun u => L.curve i (t₀ + σ * u)) '' Icc 0 u₁ := by
  obtain ⟨i, t₀, rfl⟩ := FramedLink.mem_image_iff.1 hy.1
  -- the direction in which the link enters
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * deriv (fun u => axisDistSq (W.coord L i u)) t₀ < 0 := by
    rcases lt_or_gt_of_ne (hL i t₀ hy) with h | h
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · exact ⟨-1, .inr rfl, by simpa using h⟩
  set γ : ℝ → M := fun u => L.curve i (t₀ + σ * u) with hγ
  have hγc : Continuous γ := (L.continuous_curve i).comp (by fun_prop)
  have hrim : W.rim L = (L.image ∩ W.tube 1) \ W.openTube 1 := W.rim_eq L
  have hg : ∀ u, γ u ∈ W.rim L →
      HasDerivAt (fun v => axisDistSq (W.coord L i (t₀ + σ * v)))
        (σ * deriv (fun v => axisDistSq (W.coord L i v)) (t₀ + σ * u)) u := fun u hu => by
    have hd : DifferentiableAt ℝ (fun v => axisDistSq (W.coord L i v)) (t₀ + σ * u) :=
      (contDiff_axisDistSq.contDiffAt.comp _ (W.contDiffAt_coord L
        (W.proj_mem_range_of_mem_tube (hrim.subset hu).1.2))).differentiableAt (by simp)
    have := hd.hasDerivAt.comp u (((hasDerivAt_id u).const_mul σ).const_add t₀)
    simpa [comp_def, mul_comm] using this
  have hval : ∀ u, γ u ∈ W.rim L → axisDistSq (W.coord L i (t₀ + σ * u)) = 1 := fun u hu => by
    obtain ⟨-, q, hq, e⟩ := hu
    rwa [show W.coord L i (t₀ + σ * u) = q by
      simp only [coord]; rw [show L.curve i (t₀ + σ * u) = W.space q from e.symm,
        leftInverse_invFun W.isPositiveEmbedding.1.injective q]]
  have hspace : ∀ u, p (γ u) ∈ range W.base →
      W.space (W.coord L i (t₀ + σ * u)) = γ u := fun u => W.space_coord L
  -- near a point of the rim the function decides
  have hnear : ∀ u, γ u ∈ W.rim L → ∀ᶠ v in 𝓝 u,
      (γ v ∈ W.tube 1 ↔ axisDistSq (W.coord L i (t₀ + σ * v)) ≤ 1) ∧
      (γ v ∈ W.openTube 1 ↔ axisDistSq (W.coord L i (t₀ + σ * v)) < 1) := fun u hu => by
    have hev : ∀ᶠ v in 𝓝 u, γ v ∈ range W.space :=
      hγc.continuousAt.eventually_mem (W.isPositiveEmbedding.1.isOpen_range.mem_nhds
        (image_subset_range _ _ hu.2))
    filter_upwards [hev] with v hv
    have hv' : p (γ v) ∈ range W.base := by rwa [W.range_space] at hv
    constructor <;>
      rw [← hspace v hv'] <;>
        simp [tube, openTube, W.isPositiveEmbedding.1.injective.mem_set_image]
  have hy0 : γ 0 ∈ W.rim L := by simpa [hγ] using hy
  have hy1 : γ 1 ∈ W.rim L := by
    have : γ 1 = γ 0 := by
      rcases hσ with rfl | rfl
      · simpa [hγ] using L.periodic_curve i t₀
      · simpa [hγ, sub_eq_add_neg] using (L.periodic_curve i (t₀ + -1)).symm
    rw [this]; exact hy0
  set S : Set ℝ := {u | 0 < u ∧ γ u ∉ W.openTube 1}
  have hS1 : (1 : ℝ) ∈ S := ⟨one_pos, (hrim.subset hy1).2⟩
  have hSbd : BddBelow S := ⟨0, fun u hu => hu.1.le⟩
  set u₁ := sInf S
  -- it enters just after `0` and is still outside just before `1`
  have hdesc : ∀ u, γ u ∈ W.rim L → ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (σ * deriv (fun v => axisDistSq (W.coord L i v)) (t₀ + σ * u)) < 0 →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), γ (u + s * h) ∈ W.openTube 1 ∧ γ (u - s * h) ∉ W.tube 1 := by
    intro u hu s hs hneg
    have hd := (hg u hu).comp_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul s).const_add u)
      (by simp)
    have hsl : Tendsto (slope (fun h => axisDistSq (W.coord L i (t₀ + σ * (u + s * h)))) 0)
        (𝓝[≠] 0) (𝓝 (σ * deriv (fun v => axisDistSq (W.coord L i v)) (t₀ + σ * u) * s)) := by
      have := hd.tendsto_slope
      simpa [comp_def] using this
    have hlt := hsl.eventually (eventually_lt_nhds (show _ < (0 : ℝ) by linarith))
    have hp1 : Tendsto (fun h : ℝ => u + s * h) (𝓝[>] 0) (𝓝 u) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have hp2 : Tendsto (fun h : ℝ => u - s * h) (𝓝[>] 0) (𝓝 u) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have hright := hlt.filter_mono (nhdsWithin_mono (0 : ℝ) fun h (hh : 0 < h) => hh.ne')
    have hneg' : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
        eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => neg_ne_zero.2 hh.ne'⟩
    filter_upwards [hright, hneg'.eventually hlt, hp1.eventually (hnear u hu),
      hp2.eventually (hnear u hu), self_mem_nhdsWithin] with h h1 h2 h3 h4 (hh : 0 < h)
    have hu0 := hval u hu
    rw [slope_def_field] at h1 h2
    simp only [mul_zero, add_zero, sub_zero, hu0] at h1 h2
    rw [div_lt_iff₀ hh] at h1
    rw [div_lt_iff_of_neg (neg_neg_of_pos hh)] at h2
    simp only [mul_neg, zero_mul, neg_zero, ← sub_eq_add_neg] at h2
    refine ⟨h3.2.2 (by linarith), fun hm => ?_⟩
    have := h4.1.1 hm
    linarith
  have henter : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ W.openTube 1 ∧ γ (-h) ∉ W.tube 1 := by
    simpa [hγ] using hdesc 0 hy0 1 (.inl rfl) (by simpa using hσd)
  obtain ⟨ε, hε, hεin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 henter
  have hu₁pos : 0 < u₁ := lt_of_lt_of_le hε (le_csInf ⟨1, hS1⟩ fun u hu => by
    by_contra hlt
    exact hu.2 (hεin ⟨hu.1, not_le.1 hlt⟩).1)
  have hu₁le : u₁ ≤ 1 := csInf_le hSbd hS1
  have hin : ∀ u ∈ Ioo 0 u₁, γ u ∈ W.openTube 1 := fun u hu => by
    by_contra hn
    exact (csInf_le hSbd ⟨hu.1, hn⟩).not_gt hu.2
  have hu₁tube : γ u₁ ∈ W.tube 1 := by
    have hcl : IsClosed (γ ⁻¹' W.tube 1) := (W.isClosed_tube hp 1).preimage hγc
    refine hcl.closure_subset_iff.2 (fun u hu => W.openTube_subset_tube 1 (hin u hu)) ?_
    rw [closure_Ioo hu₁pos.ne]
    exact ⟨hu₁pos.le, le_rfl⟩
  have hu₁out : γ u₁ ∉ W.openTube 1 := fun hmem => by
    obtain ⟨δ, hδ, hδin⟩ := Metric.mem_nhds_iff.1
      (hγc.continuousAt.eventually_mem ((W.isOpen_openTube 1).mem_nhds hmem))
    have hle : u₁ + δ ≤ u₁ := le_csInf ⟨1, hS1⟩ fun u hu => by
      by_contra hlt
      exact hu.2 (hδin (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [csInf_le hSbd hu], by linarith⟩))
    linarith
  have hu₁rim : γ u₁ ∈ W.rim L :=
    hrim.symm.subset ⟨⟨L.proj_band_mem_image i _, hu₁tube⟩, hu₁out⟩
  have hd₁ : 0 < σ * deriv (fun v => axisDistSq (W.coord L i v)) (t₀ + σ * u₁) := by
    have hne : σ * deriv (fun v => axisDistSq (W.coord L i v)) (t₀ + σ * u₁) ≠ 0 :=
      mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (hL i _ hu₁rim)
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) hne.symm
    obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hdesc u₁ hu₁rim 1 (.inl rfl) (by simpa using hneg))
    have hmin : 0 < min δ u₁ := lt_min hδ hu₁pos
    refine (hδs (show min δ u₁ / 2 ∈ Ioo 0 δ from ⟨by linarith,
      by linarith [min_le_left δ u₁]⟩)).2 (W.openTube_subset_tube 1 (hin _ ?_))
    exact ⟨by linarith [min_le_right δ u₁], by linarith⟩
  have hu₁lt : u₁ < 1 := lt_of_le_of_ne hu₁le fun h => by
    have hper : Periodic (deriv fun v => axisDistSq (W.coord L i v)) 1 := fun x => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · x) (funext fun v => congrArg axisDistSq (W.periodic_coord L i v))
    rw [h, mul_one] at hd₁
    rcases hσ with rfl | rfl
    · rw [hper t₀] at hd₁
      linarith
    · have := hper (t₀ + -1)
      rw [neg_add_cancel_right] at this
      rw [← this] at hd₁
      linarith
  -- the arc is open and closed in the link inside the cylinder
  set A := L.image ∩ W.tube 1
  set C := γ '' Icc 0 u₁
  have hCA : C ⊆ A := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨L.proj_band_mem_image i _, ?_⟩
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · exact (hrim.subset hy0).1.2
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    exacts [hu₁tube, W.openTube_subset_tube 1 (hin u ⟨h0, h1⟩)]
  have hcomp : connectedComponentIn A (L.curve i t₀) = C := by
    have hy' : L.curve i t₀ ∈ C := ⟨0, ⟨le_rfl, hu₁pos.le⟩, by simp [hγ]⟩
    refine Subset.antisymm ?_
      ((isPreconnected_Icc.image _ hγc.continuousOn).subset_connectedComponentIn hy' hCA)
    -- an open set that cuts the arc out
    have hloc : ∀ u ∈ Icc 0 u₁, ∃ V : Set M, IsOpen V ∧ γ u ∈ V ∧ A ∩ V ⊆ C := by
      intro u hu
      have hev : ∀ᶠ v in 𝓝 u, γ v ∈ W.tube 1 → v ∈ Icc 0 u₁ := by
        rcases eq_or_lt_of_le hu.1 with rfl | h0
        · rw [← nhdsLE_sup_nhdsGE, eventually_sup]
          constructor
          · obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 henter
            filter_upwards [Ioc_mem_nhdsLE (neg_neg_of_pos hδ)] with v hv hm
            rcases eq_or_lt_of_le hv.2 with rfl | hneg
            · exact ⟨le_rfl, hu₁pos.le⟩
            · refine absurd hm ?_
              simpa using (hδs (show -v ∈ Ioo 0 δ from ⟨by linarith, by linarith [hv.1]⟩)).2
          · filter_upwards [Ico_mem_nhdsGE hu₁pos] with v hv _ using ⟨hv.1, hv.2.le⟩
        rcases eq_or_lt_of_le hu.2 with rfl | h1
        · rw [← nhdsLE_sup_nhdsGE, eventually_sup]
          constructor
          · filter_upwards [Ioc_mem_nhdsLE h0] with v hv _ using ⟨hv.1.le, hv.2⟩
          · obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
              (hdesc u₁ hu₁rim (-1) (.inr rfl) (by linarith))
            filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right u₁ hδ)] with v hv hm
            rcases eq_or_lt_of_le hv.1 with rfl | hgt
            · exact ⟨hu₁pos.le, le_rfl⟩
            · refine absurd hm ?_
              simpa [show u₁ + (v - u₁) = v by ring] using
                (hδs (show v - u₁ ∈ Ioo 0 δ from ⟨by linarith, by linarith [hv.2]⟩)).2
        exact Filter.Eventually.mono (Ioo_mem_nhds h0 h1) fun v hv _ => ⟨hv.1.le, hv.2.le⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨R, hR, hRu, hRnear⟩ := L.exists_isClosed_remote i (t₀ + σ * u) hδ
      refine ⟨Rᶜ, hR.isOpen_compl, hRu, ?_⟩
      rintro z ⟨⟨hzi, hzt⟩, hzR⟩
      obtain ⟨l, w, rfl⟩ := FramedLink.mem_image_iff.1 hzi
      obtain ⟨rfl, k, hk⟩ := hRnear l w hzR
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hw : γ (σ * (w + k - t₀)) = L.curve l w := by
        simp only [hγ, ← mul_assoc, hσ2, one_mul, add_sub_cancel]
        simpa using (L.periodic_curve l).int_mul k w
      refine ⟨σ * (w + k - t₀), hball ?_ (hw.symm ▸ hzt), hw⟩
      rw [Real.dist_eq, show σ * (w + k - t₀) - u = σ * (w + k - (t₀ + σ * u)) by
        linear_combination u * hσ2, abs_mul,
        show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
      exact hk
    choose V hVo hVmem hVsub using hloc
    have hCcl : IsClosed C := (isCompact_Icc.image hγc).isClosed
    intro z hz
    by_contra hzC
    obtain ⟨w, hw, hwV, hwC⟩ := isPreconnected_connectedComponentIn
      (⋃ u, ⋃ hu : u ∈ Icc 0 u₁, V u hu) Cᶜ (isOpen_iUnion fun u => isOpen_iUnion fun hu =>
        hVo u hu) hCcl.isOpen_compl
      (fun w hw => by
        by_cases hwC : w ∈ C
        · obtain ⟨u, hu, rfl⟩ := hwC
          exact .inl (mem_iUnion₂.2 ⟨u, hu, hVmem u hu⟩)
        · exact .inr hwC)
      ⟨_, mem_connectedComponentIn (hCA hy'),
        mem_iUnion₂.2 ⟨0, ⟨le_rfl, hu₁pos.le⟩, by simpa [hγ] using hVmem 0 ⟨le_rfl, hu₁pos.le⟩⟩⟩
      ⟨z, hz, hzC⟩
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hwV
    exact hwC (hVsub u hu ⟨connectedComponentIn_subset _ _ hw, hwu⟩)
  exact ⟨i, t₀, σ, u₁, hσ, hu₁pos, hu₁lt, rfl, hu₁rim, hin, hcomp⟩

/-- From a point of the rim the link runs through the open cylinder to another one, and its
component inside the cylinder meets the rim at these two points only. -/
theorem exists_partner {y : M} (hy : y ∈ W.rim L) :
    ∃ z ∈ W.rim L, z ≠ y ∧ connectedComponentIn (L.image ∩ W.tube 1) y ∩ W.rim L = {y, z} := by
  obtain ⟨i, t₀, σ, u₁, hσ, hu₁pos, hu₁lt, rfl, hu₁rim, hin, hcomp⟩ := W.exists_rimArc hp hL hy
  set γ : ℝ → M := fun u => L.curve i (t₀ + σ * u) with hγ
  have hrim : W.rim L = (L.image ∩ W.tube 1) \ W.openTube 1 := W.rim_eq L
  have hparam : ∀ u ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1, γ u = γ v → u = v := by
    intro u hu v hv e
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i _ _ e
    have hk1 : |(k : ℝ)| < 1 := by
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;>
        linarith [hu.1, hu.2, hv.1, hv.2]
    obtain rfl : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk1
      simpa [Int.abs_lt_one_iff] using this
    rcases hσ with rfl | rfl <;> simp at hk <;> linarith
  refine ⟨γ u₁, hu₁rim, fun e => hu₁pos.ne' (hparam u₁ ⟨hu₁pos.le, hu₁lt⟩ 0
    ⟨le_rfl, one_pos⟩ (e.trans (by simp [hγ]))), ?_⟩
  rw [hcomp]
  ext z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hz⟩
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · exact .inl (by simp [hγ])
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    · exact .inr rfl
    exact absurd (hin u ⟨h0, h1⟩) (hrim.subset hz).2
  · rintro (rfl | rfl)
    exacts [⟨⟨0, ⟨le_rfl, hu₁pos.le⟩, by simp [hγ]⟩, hy⟩,
      ⟨⟨u₁, ⟨hu₁pos.le, le_rfl⟩, rfl⟩, hu₁rim⟩]

omit [T2Space M] in
/-- A link crosses the rim at finitely many points only. -/
theorem finite_rim : (W.rim L).Finite := by
  have hsub : W.rim L ⊆ ⋃ i, L.curve i '' {t | t ∈ Icc (0 : ℝ) 1 ∧ L.curve i t ∈ W.rim L} := by
    intro y hy
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hy.1
    have e : L.curve i (Int.fract t) = L.curve i t := by
      rw [Int.fract]
      simpa using (L.periodic_curve i).sub_int_mul_eq (x := t) ⌊t⌋
    exact mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      e.symm ▸ hy⟩, e⟩
  refine (finite_iUnion fun i => Finite.image _ ?_).subset hsub
  have hcl : IsClosed {t | L.curve i t ∈ W.rim L} := by
    have hset : {t | L.curve i t ∈ W.rim L} =
        L.curve i ⁻¹' W.tube 1 \ L.curve i ⁻¹' W.openTube 1 := by
      ext t
      rw [W.rim_eq L]
      simp [L.proj_band_mem_image i t, FramedLink.curve]
    rw [hset]
    exact ((W.isClosed_tube hp 1).preimage (L.continuous_curve i)).sdiff
      ((W.isOpen_openTube 1).preimage (L.continuous_curve i))
  refine IsCompact.finite (isCompact_Icc.inter_right hcl)
    (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  rw [← empty_mem_iff_bot, mem_inf_principal]
  have hd := ((contDiff_axisDistSq.contDiffAt.comp t (W.contDiffAt_coord L
    (W.proj_mem_range_of_mem_tube ((W.rim_eq L).subset ht.2).1.2))).differentiableAt
      (by simp)).hasDerivAt
  filter_upwards [hd.eventually_ne (hL i t ht.2) (c := 1)] with u hu hu'
  refine hu ?_
  obtain ⟨-, q, hq, e⟩ := hu'.2
  rwa [comp_apply, show W.coord L i u = q by
    simp only [coord]; rw [show L.curve i u = W.space q from e.symm,
      leftInverse_invFun W.isPositiveEmbedding.1.injective q]]

end FibreWindow

namespace FibreWindow

variable (W : FibreWindow I o p) {L : FramedLink J M}

open Classical in
/-- The point of the rim joined to a given one inside the cylinder. -/
def rimPartner (L : FramedLink J M) (y : M) : M :=
  if h : ∃ z ∈ W.rim L, z ≠ y ∧ W.IsJoined L y z then h.choose else y

variable [T2Space F] [T2Space M] (hp : Continuous p) (hL : W.IsTransverseToRim L) {y : M}
  (hy : y ∈ W.rim L)
include hp hL hy

/-- The partner of a rim point is another rim point, the only other one joined to it. -/
theorem rimPartner_spec : W.rimPartner L y ∈ W.rim L ∧ W.rimPartner L y ≠ y ∧
    ∀ z ∈ W.rim L, (W.IsJoined L y z ↔ z = y ∨ z = W.rimPartner L y) := by
  obtain ⟨w, hw, hwy, hset⟩ := W.exists_partner hp hL hy
  have hmem : ∀ z ∈ W.rim L, (W.IsJoined L y z ↔ z = y ∨ z = w) := fun z hz => by
    simpa [IsJoined, hz] using Set.ext_iff.1 hset z
  have hex : ∃ z ∈ W.rim L, z ≠ y ∧ W.IsJoined L y z := ⟨w, hw, hwy, (hmem w hw).2 (.inr rfl)⟩
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  have heq : W.rimPartner L y = w := by
    rw [rimPartner, dif_pos hex]
    exact ((hmem _ h1).1 h3).resolve_left h2
  exact heq ▸ ⟨hw, hwy, hmem⟩

/-- Taking the partner is an involution. -/
theorem rimPartner_rimPartner : W.rimPartner L (W.rimPartner L y) = y := by
  obtain ⟨hz, hzy, hjoin⟩ := W.rimPartner_spec hp hL hy
  obtain ⟨-, -, hjoin'⟩ := W.rimPartner_spec hp hL hz
  have hj : W.IsJoined L (W.rimPartner L y) y := by
    have hj := (hjoin _ hz).2 (.inr rfl)
    unfold IsJoined at hj ⊢
    rw [← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn ⟨hy.1, ((W.rim_eq L).subset hy).1.2⟩
  exact (((hjoin' y hy).1 hj).resolve_left hzy.symm).symm

end FibreWindow

end Canon
