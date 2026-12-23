import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChange
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowChange
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Properties of a link over a disc that depend only on its points nearby

Over a disc and near it the pairing of the rim, the circles and the transversality depend only on
the points of the link there, and a crossing window may be shrunk into any neighbourhood of its
centre.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The increasing bijection of the line onto the interval of radius `c`, steepened by `k`. -/
def intervalSqueeze (c k x : ℝ) : ℝ := c * (2 * Real.sigmoid (k * x) - 1)

/-- It fixes the origin. -/
@[simp] lemma intervalSqueeze_zero (c k : ℝ) : intervalSqueeze c k 0 = 0 := by
  simp [intervalSqueeze]

/-- It is smooth. -/
lemma contDiff_intervalSqueeze (c k : ℝ) : ContDiff ℝ ∞ (intervalSqueeze c k) :=
  contDiff_const.mul ((contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
    (contDiff_const.mul contDiff_id))).sub contDiff_const)

/-- It increases. -/
lemma deriv_intervalSqueeze_pos {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (x : ℝ) :
    0 < deriv (intervalSqueeze c k) x := by
  have h := ((differentiable_sigmoid (k * x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul k))
  rw [show deriv (intervalSqueeze c k) x = _ from
    (((h.const_mul 2).sub_const 1).const_mul c).deriv, Real.deriv_sigmoid]
  have h0 := Real.sigmoid_pos (k * x)
  have h1 := Real.sigmoid_lt_one (k * x)
  simp only [mul_one]
  have : 0 < 1 - Real.sigmoid (k * x) := by linarith
  positivity

/-- Its values stay in the interval. -/
lemma abs_intervalSqueeze_lt {c : ℝ} (hc : 0 < c) (k x : ℝ) : |intervalSqueeze c k x| < c := by
  rw [intervalSqueeze, abs_mul, abs_of_pos hc]
  refine mul_lt_of_lt_one_right hc (abs_lt.2 ⟨?_, ?_⟩)
  · linarith [Real.sigmoid_pos (k * x)]
  · linarith [Real.sigmoid_lt_one (k * x)]

/-- Squeezing both horizontal coordinates is a change of coordinates of a window. -/
lemma isCoordChange_intervalSqueeze {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    IsCoordChange ![intervalSqueeze c k, intervalSqueeze c k, id] := by
  refine ⟨fun i => ?_, fun i x => ?_, surjective_id⟩ <;> fin_cases i
  exacts [contDiff_intervalSqueeze c k, contDiff_intervalSqueeze c k, contDiff_id,
    deriv_intervalSqueeze_pos hc hk x, deriv_intervalSqueeze_pos hc hk x, by simp]

/-- A steep squeeze onto the interval of radius one brings all values up to three quarters inside
radius one half. -/
lemma exists_intervalSqueeze_steep :
    ∃ k > 0, ∀ x, |intervalSqueeze 1 k x| ≤ 3 / 4 → |x| ≤ 1 / 2 := by
  obtain ⟨y, hy⟩ : (7 / 8 : ℝ) ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]; norm_num
  have hy0 : 0 < y := Real.sigmoid_strictMono.lt_iff_lt.1 (by rw [hy, Real.sigmoid_zero]; norm_num)
  refine ⟨2 * y, by positivity, fun x hx => ?_⟩
  rw [intervalSqueeze, one_mul, abs_le] at hx
  rw [abs_le]
  constructor <;> by_contra! h
  · have := Real.sigmoid_strictMono (show 2 * y * x < -y by nlinarith)
    rw [Real.sigmoid_neg, hy] at this
    linarith
  · have := Real.sigmoid_strictMono (show y < 2 * y * x by nlinarith)
    linarith

end Canon.Skein

namespace Canon.FibreWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- A disc of a window lies in the window. -/
lemma closedDisc_subset_range (W : FibreWindow I o p) (r : ℝ) : W.closedDisc r ⊆ range W.base :=
  image_subset_range _ _

/-- A larger radius gives a larger disc. -/
lemma closedDisc_mono (W : FibreWindow I o p) {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) :
    W.closedDisc a ⊆ W.closedDisc b :=
  image_mono fun _ hz => le_trans hz h

/-- A disc of a window is compact. -/
lemma isCompact_closedDisc (W : FibreWindow I o p) (r : ℝ) : IsCompact (W.closedDisc r) := by
  refine (Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ?_).image W.isSurfaceWindow.1.continuous
  refine isBounded_iff_forall_norm_le.2 ⟨|r|, fun z (hz : z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2) => ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, ← sq_le_sq, ← sq_le_sq]
  constructor <;> nlinarith

/-- The cylinder over a disc consists of the points over the disc. -/
lemma tube_eq_preimage (W : FibreWindow I o p) (r : ℝ) : W.tube r = p ⁻¹' W.closedDisc r := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨planeProj q, hq, (W.proj_space q).symm⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨q, rfl, -⟩ := W.exists_space_eq ⟨z, e⟩
    rw [← W.planeProj_eq e.symm] at hz
    exact ⟨q, hz, rfl⟩

/-- The rim of a link lies over the unit disc. -/
lemma rim_subset (W : FibreWindow I o p) (L : FramedLink J M) : W.rim L ⊆ L.image ∩ W.tube 1 :=
  fun _ hy => ((W.rim_eq L).subset hy).1

/-- A crossing window may be shrunk into any neighbourhood of its centre. -/
theorem IsCrossingWindow.exists_shrink (W : FibreWindow I o p) {L : FramedLink J M}
    (h : W.IsCrossingWindow L) {N : Set F} (hN : N ∈ 𝓝 (W.base 0)) :
    ∃ (c : ℝ) (hc : 0 < c), (W.reparam (Skein.isCoordChange_intervalSqueeze hc one_pos)).base 0 =
        W.base 0 ∧
      range (W.reparam (Skein.isCoordChange_intervalSqueeze hc one_pos)).base ⊆ N ∧
      (W.reparam (Skein.isCoordChange_intervalSqueeze hc one_pos)).IsCrossingWindow L ∧
      ∀ L' : FramedLink J M, W.IsCrossingWindow L' →
        (W.reparam (Skein.isCoordChange_intervalSqueeze hc one_pos)).IsCrossingWindow L' := by
  obtain ⟨c, hc, hcN⟩ := Metric.mem_nhds_iff.1
    (W.isSurfaceWindow.1.continuous.continuousAt.preimage_mem_nhds hN)
  have hS := Skein.isCoordChange_intervalSqueeze hc one_pos
  have key : ∀ L' : FramedLink J M, W.IsCrossingWindow L' →
      (W.reparam hS).IsCrossingWindow L' := by
    rintro L' ⟨h₁, h₂, hc₁, hc₂, hlt, hL'⟩
    set s := Skein.intervalSqueeze c 1
    have hs : Continuous s := (Skein.contDiff_intervalSqueeze c 1).continuous
    have hinj : Injective s :=
      (strictMono_of_deriv_pos (Skein.deriv_intervalSqueeze_pos hc one_pos)).injective
    have hs0 : ∀ x, s x = 0 ↔ x = 0 := fun x =>
      ⟨fun e => hinj (e.trans (Skein.intervalSqueeze_zero c 1).symm), fun e => by simp [e, s]⟩
    refine ⟨h₁ ∘ s, h₂ ∘ s, hc₁.comp hs, hc₂.comp hs, by simpa [s] using hlt,
      Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy, hyr⟩
      obtain ⟨q, rfl, -⟩ := (W.reparam hS).exists_space_eq hyr
      obtain ⟨q', hq', e⟩ := hL'.subset ⟨hy, ⟨planeProj (coordMap _ q), (W.proj_space _).symm⟩⟩
      obtain rfl := W.isPositiveEmbedding.1.injective e
      refine ⟨q, ?_, rfl⟩
      simpa [hs0, coordMap_apply, s] using hq'
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(hL'.symm.subset ⟨coordMap _ q, ?_, rfl⟩).1, planeProj q, ?_⟩
      · simpa [hs0, coordMap_apply, s] using hq
      · exact ((W.reparam hS).proj_space q).symm
  refine ⟨c, hc, ?_, ?_, key L h, key⟩
  · simp [reparam_base, Prod.mk_zero_zero]
  · rintro _ ⟨z, rfl⟩
    refine hcN ?_
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (Skein.abs_intervalSqueeze_lt hc 1 _) (Skein.abs_intervalSqueeze_lt hc 1 _)

/-- A crossing window of a link is one of every link with the same points over it. -/
lemma IsCrossingWindow.congr {W : FibreWindow I o p} {L T : FramedLink J M}
    (h : W.IsCrossingWindow L) {D : Set F} (hD : L.image \ p ⁻¹' D = T.image \ p ⁻¹' D)
    (hW : Disjoint (range W.base) D) : W.IsCrossingWindow T := by
  obtain ⟨h₁, h₂, hc₁, hc₂, hlt, hL⟩ := h
  refine ⟨h₁, h₂, hc₁, hc₂, hlt, hL ▸ ?_⟩
  ext y
  constructor
  · exact fun hy => ⟨(hD.symm.subset ⟨hy.1, fun h => hW.notMem_of_mem_left hy.2 h⟩).1, hy.2⟩
  · exact fun hy => ⟨(hD.subset ⟨hy.1, fun h => hW.notMem_of_mem_left hy.2 h⟩).1, hy.2⟩

variable {W : FibreWindow I o p} {L L' T T' : FramedLink J M} {D : Set F}

/-- Outside a set of the surface that misses the disc the points over the disc are the same. -/
lemma image_inter_tube_congr (hD : L.image \ p ⁻¹' D = T.image \ p ⁻¹' D)
    (hdisj : Disjoint (W.closedDisc 1) D) : L.image ∩ W.tube 1 = T.image ∩ W.tube 1 := by
  ext y
  rw [tube_eq_preimage]
  constructor
  · exact fun hy => ⟨(hD.subset ⟨hy.1, fun h => hdisj.notMem_of_mem_left hy.2 h⟩).1, hy.2⟩
  · exact fun hy => ⟨(hD.symm.subset ⟨hy.1, fun h => hdisj.notMem_of_mem_left hy.2 h⟩).1, hy.2⟩

/-- Points joined over the disc inside the shadow are joined in a link without crossing there. -/
lemma isJoined_of_isPreconnected (hp : Continuous p) [T2Space F] [T2Space M]
    (hs : W.IsSimpleOverDisc L) {y z : M} (hy : y ∈ L.image ∩ W.tube 1)
    (hz : z ∈ L.image ∩ W.tube 1) {C : Set F} (hC : IsPreconnected C)
    (hsub : C ⊆ p '' (L.image ∩ W.tube 1)) (hyC : p y ∈ C) (hzC : p z ∈ C) :
    W.IsJoined L y z := by
  set K := L.image ∩ W.tube 1
  have hK : IsCompact K := (FramedLink.isCompact_image L).inter_right (W.isClosed_tube hp 1)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set f : K → F := fun a => p a
  have hf : IsClosedEmbedding f := (hp.comp continuous_subtype_val).isClosedEmbedding
    fun a b e => Subtype.ext (hs a.2 b.2 e)
  have hpre : IsPreconnected (f ⁻¹' C) := by
    rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset ?_]
    · exact hC
    · exact fun x hx => by
        obtain ⟨a, ha, rfl⟩ := hsub hx
        exact ⟨⟨a, ha⟩, rfl⟩
  exact (hpre.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨⟨y, hy⟩, hyC, rfl⟩ (fun _ ⟨a, _, e⟩ => e ▸ a.2) ⟨⟨z, hz⟩, hzC, rfl⟩

variable [T2Space F] [T2Space M]

omit [T2Space F] in
/-- The circles over a disc depend only on the points of the link over it. -/
theorem discCircles_congr (h : L.image ∩ W.tube 1 = T.image ∩ W.tube 1) :
    W.discCircles L = W.discCircles T := by
  have key : ∀ {L T : FramedLink J M}, L.image ∩ W.tube 1 = T.image ∩ W.tube 1 →
      ∀ i, range (L.curve i) ⊆ W.openTube 1 → ∃ j, range (T.curve j) = range (L.curve i) := by
    intro L T h i hi
    have hsub : range (L.curve i) ⊆ T.image := by
      rintro _ ⟨t, rfl⟩
      exact (h.subset ⟨L.proj_band_mem_image i t, W.openTube_subset_tube 1 (hi ⟨t, rfl⟩)⟩).1
    obtain ⟨j, hj⟩ := FramedLink.exists_component_of_range_subset (L.continuous_curve i) hsub
    refine ⟨j, Subset.antisymm ?_ hj⟩
    set C := ⋃ k ∈ ({i}ᶜ : Set (Fin L.numComponents)), range (L.curve k)
    have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun k _ => L.isClosed_range_curve k
    by_contra hne
    obtain ⟨x, hx, hxi⟩ := not_subset.1 hne
    have hu : range (L.curve i) ⊆ W.openTube 1 \ C := fun y hy => ⟨hi hy, fun hyC => by
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hyC
      exact (L.disjoint_range_curve hk).notMem_of_mem_left hyk hy⟩
    have hback : range (T.curve j) ∩ (W.openTube 1 \ C) ⊆ range (L.curve i) := by
      rintro y ⟨⟨t, rfl⟩, hy, hyC⟩
      obtain ⟨k, u, hk⟩ := FramedLink.mem_image_iff.1
        (h.symm.subset ⟨T.proj_band_mem_image j t, W.openTube_subset_tube 1 hy⟩).1
      have hki : k = i := by
        by_contra hki
        exact hyC (mem_iUnion₂.2 ⟨k, hki, u, hk⟩)
      exact hki ▸ ⟨u, hk⟩
    obtain ⟨y, hy, hy1, hy2⟩ := (isPreconnected_range (T.continuous_curve j))
      (W.openTube 1 \ C) (range (L.curve i))ᶜ ((W.isOpen_openTube 1).sdiff hC)
      (L.isClosed_range_curve i).isOpen_compl
      (fun y _ => (em (y ∈ range (L.curve i))).imp (fun h => hu h) id)
      ⟨_, hj (mem_range_self 0), hu (mem_range_self 0)⟩ ⟨x, hx, hxi⟩
    exact hy2 (hback ⟨hy, hy1⟩)
  have hcard : ∀ L : FramedLink J M, W.discCircles L =
      ((fun i => range (L.curve i)) '' {i | range (L.curve i) ⊆ W.openTube 1}).ncard := fun L =>
    (Set.InjOn.ncard_image fun a _ b _ e => by
      by_contra hne
      exact (L.disjoint_range_curve hne).notMem_of_mem_left (mem_range_self 0)
        ((show range (L.curve a) = range (L.curve b) from e) ▸ mem_range_self 0)).symm
  rw [hcard, hcard]
  congr 1
  ext S
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := key h i hi
    exact ⟨j, show range (T.curve j) ⊆ _ from hj ▸ hi, hj⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := key h.symm i hi
    exact ⟨j, show range (L.curve j) ⊆ _ from hj ▸ hi, hj⟩

omit [T2Space F] in
/-- Transversality to the rim depends only on the points of the link near the disc. -/
theorem IsTransverseToRim.congr (h : W.IsTransverseToRim L) (hp : Continuous p)
    (hD : L.image \ p ⁻¹' D = T.image \ p ⁻¹' D) (hDc : IsClosed D)
    (hdisj : ∀ y ∈ W.rim T, p y ∉ D) : W.IsTransverseToRim T := by
  intro i t ht
  have htube := (W.rim_subset T ht).2
  have hnot : T.curve i t ∉ p ⁻¹' D := hdisj _ ht
  have hev : ∀ᶠ u in 𝓝 t, T.curve i u ∈ L.image :=
    ((T.continuous_curve i).continuousAt.eventually_mem
      ((hDc.preimage hp).isOpen_compl.mem_nhds hnot)).mono fun u hu =>
        (hD.symm.subset ⟨T.proj_band_mem_image i u, hu⟩).1
  obtain ⟨j, v, hv, hv', he⟩ :=
    L.exists_local_reparam ((T.contMDiff_curve i) t) (T.curveVelocity_ne_zero i t) hev
  have hval : L.curve j (v t) = T.curve i t := he.self_of_nhds
  have hd : DifferentiableAt ℝ (fun u => axisDistSq (W.coord L j u)) (v t) :=
    (contDiff_axisDistSq.contDiffAt.comp _ (W.contDiffAt_coord L
      (W.proj_mem_range_of_mem_tube (hval ▸ htube)))).differentiableAt (by simp)
  have heq : (fun u => axisDistSq (W.coord T i u)) =ᶠ[𝓝 t]
      (fun u => axisDistSq (W.coord L j u)) ∘ v := he.mono fun u hu => by
    simp only [comp_apply, coord, hu]
  rw [heq.deriv_eq, deriv_comp t hd (hv.differentiableAt (by simp))]
  exact mul_ne_zero (h j (v t) ⟨L.proj_band_mem_image j _, hval ▸ ht.2⟩) hv'

omit [T2Space F] [T2Space M] in
/-- A set that misses the disc does not meet what lies under the rim. -/
lemma notMem_of_disjoint (hdisj : Disjoint (W.closedDisc 1) D) :
    ∀ y ∈ W.rim T, p y ∉ D := fun _ hy =>
  hdisj.notMem_of_mem_left ((W.tube_eq_preimage 1).subset (W.rim_subset T hy).2)

omit [T2Space F] in
/-- A change over a disc depends only on the points of the links near the disc. -/
theorem IsTangleChange.congr (h : W.IsTangleChange L L') (hp : Continuous p)
    (hDc : IsClosed D) (hD : L.image \ p ⁻¹' D = T.image \ p ⁻¹' D)
    (hD' : L'.image \ p ⁻¹' D = T'.image \ p ⁻¹' D) (hdisj : Disjoint (W.closedDisc 1) D) :
    W.IsTangleChange T T' := by
  have e := image_inter_tube_congr hD hdisj
  have e' := image_inter_tube_congr hD' hdisj
  have hr : W.rim L = W.rim T := by rw [W.rim_eq, W.rim_eq, e]
  have hr' : W.rim L' = W.rim T' := by rw [W.rim_eq, W.rim_eq, e']
  refine ⟨show InjOn p _ from e ▸ h.simple, show InjOn p _ from e' ▸ h.simple',
    h.transverse.congr hp hD hDc (notMem_of_disjoint hdisj),
    h.transverse'.congr hp hD' hDc (notMem_of_disjoint hdisj), ?_,
    (discCircles_congr e').symm.trans h.circles⟩
  intro y hy z hz y' hy' z' hz' ey ez
  simp only [IsJoined, ← e, ← e']
  exact h.pairing y (hr ▸ hy) z (hr ▸ hz) y' (hr' ▸ hy') z' (hr' ▸ hz') ey ez

end Canon.FibreWindow
