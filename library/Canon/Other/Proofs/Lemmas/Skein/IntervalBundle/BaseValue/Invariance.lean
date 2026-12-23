import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.DiscArcPairs
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Transport
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.WindowMotion
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnParity

/-!
# The value of links without crossing under changes in discs

Two links without crossing that differ by a change in disjoint discs have shadows that a motion of
the surface carries onto one another, up to circles in the discs. So their values differ by the
factor of the change.
-/

noncomputable section

open Set Filter Function Bundle Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [TopologicalSpace F]
  [FiniteDimensional ℝ E'] [T2Space M] in
/-- The shadow of a link consists of the shadows of its components. -/
lemma FramedLink.image_proj_eq (p : M → F) (L : FramedLink J M) :
    p '' L.image = ⋃ i, L.shadowRange p i := by
  rw [L.image_eq_iUnion, image_iUnion]
  exact iUnion_congr fun i => (range_comp p (L.curve i)).symm

namespace FibreWindow

variable (W : FibreWindow I o p)

/-- The point of the surface at a point of the plane of a window. -/
def planeMap (z : ℂ) : F := W.base (Complex.equivRealProdCLM z)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The disc of a window is the image of the plane disc. -/
lemma planeMap_image_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) :
    W.planeMap '' closedBall 0 ρ = W.closedDisc ρ := by
  show (W.base ∘ Complex.equivRealProdCLM) '' _ = W.base '' _
  rw [image_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hρ, Complex.sq_norm,
      Complex.normSq_apply] at hw
    show _ ≤ ρ ^ 2
    simpa [sq] using hw
  · intro hz
    refine ⟨Complex.equivRealProdCLM.symm z, ?_, by simp⟩
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hρ, Complex.sq_norm,
      Complex.normSq_apply]
    have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ ρ ^ 2 := hz
    simpa [sq] using hz'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The shadow of a circle over the disc lies over the open disc. -/
lemma shadowRange_subset {i : Fin L.numComponents} (hi : i ∈ W.circleSet L) :
    L.shadowRange p i ⊆ W.closedDisc 1 := by
  rintro _ ⟨t, rfl⟩
  exact (W.tube_eq_preimage 1).subset (W.openTube_subset_tube 1 (hi ⟨t, rfl⟩))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Links with the same shadow outside a smaller disc have the same shadow under their rims. -/
lemma image_rim_eq {r : ℝ} (hr : r ^ 2 < 1)
    (hsh : (p '' L.image ∩ W.closedDisc 1) \ W.closedDisc r =
      (p '' L'.image ∩ W.closedDisc 1) \ W.closedDisc r) :
    p '' W.rim L = p '' W.rim L' := by
  suffices key : ∀ K K' : FramedLink J M, (p '' K.image ∩ W.closedDisc 1) \ W.closedDisc r =
      (p '' K'.image ∩ W.closedDisc 1) \ W.closedDisc r → p '' W.rim K ⊆ p '' W.rim K' from
    (key L L' hsh).antisymm (key L' L hsh.symm)
  rintro K K' h _ ⟨y, hy, rfl⟩
  obtain ⟨hyK, q, hq, rfl⟩ := hy
  have hq' : axisDistSq q = 1 := hq
  have h1 : p (W.space q) ∈ W.closedDisc 1 := by
    rw [W.proj_space]
    refine ⟨planeProj q, ?_, rfl⟩
    show _ ≤ (1 : ℝ) ^ 2
    simpa [axisDistSq, planeProj] using hq'.le
  have hr' : p (W.space q) ∉ W.closedDisc r := by
    rintro ⟨z, hz, e⟩
    rw [← W.planeProj_eq e.symm] at hz
    have : axisDistSq q ≤ r ^ 2 := hz
    linarith
  obtain ⟨⟨⟨y', hy', e⟩, -⟩, -⟩ := h.subset ⟨⟨⟨_, hyK, rfl⟩, h1⟩, hr'⟩
  obtain ⟨q', rfl, -⟩ := W.exists_space_eq (show p y' ∈ range W.base from
    e ▸ W.closedDisc_subset_range 1 h1)
  refine ⟨_, ⟨hy', q', ?_, rfl⟩, e⟩
  have hp' : planeProj q' = planeProj q := W.planeProj_eq (e.trans (W.proj_space q))
  show axisDistSq q' = 1
  rw [← hq']
  simp only [planeProj, Prod.mk.injEq] at hp'
  rw [axisDistSq, axisDistSq, hp'.1, hp'.2]

omit [IsManifold I ∞ F] in
/-- Over one disc a motion supported there carries the shadow of a link, without its circles,
onto that of a second link with the same pairing. -/
theorem exists_motion (hp : Continuous p) (hE : Module.finrank ℝ E = 2)
    (hL : L.IsRegularShadow I p) (hc : L.shadowCrossings p = ∅)
    (hL' : L'.IsRegularShadow I p) (hc' : L'.shadowCrossings p = ∅)
    (h : W.IsTangleChange L L') {r : ℝ} (hr : r ^ 2 < 1)
    (hsh : (p '' L.image ∩ W.closedDisc 1) \ W.closedDisc r =
      (p '' L'.image ∩ W.closedDisc 1) \ W.closedDisc r) :
    ∃ S : LinkMotion I F, (∀ t, ∀ x ∉ W.closedDisc 1, S.toFun t x = x) ∧
      S.toFun 1 '' ((⋃ i ∈ (W.circleSet L)ᶜ, L.shadowRange p i) ∩ W.closedDisc 1) =
        p '' L'.image ∩ W.closedDisc 1 := by
  obtain ⟨n, u, v, hu, hv, hdu, hdv, hends, hAu, hAv⟩ :=
    W.exists_discArcs hp hE hL hc hL' hc' h (W.image_rim_eq hr hsh)
  have hψ : Injective W.planeMap :=
    W.isSurfaceWindow.2.1.comp Complex.equivRealProdCLM.injective
  rw [W.tube_eq_preimage, image_inter_preimage, image_iUnion₂] at hAu
  rw [W.tube_eq_preimage, image_inter_preimage] at hAv
  have hAu' : W.planeMap '' (⋃ k, u k '' Icc 0 1) =
      (⋃ i ∈ (W.circleSet L)ᶜ, L.shadowRange p i) ∩ W.closedDisc 1 := by
    refine Eq.trans hAu ?_
    congr 1
    exact iUnion₂_congr fun i _ => (range_comp p (L.curve i)).symm
  have hAv' : W.planeMap '' (⋃ k, v k '' Icc 0 1) = p '' L'.image ∩ W.closedDisc 1 := hAv
  -- the circles lie in a smaller disc
  have hKc : IsCompact (⋃ i ∈ W.circleSet L, range (W.shadowCoord L i)) := by
    refine (toFinite _).isCompact_biUnion fun i hi => ?_
    refine Periodic.compact_of_continuous (fun t => ?_) one_ne_zero
      (continuous_iff_continuousAt.2 fun t => (W.contDiffAt_shadowCoord
        (W.proj_mem_range_of_mem_tube (W.openTube_subset_tube 1 (hi ⟨t, rfl⟩)))).continuousAt)
    simp only [shadowCoord, W.periodic_coord L i t]
  obtain ⟨ρ₀, hρ₀, hball⟩ := exists_lt_subset_ball hKc.isClosed
    (show (⋃ i ∈ W.circleSet L, range (W.shadowCoord L i)) ⊆ ball 0 1 from
      iUnion₂_subset fun i hi => range_subset_iff.2 fun t =>
        mem_ball_zero_iff.2 (W.norm_shadowCoord_lt (hi ⟨t, rfl⟩)))
  set ρ := max |r| ρ₀
  have hρ1 : ρ < 1 := max_lt ((sq_lt_one_iff_abs_lt_one r).1 hr) hρ₀
  have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans (le_max_left _ _)
  have hdiscr : W.closedDisc r ⊆ W.closedDisc ρ :=
    W.closedDisc_mono
        (by rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) (le_max_left _ _) 2)
  have hcirc : ∀ i ∈ W.circleSet L, L.shadowRange p i ⊆ W.closedDisc ρ := by
    rintro i hi _ ⟨t, rfl⟩
    rw [← W.planeMap_image_closedBall hρ0]
    refine ⟨W.shadowCoord L i t, ball_subset_closedBall (ball_subset_ball (le_max_right _ _)
      (hball (mem_iUnion₂.2 ⟨i, hi, t, rfl⟩))), ?_⟩
    exact W.base_shadowCoord
      (W.proj_mem_range_of_mem_tube (W.openTube_subset_tube 1 (hi ⟨t, rfl⟩)))
  have hset : (⋃ k, u k '' Icc 0 1) \ closedBall 0 ρ = (⋃ k, v k '' Icc 0 1) \ closedBall 0 ρ := by
    refine hψ.image_injective ?_
    rw [image_sdiff hψ, image_sdiff hψ, hAu', hAv', W.planeMap_image_closedBall hρ0]
    ext x
    constructor
    · rintro ⟨⟨hx, hx1⟩, hxρ⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact ⟨(hsh.subset ⟨⟨L.image_proj_eq p ▸ mem_iUnion.2 ⟨i, hxi⟩, hx1⟩,
        fun h => hxρ (hdiscr h)⟩).1, hxρ⟩
    · rintro ⟨hx, hxρ⟩
      obtain ⟨⟨hxL, hx1⟩, -⟩ := hsh.symm.subset ⟨hx, fun h => hxρ (hdiscr h)⟩
      rw [L.image_proj_eq p] at hxL
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hxL
      exact ⟨⟨mem_iUnion₂.2 ⟨i, fun hi => hxρ (hcirc i hi hxi), hxi⟩, hx1⟩, hxρ⟩
  obtain ⟨T, K, hK, hKb, hTK, hTim⟩ := PlaneCurves.exists_motion_discArcs hu hv hdu hdv
    (fun i => (hends i).1.symm) (fun i => (hends i).2.symm) hρ1 hset
  obtain ⟨S, hSfix, hS⟩ := W.isSurfaceWindow.exists_motion hE T hK hTK
  refine ⟨S, fun t x hx => hSfix t x fun hx' => hx ?_, ?_⟩
  · rw [← W.planeMap_image_closedBall zero_le_one]
    exact image_mono (hKb.trans ball_subset_closedBall) hx'
  · rw [← hAu', ← hAv', image_image,
      show (fun z => S.toFun 1 (W.planeMap z)) = W.planeMap ∘ T.toFun 1 from funext (hS 1),
      image_comp, image_iUnion, iUnion_congr hTim]

end FibreWindow

namespace FramedLink

variable {k : ℕ} {W : Fin k → FibreWindow I o p}

omit [IsManifold I ∞ F] in
/-- A change in discs between links without crossing is carried by a motion supported in the discs,
up to the circles in the discs. -/
theorem IsDiscChange.exists_motion (h : IsDiscChange W L L') (hp : Continuous p)
    (hE : Module.finrank ℝ E = 2) (hL : L.IsRegularShadow I p) (hc : L.shadowCrossings p = ∅)
    (hL' : L'.IsRegularShadow I p) :
    ∃ T : LinkMotion I F, (∀ t, ∀ x ∉ ⋃ j, (W j).closedDisc 1, T.toFun t x = x) ∧
      T.toFun 1 '' (⋃ i ∈ (⋃ j, (W j).circleSet L)ᶜ, L.shadowRange p i) =
        ⋃ i, L'.shadowRange p i := by
  have hc' : L'.shadowCrossings p = ∅ := h.crossings ▸ hc
  obtain ⟨r, hr, hsh⟩ := h.shadow
  have hsub : ∀ j, (W j).closedDisc r ⊆ (W j).closedDisc 1 :=
    fun j => (W j).closedDisc_mono (by simpa using hr.le)
  have hloc : ∀ j, (p '' L.image ∩ (W j).closedDisc 1) \ (W j).closedDisc r =
      (p '' L'.image ∩ (W j).closedDisc 1) \ (W j).closedDisc r := by
    intro j
    ext x
    have hnot : x ∈ (W j).closedDisc 1 → x ∉ (W j).closedDisc r →
        x ∉ ⋃ l, (W l).closedDisc r := fun h1 h2 hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rcases eq_or_ne l j with rfl | hne
      exacts [h2 hl, (h.disjoint hne).notMem_of_mem_left (hsub l hl) h1]
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      exact ⟨⟨(hsh.subset ⟨hx, hnot h1 h2⟩).1, h1⟩, h2⟩
    · rintro ⟨⟨hx, h1⟩, h2⟩
      exact ⟨⟨(hsh.symm.subset ⟨hx, hnot h1 h2⟩).1, h1⟩, h2⟩
  choose S hSfix hS using fun j =>
    (W j).exists_motion hp hE hL hc hL' hc' (h.tangle j) hr (hloc j)
  obtain ⟨T, hTout, hTin⟩ := LinkMotion.exists_combination (fun j => (W j).closedDisc 1)
    h.disjoint S hSfix
  refine ⟨T, hTout, ?_⟩
  rw [← L'.image_proj_eq p]
  have hcircle : ∀ {i j}, i ∈ (W j).circleSet L → L.shadowRange p i ⊆ (W j).closedDisc 1 :=
    fun hi => (W _).shadowRange_subset hi
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    by_cases hd : y ∈ ⋃ j, (W j).closedDisc 1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hd
      rw [hTin j 1 y hj]
      exact ((hS j).subset ⟨y, ⟨mem_iUnion₂.2
        ⟨i, fun hij => hi (mem_iUnion.2 ⟨j, hij⟩), hyi⟩, hj⟩, rfl⟩).1
    · rw [hTout 1 y hd]
      exact (hsh.subset ⟨L.image_proj_eq p ▸ mem_iUnion.2 ⟨i, hyi⟩,
        fun hm => hd (iUnion_mono hsub hm)⟩).1
  · intro hx
    by_cases hd : x ∈ ⋃ j, (W j).closedDisc 1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hd
      obtain ⟨y, ⟨hy, hyj⟩, rfl⟩ := (hS j).symm.subset ⟨hx, hj⟩
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      refine ⟨y, mem_iUnion₂.2 ⟨i, fun hm => ?_, hyi⟩, hTin j 1 y hyj⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rcases eq_or_ne l j with rfl | hne
      exacts [hi hl, (h.disjoint hne).notMem_of_mem_left (hcircle hl hyi) hyj]
    · have hxL : x ∈ p '' L.image :=
        (hsh.symm.subset ⟨hx, fun hm => hd (iUnion_mono hsub hm)⟩).1
      rw [L.image_proj_eq p] at hxL
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxL
      refine ⟨x, mem_iUnion₂.2 ⟨i, fun hm => ?_, hi⟩, hTout 1 x hd⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hd (mem_iUnion.2 ⟨l, hcircle hl hi⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The circles of the discs are counted disc by disc. -/
lemma IsDiscChange.ncard_circles (h : IsDiscChange W L L') :
    (⋃ j, (W j).circleSet L).ncard = ∑ j, (W j).discCircles L := by
  rw [Set.ncard_iUnion_of_finite (fun j => toFinite _) ?_, finsum_eq_sum_of_fintype]
  · rfl
  · intro a b hab
    refine Set.disjoint_left.2 fun i ha hb => (h.disjoint hab).notMem_of_mem_left
      ((W a).shadowRange_subset ha ⟨0, rfl⟩) ((W b).shadowRange_subset hb ⟨0, rfl⟩)

/-- The half turns of two links without crossing that differ by a change in discs have one
parity. -/
theorem IsDiscChange.even_halfTurns_sub (h : IsDiscChange W L L')
    (hps : IsIntervalBundleWithZeroSection I J p s) (hE : Module.finrank ℝ E = 2)
    (hL : L.IsRegularShadow I p) (hc : L.shadowCrossings p = ∅) (hL' : L'.IsRegularShadow I p)
    (w : Skein.TurnForms o) :
    Even (Skein.halfTurns I w p L - Skein.halfTurns I w p L') := by
  classical
  have hp := hps.isLineFibred
  have hc' : L'.shadowCrossings p = ∅ := h.crossings ▸ hc
  obtain ⟨T, -, hT⟩ := h.exists_motion hp.contMDiff.continuous hE hL hc hL'
  set Z := ⋃ j, (W j).circleSet L
  obtain ⟨f, hf⟩ := exists_equiv_of_transport hp.contMDiff.continuous hc hc' T hT
  set a : Fin L.numComponents → ℤ := fun i => round (Skein.framingTurn I w p (L.band i) 0 1)
  set b : Fin L'.numComponents → ℤ := fun i => round (Skein.framingTurn I w p (L'.band i) 0 1)
  have hZeven : ∀ i ∈ Z, Even (a i) := fun i hi => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hi
    exact Skein.even_round_of_mem_window hp (hL.immersed i) (W j) fun t =>
      (W j).proj_mem_range_of_mem_tube ((W j).openTube_subset_tube 1 (hj ⟨t, rfl⟩))
  have hrest : ∀ i : ↥(Zᶜ), Even (a i - b (f i)) := fun i => by
    set γ := L.shadowCurve hp.contMDiff hL hc i
    set δ := L'.shadowCurve hp.contMDiff hL' hc' (f i)
    obtain ⟨u, hu, hδ⟩ := SimpleClosedCurve.exists_eq_reparam (γ := γ.move T 1) (δ := δ) (by
      rintro _ ⟨t, rfl⟩
      exact (hf i).subset ⟨γ t, ⟨t, rfl⟩, rfl⟩)
    have hcomp : ∀ t, p (L'.curve (f i) (u t)) = γ.move T 1 t := fun t => congrFun hδ t
    set P : ℝ → TangentBundle J M := L'.band (f i) ∘ u
    have hband : ∀ t, Skein.IsShadowBandAt I p (L'.band (f i)) t := fun t =>
      Skein.isShadowBandAt_band hp.contMDiff (hL'.immersed _ t)
    have hP : ∀ t, Skein.IsShadowBandAt I p P t := fun t => by
      refine ⟨(hband (u t)).band.comp (u := u) hu.contDiff.contDiffAt (hu.deriv_ne_zero t),
        fun h0 => (hband (u t)).shadow ?_⟩
      change differential J I p _ (curveVelocity J (L'.curve (f i) ∘ u) t) = 0 at h0
      erw [curveVelocity_comp (h := u)
        ((L'.contMDiff_curve (f i) (u t)).mdifferentiableAt (by simp))
        (hu.contDiff.differentiable (by simp) t), map_smul] at h0
      exact (smul_eq_zero.1 h0).resolve_left (hu.deriv_ne_zero t)
    obtain ⟨d, hd, hud⟩ := hu.exists_shift
    have hPper : Periodic P 1 := fun t => by
      show L'.band (f i) (u (t + 1)) = L'.band (f i) (u t)
      rw [hud]
      simpa using (L'.isFramedLinkBand.periodic (f i)).int_mul d (u t)
    have hn : Skein.framingTurn I w p P 0 1 = b (f i) := by
      rw [show (b (f i) : ℝ) = _ from Skein.framingTurn_band_eq_round hp (hL'.immersed _)]
      have h1 : u 1 = u 0 + d := by simpa using hud 0
      have hdiff : ∀ t : ℝ, DifferentiableAt ℝ u t := hu.contDiff.differentiable (by simp)
      have hcont : Continuous (deriv u) := hu.contDiff.continuous_deriv (by simp)
      rcases hd with rfl | rfl
      · have hpos : ∀ t, 0 < deriv u t := by
          obtain ⟨c, -, hc0⟩ := exists_hasDerivAt_eq_slope u (deriv u) zero_lt_one
            hu.contDiff.continuous.continuousOn fun x _ => (hdiff x).hasDerivAt
          have hc0' : 0 < deriv u c := by rw [hc0, h1]; simp
          intro t
          by_contra hn'
          obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := t) (b := c) hcont.continuousOn
            (mem_uIcc_of_le (not_lt.1 hn') hc0'.le)
          exact hu.deriv_ne_zero x hx
        have hmono := strictMono_of_deriv_pos hpos
        rw [Skein.framingTurn_comp hp (fun t _ => hdiff t) (fun t _ => hpos t) ?_
          (fun t _ => hband t), h1, Int.cast_one,
          Skein.framingTurn_band_period hp (hL'.immersed _)]
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        rw [uIcc_of_le (hmono.monotone zero_le_one)]
        exact ⟨hmono.monotone ht.1, hmono.monotone ht.2⟩
      · have hneg : ∀ t, deriv u t < 0 := by
          obtain ⟨c, -, hc0⟩ := exists_hasDerivAt_eq_slope u (deriv u) zero_lt_one
            hu.contDiff.continuous.continuousOn fun x _ => (hdiff x).hasDerivAt
          have hc0' : deriv u c < 0 := by rw [hc0, h1]; simp
          intro t
          by_contra hn'
          obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := t) (b := c) hcont.continuousOn
            (mem_uIcc_of_ge hc0'.le (not_lt.1 hn'))
          exact hu.deriv_ne_zero x hx
        have hanti := strictAnti_of_deriv_neg hneg
        rw [Skein.framingTurn_comp_of_neg hp (fun t _ => hdiff t) (fun t _ => hneg t) ?_
          (fun t _ => hband t), show u 0 = u 1 + 1 by rw [h1]; push_cast; ring,
          Skein.framingTurn_band_period hp (hL'.immersed _)]
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        rw [uIcc_of_ge (hanti.antitone zero_le_one)]
        exact ⟨hanti.antitone ht.2, hanti.antitone ht.1⟩
    refine Skein.even_sub_of_homotopy hE hps (Γ := fun q : ℝ × ℝ => γ.move T q.1 q.2)
      (T.contMDiff_toFun.continuous.comp (continuous_fst.prodMk
        (γ.contMDiff_toFun.continuous.comp continuous_snd))) (fun q => ?_)
      (fun c _ => Skein.exists_band_over hE hps (γ.move T c)) (L.isFramedLinkBand.periodic _)
      hPper (fun t => Skein.isShadowBandAt_band hp.contMDiff (hL.immersed _ t)) hP
      (fun t => (T.zero _).symm) hcomp
      (Skein.framingTurn_band_eq_round hp (hL.immersed _)).symm hn
    exact (T.isMoveOn q.1).interior _ (mem_univ _) (hL.isInteriorPoint _ _)
  have hsum : Skein.halfTurns I w p L - Skein.halfTurns I w p L' =
      ∑ i ∈ Z.toFinset, a i + ∑ i : ↥(Zᶜ), (a i - b (f i)) := by
    rw [Finset.sum_sub_distrib, Fintype.sum_equiv f (fun i => b (f i)) b fun _ => rfl,
      ← add_sub_assoc]
    congr 1
    rw [show Skein.halfTurns I w p L = ∑ i, a i from rfl,
      ← Finset.sum_add_sum_compl Z.toFinset]
    congr 1
    rw [← Set.toFinset_compl]
    exact Finset.sum_subtype _ (fun i => by simp) a
  rw [hsum]
  exact (Finset.even_sum _ fun i hi => hZeven i (Set.mem_toFinset.1 hi)).add
    (Finset.even_sum _ fun i _ => hrest i)

variable {R : Type*} [CommRing R]

/-- The value of links without crossing obeys the law of changes in discs. -/
theorem isBracketBase_baseValue (hps : IsIntervalBundleWithZeroSection I J p s)
    (hE : Module.finrank ℝ E = 2) (A : Rˣ) (w : Skein.TurnForms o) :
    IsBracketBase I A w p fun L => L.baseValue I A w p := by
  intro k W L L' _ hL hL' hc h
  have hp := hps.isLineFibred.contMDiff
  have hc' : L'.shadowCrossings p = ∅ := h.crossings ▸ hc
  obtain ⟨T, -, hT⟩ := h.exists_motion hp.continuous hE hL hc hL'
  obtain ⟨hq, hn⟩ := shadow_transport hp hL hc hL' hc' (fun i hi => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hi
    exact (W j).isDiscBoundary_shadowRange hc hj) T hT
  obtain ⟨m, hm⟩ := h.even_halfTurns_sub hps hE hL hc hL' w
  simp only [baseValue, Finsupp.smul_single, smul_eq_mul, hq]
  congr 1
  rw [hn, h.ncard_circles, changeFactor, pow_add]
  rw [show Skein.halfTurns I w p L / 2 = m + Skein.halfTurns I w p L' / 2 by omega,
    show (Skein.halfTurns I w p L - Skein.halfTurns I w p L') / 2 = m by omega,
    zpow_add, Units.val_mul]
  ring

end FramedLink

end Canon
