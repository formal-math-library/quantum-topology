import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryPathWord
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# An arc parallel to the boundary in a normal diagram

If an arc of a diagram in normal position is homotopic rel ends, off the marked points, to an arc
that bounds, with part of the boundary, an embedded disc whose marked points all lie on the
boundary, then the colouring has a chain: the disc less its marked points and the homotopy lift
to the word covering, so the word of the arc is that of the turns along the boundary.

## Main results

* `Canon.IdealTriangulation.IsNormalWithColour.hasBoundaryChain_of_halfDisc`
-/

noncomputable section

open Set Filter Metric
open scoped Manifold Topology

namespace Canon

/-- A convex part of the closed disc less points of its circle is convex. -/
lemma convex_sdiff_of_subset_sphere {C P : Set ℂ} (hC : Convex ℝ C) (hCD : C ⊆ closedBall 0 1)
    (hP : P ⊆ sphere 0 1) : Convex ℝ (C \ P) := by
  refine convex_iff_openSegment_subset.2 fun x hx y hy z hz => ⟨hC.openSegment_subset hx.1 hy.1 hz,
    fun hzP => ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · rw [openSegment_same] at hz
    exact hx.2 (hz ▸ hzP)
  have hb := openSegment_subset_ball_of_ne (hCD hx.1) (hCD hy.1) hne hz
  exact (mem_ball.1 hb).ne (mem_sphere.1 (hP hzP))

/-- The lower half of the unit circle over the diameter. -/
def lowerCircle (x : ℝ) : ℂ := ⟨x, -√(1 - x ^ 2)⟩

/-- The real part along the lower half circle is the parameter. -/
@[simp] lemma lowerCircle_re (x : ℝ) : (lowerCircle x).re = x := rfl

/-- The lower half circle is continuous. -/
lemma continuous_lowerCircle : Continuous lowerCircle := by
  have : lowerCircle = fun x => Complex.equivRealProdCLM.symm (x, -√(1 - x ^ 2)) := by
    funext x
    apply Complex.ext <;> simp [lowerCircle]
  rw [this]
  fun_prop

/-- The lower half circle lies on the circle, below the diameter. -/
lemma lowerCircle_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖lowerCircle x‖ = 1 ∧ (lowerCircle x).im ≤ 0 := by
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  refine ⟨?_, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  rw [Complex.norm_def, Real.sqrt_eq_one]
  show x * x + -√(1 - x ^ 2) * -√(1 - x ^ 2) = 1
  nlinarith [Real.mul_self_sqrt h]

/-- The lower half circle joins `-1` to `1`. -/
lemma lowerCircle_ends : lowerCircle (-1) = -1 ∧ lowerCircle 1 = 1 := by
  constructor <;> apply Complex.ext <;> simp [lowerCircle]

/-- On one closed half of the circle the real part determines the point. -/
lemma eq_of_re_eq_of_im_nonneg {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hz' : 0 ≤ z.im)
    (hw' : 0 ≤ w.im) (h : z.re = w.re) : z = w := by
  refine Complex.ext h ?_
  have h₁ : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have h₂ : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  refine (pow_left_inj₀ hz' hw' two_ne_zero).1 ?_
  rw [h] at h₁
  nlinarith

namespace IdealTriangulation.IsNormalWithColour

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S} {α : Tangle S.punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

/-- **An arc parallel to the boundary gives a chain**: if an arc of a normal diagram is homotopic
rel ends, off the marked points, to an injective path along one half of the circle of an embedded
disc, the other half in the boundary and the marked points of the disc on the boundary, then the
colouring has a chain. -/
theorem hasBoundaryChain_of_halfDisc (hn : T.IsNormalWithColour α c) (hG : T.gluing.HasNoEar)
    (i : Fin α.numArcs) {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    {H : ℝ × ℝ → S.punctured} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hH₁ : ∀ u ∈ Icc (0 : ℝ) 1, (H (1, u) : S.carrier) = α.arcShadow i u)
    (hHe : ∀ v ∈ Icc (0 : ℝ) 1, H (v, 0) = H (0, 0) ∧ H (v, 1) = H (0, 1))
    (hγi : InjOn (fun u => (H (0, u) : S.carrier)) (Icc 0 1))
    (harc : (fun u => (H (0, u) : S.carrier)) '' Icc 0 1 =
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im})
    (hlow : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ S.boundary)
    (hmark : ∀ x ∈ S.marked, x ∈ range f → x ∈ S.boundary) : T.gluing.HasBoundaryChain c := by
  classical
  let : TopologicalSpace (FreeGroup (Fin T.numEdges)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin T.numEdges)) := ⟨rfl⟩
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  set F : ℂ → S.carrier := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f ⟨0, h0⟩
  have hFf : ∀ z : closedBall (0 : ℂ) 1, F z = f z := fun z => dif_pos z.2
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => (hFf z).symm
  have hFi : InjOn F (closedBall 0 1) := fun z hz w hw e =>
    congrArg Subtype.val (hf.injective ((hFf ⟨z, hz⟩).symm.trans (e.trans (hFf ⟨w, hw⟩))))
  -- marked points of the disc lie on the open lower half of the circle
  have hmk : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ S.marked → ‖z‖ = 1 ∧ z.im < 0 := by
    intro z hz hzm
    have hbd : F z ∈ S.boundary := hmark _ hzm ⟨⟨z, hz⟩, (hFf ⟨z, hz⟩).symm⟩
    have hn1 : ‖z‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun hlt => ?_)
      set e := Complex.orthonormalBasisOneI.repr with he
      have hsub : (e.symm ⁻¹' ball (0 : ℂ) 1) ⊆ e.symm ⁻¹' closedBall (0 : ℂ) 1 :=
        preimage_mono ball_subset_closedBall
      have hint : (𝓡∂ 2).IsInteriorPoint (F (e.symm (e z))) :=
        isInteriorPoint_of_plane_injOn (γ := F ∘ e.symm) (isOpen_ball.preimage e.symm.continuous)
          (hFc.comp e.symm.continuous.continuousOn hsub)
          (fun v hv w hw he => e.symm.injective (hFi (hsub hv) (hsub hw) he))
          (by simpa using hlt)
      rw [e.symm_apply_apply] at hint
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hint hbd
    refine ⟨hn1, not_le.1 fun him => ?_⟩
    obtain ⟨u, -, hu⟩ := harc.superset (mem_image_of_mem f
      (show (⟨z, hz⟩ : closedBall (0 : ℂ) 1) ∈ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧
        0 ≤ (w : ℂ).im} from ⟨hn1, him⟩))
    have hu' : (H (0, u) : S.carrier) = F z := hu.trans (hFf ⟨z, hz⟩).symm
    exact (H (0, u)).2 (show (H (0, u) : S.carrier) ∈ S.marked from hu' ▸ hzm)
  -- the lift of the disc less its marked points
  set D : Set ℂ := closedBall 0 1 \ {z | z ∈ closedBall 0 1 ∧ F z ∈ S.marked} with hDdef
  have hD : Convex ℝ D := convex_sdiff_of_subset_sphere (convex_closedBall 0 1) subset_rfl
    fun z hz => mem_sphere_zero_iff_norm.2 (hmk z hz.1 hz.2).1
  have hD0 : (0 : ℂ) ∈ D := ⟨h0, fun h => by
    simpa using (hmk 0 h0 h.2).1⟩
  have hDm : ∀ z ∈ D, F z ∉ S.marked := fun z hz h => hz.2 ⟨hz.1, h⟩
  have := hD.contractibleSpace ⟨0, hD0⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let F₀ : C(D, S.punctured) := ⟨fun z => ⟨F z, hDm z z.2⟩, Continuous.subtype_mk
    (hFc.comp_continuous continuous_subtype_val fun z => z.2.1) _⟩
  obtain ⟨k, hk⟩ := T.exists_mem_chartSet (F₀ ⟨0, hD0⟩)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    (T.isCoveringMap_crossingProj T.freeSheets).existsUnique_continuousMap_lifts
    F₀ ⟨0, hD0⟩ _ (T.crossingProj_sheetPoint T.freeSheets hk 1)
  let Le : ℂ → T.CrossingSpace T.freeSheets := fun z =>
    if h : z ∈ D then L ⟨z, h⟩ else L ⟨0, hD0⟩
  have hLe : ContinuousOn Le D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun z =>
      (dif_pos (c := (z : ℂ) ∈ D) (t := fun h => L ⟨z, h⟩) (e := fun _ => L ⟨0, hD0⟩) z.2).symm
  have hLp : ∀ z ∈ D, (T.crossingProj T.freeSheets (Le z)).1 = F z := fun z hz => by
    simp only [Le, dif_pos hz]
    exact congrArg Subtype.val (congrFun hL ⟨z, hz⟩)
  -- the path in the boundary
  have hlc : MapsTo lowerCircle (Icc (-1) 1) (closedBall (0 : ℂ) 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (lowerCircle_mem hx).1.le
  have hlD : ∀ x ∈ Icc (-1 : ℝ) 1, F (lowerCircle x) ∉ S.marked → lowerCircle x ∈ D :=
    fun x hx hxm => ⟨hlc hx, fun h => hxm h.2⟩
  have hB : T.IsBoundaryPathLift (F ∘ lowerCircle) (Le ∘ lowerCircle) := by
    refine ⟨hFc.comp continuous_lowerCircle.continuousOn hlc, fun x hx y hy e => ?_,
      fun x hx => hlow ⟨⟨_, hlc hx⟩, lowerCircle_mem hx, (hFf ⟨_, hlc hx⟩).symm⟩, ?_, ?_,
      hLe.comp continuous_lowerCircle.continuousOn fun x hx => hlD x hx.1 hx.2,
      fun x hx hxm => hLp _ (hlD x hx hxm), fun p hp hpm => ?_⟩
    · simpa using congrArg Complex.re (hFi (hlc hx) (hlc hy) e)
    · intro h
      simpa [lowerCircle_ends.1] using (hmk _ (hlc (by norm_num)) h).2
    · intro h
      simpa [lowerCircle_ends.2] using (hmk _ (hlc (by norm_num)) h).2
    set q := lowerCircle p
    have hq := hlc hp
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 ((hFc q hq).preimage_mem_nhdsWithin
      ((T.isOpen_cuspNhd T.depth (F q)).mem_nhds (T.mem_cuspNhd T.isSmallDepth_depth.1 hpm)))
    set B : Set ℂ := (closedBall 0 1 ∩ ball q ε) \ {q}
    have hBD : ∀ z ∈ B, z ∈ D ∧ F z ∈ T.cuspNhd T.depth (F q) := fun z hz => by
      have hzV := hεV ⟨hz.1.2, hz.1.1⟩
      refine ⟨⟨hz.1.1, fun h => hzV (.inl ⟨h.2, fun e => hz.2 (hFi hz.1.1 hq e)⟩)⟩, hzV⟩
    have hBc : Convex ℝ B := convex_sdiff_of_subset_sphere
      ((convex_closedBall 0 1).inter (convex_ball q ε)) inter_subset_left
      (singleton_subset_iff.2 (mem_sphere_zero_iff_norm.2 (lowerCircle_mem hp).1))
    have hev : ∀ᶠ x in 𝓝[≠] p, lowerCircle x ∈ B := by
      have hp' : p ∈ Ioo (-1 : ℝ) 1 := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hp with rfl | rfl | h
        · exact absurd (hmk _ hq hpm).2 (by simp [lowerCircle_ends.1])
        · exact absurd (hmk _ hq hpm).2 (by simp [lowerCircle_ends.2])
        · exact h
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hp'.1 hp'.2),
        nhdsWithin_le_nhds ((continuous_lowerCircle.tendsto p).eventually (ball_mem_nhds q hε)),
        eventually_mem_nhdsWithin] with x hx hx' hxp
      exact ⟨⟨hlc hx, hx'⟩, fun e => hxp (by simpa [q] using congrArg Complex.re e)⟩
    obtain ⟨d, hd⟩ := exists_cusp_of_isPreconnected (T := T) (w := T.freeSheets) (v := F q)
      hBc.isPreconnected (hLe.mono fun z hz => (hBD z hz).1)
      (fun z hz => by rw [hLp z (hBD z hz).1]; exact (hBD z hz).2)
      (let ⟨x, hx⟩ := hev.exists; ⟨_, hx⟩)
    exact ⟨d, hev.mono fun x hx => hd _ hx⟩
  -- the arc on the upper half of the circle
  obtain ⟨s, L', t, hc⟩ := hn.exists_crossesAlong i
  set γ : ℝ → S.carrier := fun u => (H (0, u) : S.carrier)
  have hγc : ContinuousOn γ (Icc 0 1) := continuous_subtype_val.comp_continuousOn
    (hH.comp (Continuous.prodMk_right 0).continuousOn fun u hu => ⟨left_mem_Icc.2 zero_le_one, hu⟩)
  have hup : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : closedBall (0 : ℂ) 1,
      (‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im) ∧ f z = γ u := fun u hu =>
    harc.subset (mem_image_of_mem γ hu)
  choose! ψ hψ hψe using hup
  have hψc : ContinuousOn ψ (Icc 0 1) :=
    hf.continuousOn_iff.2 (hγc.congr hψe)
  have hψD : ∀ u ∈ Icc (0 : ℝ) 1, (ψ u : ℂ) ∈ D := fun u hu => ⟨(ψ u).2, fun h => by
    have := (hmk _ (ψ u).2 h.2).2
    linarith [(hψ u hu).2]⟩
  have hzc : ContinuousOn (fun u => (ψ u : ℂ)) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hψc
  have hri : InjOn (fun u => (ψ u : ℂ).re) (Icc 0 1) := fun u hu v hv e => by
    refine hγi hu hv ?_
    rw [← hψe u hu, ← hψe v hv, Subtype.ext (eq_of_re_eq_of_im_nonneg (hψ u hu).1 (hψ v hv).1
      (hψ u hu).2 (hψ v hv).2 e)]
  have hrc : ContinuousOn (fun u => (ψ u : ℂ).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hzc
  have honto : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → ∃ u ∈ Icc (0 : ℝ) 1, (ψ u : ℂ) = z := by
    intro z hz hz'
    obtain ⟨u, hu, hue⟩ := harc.superset (mem_image_of_mem f
      (show (⟨z, mem_closedBall_zero_iff.2 hz.le⟩ : closedBall (0 : ℂ) 1) ∈
        {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im} from ⟨hz, hz'⟩))
    exact ⟨u, hu, congrArg Subtype.val (hf.injective ((hψe u hu).trans hue))⟩
  obtain ⟨u₁, hu₁, e₁⟩ := honto 1 (by simp) (by simp)
  obtain ⟨u₂, hu₂, e₂⟩ := honto (-1) (by simp) (by simp)
  have hre : ∀ u ∈ Icc (0 : ℝ) 1, (ψ u : ℂ).re ≤ 1 ∧ -1 ≤ (ψ u : ℂ).re := fun u hu => by
    have h := (Complex.abs_re_le_norm (ψ u : ℂ)).trans_eq (hψ u hu).1
    exact ⟨(abs_le.1 h).2, (abs_le.1 h).1⟩
  have hends : (ψ 0 : ℂ) = 1 ∧ (ψ 1 : ℂ) = -1 ∨ (ψ 0 : ℂ) = -1 ∧ (ψ 1 : ℂ) = 1 := by
    have h₀ := left_mem_Icc.2 (zero_le_one' ℝ)
    have h₁ := right_mem_Icc.2 (zero_le_one' ℝ)
    have r₁ : (ψ u₁ : ℂ).re = 1 := by simp [e₁]
    have r₂ : (ψ u₂ : ℂ).re = -1 := by simp [e₂]
    rcases hrc.strictMonoOn_of_injOn_Icc' zero_le_one hri with hm | hm
    · have a : u₁ = 1 := hu₁.2.eq_of_not_lt fun h => by linarith [hm hu₁ h₁ h, (hre 1 h₁).1]
      have b : u₂ = 0 := (hu₂.1.eq_of_not_lt fun h => by linarith [hm h₀ hu₂ h, (hre 0 h₀).2]).symm
      exact .inr ⟨b ▸ e₂, a ▸ e₁⟩
    · have a : u₁ = 0 := (hu₁.1.eq_of_not_lt fun h => by linarith [hm h₀ hu₁ h, (hre 0 h₀).1]).symm
      have b : u₂ = 1 := hu₂.2.eq_of_not_lt fun h => by linarith [hm hu₂ h₁ h, (hre 1 h₁).2]
      exact .inl ⟨a ▸ e₁, b ▸ e₂⟩
  -- the lift of the homotopy
  have hΓ₀ : ContinuousOn (fun u => Le (ψ u)) (Icc 0 1) := hLe.comp hzc hψD
  have hΓ₀p : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (Le (ψ u))).1 = γ u :=
    fun u hu => ((hLp _ (hψD u hu)).trans (hFf _)).trans (hψe u hu)
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hQ : Convex ℝ Q := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Q := ⟨h0I, h0I⟩
  have := hQ.contractibleSpace ⟨_, h00⟩
  have : LocallyPathConnectedSpace Q := hQ.locallyPathConnectedSpace
  have hcov := T.isCoveringMap_crossingProj T.freeSheets
  obtain ⟨M, ⟨hM₀, hM⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨fun q : Q => H q, hH.comp_continuous continuous_subtype_val fun q => q.2⟩ ⟨_, h00⟩ (Le (ψ 0))
    (Subtype.ext (hΓ₀p 0 (left_mem_Icc.2 zero_le_one)))
  let Me : ℝ × ℝ → T.CrossingSpace T.freeSheets := fun q =>
    if h : q ∈ Q then M ⟨q, h⟩ else Le (ψ 0)
  have hMe : ContinuousOn Me Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact M.continuous.congr fun q =>
      (dif_pos (c := (q : ℝ × ℝ) ∈ Q) (t := fun h => M ⟨q, h⟩) (e := fun _ => Le (ψ 0)) q.2).symm
  have hMp : ∀ q ∈ Q, T.crossingProj T.freeSheets (Me q) = H q := fun q hq => by
    simp only [Me, dif_pos hq]
    exact congrFun hM ⟨q, hq⟩
  have hleft : ∀ u ∈ Icc (0 : ℝ) 1, Me (0, u) = Le (ψ u) :=
    hcov.eqOn_of_comp_eqOn isPreconnected_Icc
    (hMe.comp (Continuous.prodMk_right 0).continuousOn fun u hu => ⟨h0I, hu⟩) hΓ₀
    (fun u hu => (hMp _ ⟨h0I, hu⟩).trans (Subtype.ext (hΓ₀p u hu).symm))
    (left_mem_Icc.2 zero_le_one) ((dif_pos h00).trans hM₀)
  have hfix : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → (∀ v ∈ Icc (0 : ℝ) 1, H (v, r) = H (0, r)) →
      Me (1, r) = Le (ψ r) := fun {r} hr he => by
    rw [← hleft r hr]
    exact hcov.eqOn_of_comp_eqOn isPreconnected_Icc
      (hMe.comp (Continuous.prodMk_left r).continuousOn fun v hv => ⟨hv, hr⟩)
      (continuousOn_const (c := Me (0, r)))
      (fun v hv => (hMp _ ⟨hv, hr⟩).trans ((he v hv).trans (hMp _ ⟨h0I, hr⟩).symm)) h0I rfl
      (right_mem_Icc.2 zero_le_one)
  refine hB.hasBoundaryChain hG hc
    (hMe.comp (Continuous.prodMk_right 1).continuousOn fun u hu =>
      ⟨right_mem_Icc.2 zero_le_one, hu⟩ : ContinuousOn (fun u => Me (1, u)) _)
    (fun u hu => (congrArg Subtype.val (hMp _ ⟨right_mem_Icc.2 zero_le_one, hu⟩)).trans (hH₁ u hu))
    ?_
  simp only [Function.comp_apply, lowerCircle_ends.1, lowerCircle_ends.2]
  rw [hfix (left_mem_Icc.2 zero_le_one) fun v hv => (hHe v hv).1,
    hfix (right_mem_Icc.2 zero_le_one) fun v hv => (hHe v hv).2]
  rcases hends with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

end IdealTriangulation.IsNormalWithColour

end Canon

end
