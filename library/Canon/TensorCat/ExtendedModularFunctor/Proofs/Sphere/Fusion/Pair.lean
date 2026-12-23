/-
The two maps of the ball in a fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Push
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Balls
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.LeftCube
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.RightBall

/-!
# The two balls of a fusion

For a right row of `m` further points the ellipse of the fusion is so wide that its core holds
the places of all these points.  The left ball goes onto the part of the ball below the graph of
the seam and the right ball onto the part above, and the two meet in the images of their discs.

## Main definitions

* `BordismPresentation.ModularFunctor.fusionShape m`: the sizes.
* `BordismPresentation.ModularFunctor.ballPair`: the two maps.
-/

open scoped Topology
open Set Filter Function Metric
open DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The sizes in a fusion with `m` further points on the right. -/
def fusionShape (m : ℕ) : FusionShape where
  wE := 1 / 4 - (1 / 2) ^ m / 64
  core := 1 - (1 / 2) ^ m / 64
  left := 1 / 16
  right := 1 / 16
  wE_mem := by
    have h1 : ((1 / 2 : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
    constructor <;> linarith
  core_mem := by
    have h1 : ((1 / 2 : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
    constructor <;> linarith
  left_mem := ⟨by norm_num, le_rfl⟩
  right_mem := ⟨by norm_num, le_rfl⟩

/-- The places of the further points and the plaque of the pairing lie in the core. -/
theorem abs_div_wE_lt_core {m : ℕ} {y : ℝ}
    (hy : |y| ≤ 1 / 8 ∨ ∃ k < m, |y| ≤ |wordPos k / 2|) :
    |y / (fusionShape m).wE| < (fusionShape m).core := by
  have h1 : ((1 / 2 : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hc : 1 / 4 - (1 / 2 : ℝ) ^ m * (5 / 256) <
      (fusionShape m).core * (fusionShape m).wE := by
    simp only [fusionShape]
    nlinarith [mul_pos h0 h0]
  rw [abs_div, abs_of_pos (fusionShape m).wE_pos, div_lt_iff₀ (fusionShape m).wE_pos]
  rcases hy with hy | ⟨k, hk, hy⟩
  · linarith
  · have hpow : ((1 / 2 : ℝ)) ^ m ≤ (1 / 2) ^ k * (1 / 2) := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hk0 : ((1 / 2 : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : |wordPos k / 2| ≤ max (1 / 8) (1 / 4 - 3 / 8 * (1 / 2) ^ k) := by
      rw [abs_le, wordPos]
      constructor
      · linarith [le_max_left (1 / 8 : ℝ) (1 / 4 - 3 / 8 * (1 / 2) ^ k)]
      · linarith [le_max_right (1 / 8 : ℝ) (1 / 4 - 3 / 8 * (1 / 2) ^ k)]
    rcases le_max_iff.1 (hy.trans this) with h | h <;> linarith

/-- A point of the sphere in front is a point of the top of the cube. -/
theorem spacePoint_spherePoint {w : ℂ} (h : ‖w‖ ≤ 2) :
    spacePoint (spherePoint w) = cubeSpace (1 / 2 - w.im, 1 / 2 + w.re, 1) := by
  rw [spherePoint_eq_planePoint h, cubeSpace_apply]
  simp [spacePoint, coe_planePoint, planeScale, turnSpace, div_eq_mul_inv]
  ring_nf
  simp

theorem leftHole_eq (n m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    leftHole n w = cubeSpace (1 / 2 - w.im, 3 / 4 + (fusionShape m).left * w.re, 1) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  rw [leftHole, spacePoint_spherePoint]
  · simp [Placement.discMap_apply, leftPlacement, fusionShape]
    ring_nf
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [Placement.discMap_apply, leftPlacement]
    linarith [abs_le.2 (show -(1 / 2) ≤ 4⁻¹ + 8⁻¹ / 2 * w.re ∧ 4⁻¹ + 8⁻¹ / 2 * w.re ≤ 1 / 2 by
      constructor <;> linarith), abs_le.2 him]

theorem rightHole_eq (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    rightHole m w = cubeSpace (FusionShape.Lens.rightDisc (fusionShape m) w) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  rw [rightHole, spacePoint_spherePoint]
  · simp [Placement.discMap_apply, wordPlacement, wordPos, fusionShape,
      FusionShape.Lens.rightDisc]
    ring_nf
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [Placement.discMap_apply, wordPlacement, wordPos]
    linarith [abs_le.2 (show -(1 / 2) ≤ 2⁻¹ - 3 / 4 + 8⁻¹ / 2 * w.re ∧
      2⁻¹ - 3 / 4 + 8⁻¹ / 2 * w.re ≤ 1 / 2 by constructor <;> linarith), abs_le.2 him]

namespace FusionShape

variable (σ : FusionShape) {δ : ℝ}

theorem seamGraph_mem (r : ℝ) : σ.seamGraph r ∈ Icc (37 / 64 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := σ.rim_mem r
  constructor <;> simp only [seamGraph] <;> linarith

/-- A point of the seam comes from the discs. -/
theorem exists_disc_of_seam {q : ℝ × ℝ × ℝ} (hq : ‖σ.ell q‖ ≤ 1)
    (hz : q.2.2 = σ.seamGraph ‖σ.ell q‖) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ (‖σ.ell q‖ < 1 → ‖w‖ < 1) ∧
      σ.ellPoint (kink (1 / 60) (1 / 60 * (8 / σ.wE)) σ.core w) (σ.seamGraph ‖w‖) = q := by
  have hb : σ.core > 1 / 60 * (8 / σ.wE) := σ.mul_lt_core ⟨σ.one_le_eight_div, le_rfl⟩
  have h0 : (0 : ℝ) < 1 / 60 * (8 / σ.wE) :=
    mul_pos (by norm_num) (div_pos (by norm_num) σ.wE_pos)
  obtain ⟨w, hw⟩ := (bijective_kink (R := σ.core) (by norm_num) h0 σ.radius_lt_core hb).surjective
    (σ.ell q)
  have hiff := norm_kink_le_iff (R := σ.core) (by norm_num) h0 σ.radius_lt_core hb w
  rw [hw] at hiff
  by_cases hc : ‖σ.ell q‖ ≤ σ.core
  · have hw' := hiff.1 hc
    refine ⟨w, hw'.trans σ.core_mem.2.le, fun _ => hw'.trans_lt σ.core_mem.2, ?_⟩
    rw [hw, seamGraph, σ.rim_of_le hw', ← σ.rim_of_le hc]
    exact (congrArg _ hz.symm).trans (σ.ellPoint_ell q)
  · have hw' : σ.core ≤ ‖w‖ := le_of_not_ge fun h => hc (hiff.2 h)
    rw [kink_of_ge hw'] at hw
    rw [← hw] at hq hz
    refine ⟨w, hq, fun h => hw ▸ h, ?_⟩
    rw [kink_of_ge hw', ← hz, hw, σ.ellPoint_ell]

/-- The left map of the cube has positive heights below the graph of the seam. -/
theorem leftCube_mem (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {p : ℝ × ℝ × ℝ} (hp : p ∈ cubeSlice) :
    0 < (σ.leftCube δ p).2.2 ∧ (σ.leftCube δ p).2.2 ≤ σ.seamGraph ‖σ.ell (σ.leftCube δ p)‖ :=
  (σ.image_leftCube hδ hδ' ▸ mem_image_of_mem _ hp :
    σ.leftCube δ p ∈ {p | 0 < p.2.2 ∧ p.2.2 ≤ σ.seamGraph ‖σ.ell p‖})

theorem continuousOn_leftBall (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ContinuousOn (coneMap (σ.leftCube δ)) (spaceBall 1) :=
  continuousOn_coneMap σ.continuous_leftCube.continuousOn
    (fun _ _ h => σ.leftCube_of_outside h) (show (0 : ℝ) < 223 / 400 by norm_num)
    fun p _ h => by rw [σ.leftCube_of_low hδ hδ' h]; rfl

theorem injOn_leftBall (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    InjOn (coneMap (σ.leftCube δ)) (spaceBall 1) :=
  injOn_coneMap (σ.injective_leftCube hδ).injOn fun _ hp => (σ.leftCube_mem hδ hδ' hp).1

/-- The seam is the image of the disc of the left ball. -/
theorem exists_eq_disc_of_seam (hδ : 0 < δ) {p : ℝ × ℝ × ℝ}
    (hq : ‖σ.ell (σ.leftCube δ p)‖ ≤ 1)
    (hz : (σ.leftCube δ p).2.2 = σ.seamGraph ‖σ.ell (σ.leftCube δ p)‖) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ (‖σ.ell (σ.leftCube δ p)‖ < 1 → ‖w‖ < 1) ∧
      p = (1 / 2 - w.im, 3 / 4 + σ.left * w.re, 1) ∧
      σ.ellPoint (kink (1 / 60) (1 / 60 * (8 / σ.wE)) σ.core w) (σ.seamGraph ‖w‖) =
        σ.leftCube δ p := by
  obtain ⟨w, hw, hw', e⟩ := σ.exists_disc_of_seam hq hz
  exact ⟨w, hw, hw', σ.injective_leftCube hδ (e.symm.trans (σ.leftCube_disc hδ hw).symm), e⟩

theorem leftBall_side {v : ℝ × ℝ × ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hv : v ∈ spaceBall 1) :
    (0 ≤ v.2.2 → 0 ≤ (coneMap (σ.leftCube δ) v).2.2) ∧
      (v.2.2 ≤ 0 → (coneMap (σ.leftCube δ) v).2.2 ≤ 0) := by
  by_cases hf : v.2.1 < 0
  · obtain ⟨c, hc, e⟩ := σ.leftCube_side (δ := δ) (spaceCube v)
    have hz := (σ.leftCube_mem hδ hδ'
      ⟨spaceCube_height_pos hf, spaceCube_height_le_one_iff.2 hv⟩).1.le
    have hx : (spaceCube v).1 - 1 / 2 = v.2.2 / v.2.1 := by simp [spaceCube]
    rw [hx] at e
    have hfac := mul_nonneg hz (planeScale_pos (turnSpace (σ.leftCube δ (spaceCube v)))).le
    rw [coneMap_of_front hf, cubeSpace_apply]
    refine ⟨fun h => mul_nonneg hfac ?_, fun h => mul_nonpos_of_nonneg_of_nonpos hfac ?_⟩
    · nlinarith [mul_nonneg hc.le (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos h hf.le))]
    · nlinarith [mul_nonneg hc.le (div_nonneg_of_nonpos h hf.le)]
  · rw [coneMap_of_not_front hf]
    exact ⟨id, id⟩

/-- The sphere goes to the sphere outside the open disc. -/
theorem sqRadius_leftBall_eq_one_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {v : ℝ × ℝ × ℝ}
    (hv : v ∈ spaceBall 1) :
    sqRadius (coneMap (σ.leftCube δ) v) = 1 ↔ sqRadius v = 1 ∧
      v ∉ (fun w : ℂ => cubeSpace (1 / 2 - w.im, 3 / 4 + σ.left * w.re, 1)) '' ball 0 1 := by
  by_cases hf : v.2.1 < 0
  swap
  · rw [coneMap_of_not_front hf, and_iff_left]
    rintro ⟨w, -, rfl⟩
    exact hf (cubeSpace_front one_pos)
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ cubeSlice, cubeSpace p = v :=
    ⟨spaceCube v, ⟨spaceCube_height_pos hf, spaceCube_height_le_one_iff.2 hv⟩,
      cubeSpace_spaceCube hf⟩
  obtain ⟨h0, h1⟩ := σ.leftCube_mem hδ hδ' hp
  set q := σ.spreadMap (squashMap (3 / 4) p) with hq
  set τ := σ.rim ‖σ.ell (σ.magnify σ.leftFactor q)‖ with hτ
  have hell : σ.ell (σ.leftCube δ p) = σ.ell (σ.magnify σ.leftFactor q) := rfl
  have hzq : (σ.magnify σ.leftFactor q).2.2 = p.2.2 := rfl
  have hform : (σ.leftCube δ p).2.2 =
      (1 - τ) * seamHeight (topShift δ p.2.2) + τ * p.2.2 := rfl
  have hs : seamHeight (topShift δ p.2.2) ≤ 37 / 64 := by
    rw [← seamHeight_two, ← topShift_one hδ]
    exact strictMono_seamHeight.monotone ((strictMono_topShift hδ).monotone hp.2)
  obtain ⟨ht0, ht1⟩ := σ.rim_mem ‖σ.ell (σ.magnify σ.leftFactor q)‖
  rw [coneMap_cubeSpace hp.1, sqRadius_cubeSpace, sqRadius_cubeSpace,
    pow_eq_one_iff_of_nonneg h0.le two_ne_zero, pow_eq_one_iff_of_nonneg hp.1.le two_ne_zero]
  constructor
  · intro h
    have hτ1 : τ = 1 := by
      refine le_antisymm ht1 (le_of_not_gt fun hlt => ?_)
      nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left hp.2 ht0]
    have hp1 : p.2.2 = 1 := by
      rw [hform, hτ1] at h
      linarith
    refine ⟨hp1, ?_⟩
    rintro ⟨w, hw, e⟩
    have hw' := mem_ball_zero_iff.1 hw
    obtain rfl : (1 / 2 - w.im, 3 / 4 + σ.left * w.re, 1) = p := by
      have := congrArg spaceCube e
      rwa [spaceCube_cubeSpace one_pos, spaceCube_cubeSpace hp.1] at this
    rw [σ.leftCube_disc hδ hw'.le] at h
    have hrim : σ.rim ‖w‖ = 1 := by
      have h' : σ.seamGraph ‖w‖ = 1 := h
      rw [seamGraph] at h'
      linarith
    exact absurd (σ.rim_eq_one_iff.1 hrim) (not_le.2 hw')
  · rintro ⟨hp1, hn⟩
    have hgraph : (σ.leftCube δ p).2.2 = σ.seamGraph ‖σ.ell (σ.leftCube δ p)‖ := by
      rw [hform, hp1, topShift_one hδ, seamHeight_two, hell, seamGraph, hτ]
      ring
    rw [hgraph]
    rcases le_or_gt 1 ‖σ.ell (σ.leftCube δ p)‖ with hlt | hlt
    · rw [seamGraph, σ.rim_of_ge hlt]
      norm_num
    · obtain ⟨w, -, hw', e, -⟩ := σ.exists_eq_disc_of_seam hδ hlt.le hgraph
      exact absurd ⟨w, mem_ball_zero_iff.2 (hw' hlt), by rw [e]⟩ hn

variable {σ} in
/-- **The two parts make up the ball.** -/
theorem Lens.cover (L : σ.Lens) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    coneMap (σ.leftCube δ) '' spaceBall 1 ∪ L.rightMap δ '' spaceBall 1 = spaceBall 1 := by
  rw [L.image_rightMap hδ hδ']
  refine Subset.antisymm (union_subset ?_ ?_) fun v hv => ?_
  · intro v hv
    rcases (mem_image_coneMap_iff fun p hp => (σ.leftCube_mem hδ hδ' hp).1).1 hv with h | ⟨hf, hq⟩
    · exact h.2
    · rw [σ.image_leftCube hδ hδ'] at hq
      exact spaceCube_height_le_one_iff.1 (hq.2.trans (σ.seamGraph_mem _).2)
  · rintro _ ⟨q, hq, rfl⟩
    exact cubeSpace_mem_spaceBall
      ⟨lt_of_lt_of_le (by norm_num) ((σ.seamGraph_mem _).1.trans hq.2.1), hq.2.2⟩
  · rw [mem_union, mem_image_coneMap_iff fun p hp => (σ.leftCube_mem hδ hδ' hp).1,
      σ.image_leftCube hδ hδ']
    by_cases hf : v.2.1 < 0
    swap
    · exact Or.inl (Or.inl ⟨hf, hv⟩)
    have hle := spaceCube_height_le_one_iff.2 hv
    rcases le_or_gt (spaceCube v).2.2 (σ.seamGraph ‖σ.ell (spaceCube v)‖) with h | h
    · exact Or.inl (Or.inr ⟨hf, spaceCube_height_pos hf, h⟩)
    · refine Or.inr ⟨spaceCube v, ⟨le_of_not_gt fun h1 => ?_, h.le, hle⟩, cubeSpace_spaceCube hf⟩
      rw [seamGraph, σ.rim_of_ge h1.le] at h
      linarith

variable {σ} in
/-- **The two parts meet in the images of the discs.** -/
theorem Lens.eq_iff (L : σ.Lens) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {v v' : ℝ × ℝ × ℝ}
    (hv : v ∈ spaceBall 1) (hv' : v' ∈ spaceBall 1) :
    coneMap (σ.leftCube δ) v = L.rightMap δ v' ↔
      ∃ w ∈ closedBall (0 : ℂ) 1, v = cubeSpace (1 / 2 - w.im, 3 / 4 + σ.left * w.re, 1) ∧
        v' = cubeSpace (Lens.rightDisc σ (seamReflection w)) := by
  constructor
  · intro h
    obtain ⟨q, hq, e⟩ : L.rightMap δ v' ∈ cubeSpace '' σ.aboveSeam :=
      L.image_rightMap hδ hδ' ▸ mem_image_of_mem _ hv'
    have hq0 : 0 < q.2.2 := lt_of_lt_of_le (by norm_num) ((σ.seamGraph_mem _).1.trans hq.2.1)
    rw [← e] at h
    have hf : v.2.1 < 0 := by
      by_contra hf
      rw [coneMap_of_not_front hf] at h
      exact hf (h ▸ cubeSpace_front hq0)
    have hs : spaceCube v ∈ cubeSlice :=
      ⟨spaceCube_height_pos hf, spaceCube_height_le_one_iff.2 hv⟩
    obtain ⟨h0, h1⟩ := σ.leftCube_mem hδ hδ' hs
    rw [coneMap_of_front hf] at h
    have hq' := congrArg spaceCube h
    rw [spaceCube_cubeSpace h0, spaceCube_cubeSpace hq0] at hq'
    subst hq'
    obtain ⟨w, hw, -, hp, he⟩ := σ.exists_eq_disc_of_seam hδ hq.1 (le_antisymm h1 hq.2.1)
    refine ⟨w, mem_closedBall_zero_iff.2 hw, by rw [← hp, cubeSpace_spaceCube hf], ?_⟩
    have hw' : ‖seamReflection w‖ ≤ 1 := by rwa [norm_seamReflection]
    refine L.injOn_rightMap hδ hδ' hv' (cubeSpace_mem_spaceBall ⟨one_pos, le_rfl⟩) ?_
    rw [L.rightMap_disc hδ hδ' hw', seamReflection_seamReflection, norm_seamReflection, he, e]
  · rintro ⟨w, hw, rfl, rfl⟩
    have hw' := mem_closedBall_zero_iff.1 hw
    rw [coneMap_cubeSpace one_pos, σ.leftCube_disc hδ hw',
      L.rightMap_disc hδ hδ' (by rwa [norm_seamReflection]), seamReflection_seamReflection,
      norm_seamReflection]

/-- Near a point of the top at some distance from the ellipse along the row nothing moves. -/
theorem leftBall_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2)
    (hy : 1 / 4 < |p.2.1 - 3 / 4|) :
    coneMap (σ.leftCube δ) =ᶠ[𝓝 (cubeSpace p)] id := by
  have hc : ContinuousAt (fun v => |(spaceCube v).2.1 - 3 / 4|) (cubeSpace p) :=
    (((continuous_fst.comp continuous_snd).continuousAt.comp
      (contDiffAt_spaceCube (cubeSpace_front hp)).continuousAt).sub continuousAt_const).abs
  filter_upwards [hc.eventually_const_lt (show 1 / 4 < |(spaceCube (cubeSpace p)).2.1 - 3 / 4| by
    rwa [spaceCube_cubeSpace hp])] with v hv
  exact coneMap_eq_self fun _ => σ.leftCube_of_far hv.le

variable {σ} in
/-- Near a point of the top over the core nothing moves. -/
theorem Lens.rightBall_eventuallyEq (L : σ.Lens) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {y : ℝ}
    (hy : |(y - 3 / 4) / σ.wE| < σ.core) :
    L.rightMap δ =ᶠ[𝓝[spaceBall 1] cubeSpace (1 / 2, y, 1)] id := by
  have hp : (0 : ℝ) < ((1 / 2, y, 1) : ℝ × ℝ × ℝ).2.2 := one_pos
  have hc := (contDiffAt_spaceCube (cubeSpace_front hp)).continuousAt
  have he : spaceCube (cubeSpace (1 / 2, y, 1)) = (1 / 2, y, 1) := spaceCube_cubeSpace hp
  have h1 : ∀ᶠ v in 𝓝 (cubeSpace (1 / 2, y, 1)), v.2.1 < 0 ∧ ‖σ.ell (spaceCube v)‖ < σ.core ∧
      |(spaceCube v).1 - 1 / 2| < L.depth ∧ 301 / 500 < (spaceCube v).2.2 := by
    refine (isOpen_front.eventually_mem (cubeSpace_front hp)).and ?_
    refine (Tendsto.eventually_lt_const ?_
      ((σ.continuous_ell.norm.continuousAt.comp hc).tendsto)).and
      ((Tendsto.eventually_lt_const ?_ ((((continuous_fst.continuousAt).comp hc).sub
        continuousAt_const).abs.tendsto)).and
        (Tendsto.eventually_const_lt ?_
          (((continuous_snd.comp continuous_snd).continuousAt.comp hc).tendsto)))
    · simp only [comp_apply, he]
      rw [show σ.ell (1 / 2, y, 1) = (((y - 3 / 4) / σ.wE : ℝ) : ℂ) by
        apply Complex.ext <;> simp [ell], Complex.norm_real]
      exact hy
    · show |(spaceCube (cubeSpace (1 / 2, y, 1))).1 - 1 / 2| < _
      rw [he]
      simpa using L.depth_pos
    · simp only [comp_apply, he]
      norm_num
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv'
  obtain ⟨hf, he, hx, hz⟩ := hv
  have := L.rightMap_of_top (δ := δ) hδ hδ' (p := spaceCube v)
    ⟨hz.le, spaceCube_height_le_one_iff.2 hv'⟩ he.le hx.le
  rwa [cubeSpace_spaceCube hf] at this

end FusionShape

theorem image_leftHole (n m : ℕ) :
    leftHole n '' ball 0 1 = (fun w : ℂ => cubeSpace
      (1 / 2 - w.im, 3 / 4 + (fusionShape m).left * w.re, 1)) '' ball 0 1 :=
  image_congr fun _ hw => leftHole_eq n m (mem_ball_zero_iff.1 hw).le

theorem image_rightHole (m : ℕ) :
    rightHole m '' ball 0 1 =
      (fun w => cubeSpace (FusionShape.Lens.rightDisc (fusionShape m) w)) '' ball 0 1 :=
  image_congr fun _ hw => rightHole_eq m (mem_ball_zero_iff.1 hw).le

/-- **The two maps of the ball in a fusion.** -/
def ballPair (n : ℕ) {m : ℕ} (L : (fusionShape m).Lens) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    BallPair n m where
  left := coneMap ((fusionShape m).leftCube δ)
  right := L.rightMap δ
  continuousOn_left := (fusionShape m).continuousOn_leftBall hδ hδ'
  continuousOn_right := L.continuousOn_rightMap hδ hδ'
  injOn_left := (fusionShape m).injOn_leftBall hδ hδ'
  injOn_right := L.injOn_rightMap hδ hδ'
  cover := L.cover hδ hδ'
  eq_iff v hv v' hv' := by
    rw [L.eq_iff hδ hδ' hv hv']
    refine exists_congr fun w => and_congr_right fun hw => ?_
    have hw' := mem_closedBall_zero_iff.1 hw
    rw [leftHole_eq n m hw', rightHole_eq m (by rwa [norm_seamReflection])]
  left_sphere v hv := by
    rw [image_leftHole n m]
    exact (fusionShape m).sqRadius_leftBall_eq_one_iff hδ hδ' hv
  right_sphere v hv := by
    rw [image_rightHole]
    exact L.sqRadius_rightMap_eq_one_iff hδ hδ' hv
  left_side _ hv _ := (fusionShape m).leftBall_side hδ hδ' hv
  right_side _ hv _ := L.rightMap_side hδ hδ' hv
  left_mark k _ := by
    obtain ⟨h1, h2⟩ := frontPos_mem k
    have h : ‖(frontPos k : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [spacePoint_spherePoint h]
    refine (FusionShape.leftBall_eventuallyEq _ one_pos ?_).filter_mono nhdsWithin_le_nhds
    simp only [Complex.ofReal_re]
    exact lt_abs.2 (Or.inr (by linarith))
  right_mark k hk := by
    obtain ⟨h1, h2⟩ := (wordPlacement (k + 1 + 1)).pos_mem (k + 1) (Nat.lt_succ_self _)
    have h : ‖(wordPos (k + 1) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [show -(1 / 2) < wordPos (k + 1) from h1,
        show wordPos (k + 1) < 1 / 2 from h2]
    rw [spacePoint_spherePoint h]
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    refine L.rightBall_eventuallyEq hδ hδ' (abs_div_wE_lt_core (Or.inr ⟨k, hk, le_of_eq ?_⟩))
    rw [wordPos_succ]
    congr 1
    ring
  left_back _ _ h := coneMap_of_not_front (not_lt.2 h)

end BordismPresentation.ModularFunctor

end
