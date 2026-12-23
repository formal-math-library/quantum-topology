/-
Tests of the push of a surface into the 4-ball, of its trace and of the cut ball.
-/
import Canon.Published3.Knot.PushIn
import Canon.Knot.SpanningSurface
import Canon.Lemmas.Knot.PlaneDiscPush
import Canon.Lemmas.Knot.RadialPush
import Canon.Manifold.BranchedDoubleCoverBall
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests of the push into the 4-ball

* The pushed surfaces are the push-ins of the surface in the sense of `Knot.Link.IsPushedIn`.
* A pushed surface meets the sphere exactly in the link, and different points of the surface go to
  different points.  Two pushes are joined by pushes.
* The flat disc is pushed in by the depth `(1 - |x|²) / 2`.  It is not pushed in when the whole disc
  goes to the same depth, nor when it stays tangent to the sphere.
* The trace of the push is compact and meets the sphere of radius `1 - s` in the points under the
  part of the surface that is pushed to a depth of at least `s`; for `s = 0` this is the whole
  surface.
* The cut ball is star-shaped, so it is contractible, and it is open in the ball and dense.
* Over the cut ball every double cover of the 4-ball that is branched along the pushed surface
  consists of two copies of the cut ball.
-/

namespace Published3.PushInSanity

open Knot Metric Set Topology
open scoped Manifold ContDiff Topology

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} (P : Push L F)

/-! ### Pushed surfaces -/

/-- Property. On the surface the depth is nowhere negative, and it is less than `1`. -/
theorem depth_mem_Ico {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) : P.depth x ∈ Ico 0 1 := by
  by_cases h : x ∈ L.carrier
  · rw [P.depth_eq_zero x h]
    exact ⟨le_rfl, one_pos⟩
  · exact Ioo_subset_Ico_self (P.depth_mem_Ioo x ⟨hx, h⟩)

/-- Property. The official push-ins of a surface with boundary a link are the surfaces pushed in by
a push. -/
theorem isPushedIn_iff {F' : Set (EuclideanSpace ℝ (Fin 4))} :
    L.IsPushedIn F F' ↔ ∃ P : Push L F, F' = pushIn P :=
  ⟨fun ⟨f, h1, h2, h3, h4, h5⟩ => ⟨⟨f, h1, h2, h3, h4⟩, h5⟩,
    fun ⟨P, h⟩ => ⟨P.depth, P.contDiff_depth, P.depth_eq_zero, P.depth_mem_Ioo,
      P.fderiv_depth_pos, h⟩⟩

/-- Property. The pushed surface meets the boundary sphere of the ball exactly in the link, which
has not moved. -/
theorem pushIn_inter_sphere (hL : L.carrier ⊆ F) :
    pushIn P ∩ sphere 0 1 = (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' L.carrier := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hs⟩
    rw [mem_sphere_zero_iff_norm, norm_smul_stereoInv (depth_mem_Ico P hx).2.le] at hs
    have hc : x ∈ L.carrier := by
      by_contra hc
      linarith [(P.depth_mem_Ioo x ⟨hx, hc⟩).1]
    exact ⟨x, hc, by simp [P.depth_eq_zero x hc]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hL hx, by simp [P.depth_eq_zero x hx]⟩, (stereoInv x).2⟩

/-- Property. Different points of the surface go to different points of the ball, and the push is
undone by radial projection to the sphere followed by stereographic projection. -/
theorem stereoProj_pushIn : stereoProj ∘ (fun y => ‖y‖⁻¹ • y) '' pushIn P = F := by
  rw [pushIn, image_image]
  refine (image_congr fun x hx => ?_).trans (image_id F)
  exact stereoProj_normalize_smul_stereoInv (sub_pos.2 (depth_mem_Ico P hx).2) x

/-- Property. Two pushes of a surface are joined by pushes. -/
theorem exists_push_between (Q : Push L F) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ∃ R : Push L F, ∀ x, R.depth x = (1 - s) * P.depth x + s * Q.depth x := by
  have hs' : 0 < 1 - s := sub_pos.2 hs.2
  refine ⟨⟨fun x => (1 - s) * P.depth x + s * Q.depth x, (contDiff_const.mul P.contDiff_depth).add
    (contDiff_const.mul Q.contDiff_depth), fun p hp => ?_, fun p hp => ?_, fun i t w hw h => ?_⟩,
    fun x => rfl⟩
  · simp [P.depth_eq_zero p hp, Q.depth_eq_zero p hp]
  · have h1 := P.depth_mem_Ioo p hp
    have h2 := Q.depth_mem_Ioo p hp
    exact ⟨add_pos (mul_pos hs' h1.1) (mul_pos hs.1 h2.1), by
      nlinarith [mul_lt_mul_of_pos_left h1.2 hs', mul_lt_mul_of_pos_left h2.2 hs.1]⟩
  · have h1 := (P.contDiff_depth.differentiable (by simp) (L i t)).hasFDerivAt.const_mul (1 - s)
    have h2 := (Q.contDiff_depth.differentiable (by simp) (L i t)).hasFDerivAt.const_mul s
    have h3 : HasFDerivAt (fun x => (1 - s) * P.depth x + s * Q.depth x) _ (L i t) := h1.add h2
    rw [h3.fderiv]
    exact add_pos (mul_pos hs' (P.fderiv_depth_pos i t w hw h))
      (mul_pos hs.1 (Q.fderiv_depth_pos i t w hw h))

/-! ### The flat disc -/

/-- Example. The flat disc is pushed in by the depth `(1 - |x|²) / 2`. -/
theorem exists_push_planeDisc :
    ∃ P : Push unknot planeDisc, ∀ x, P.depth x = (1 - ‖x‖ ^ 2) / 2 := by
  refine ⟨⟨discDepth, contDiff_discDepth, fun p => discDepth_eq_zero, fun p => discDepth_mem_Ioo,
    fun i t w hw hne => ?_⟩, fun x => ?_⟩
  · rw [unknot_apply] at hw ⊢
    rw [fderiv_discDepth_unknotCurve]
    linarith [planeDisc_cone_strict hw hne]
  · rw [norm_sq_eq_sum_three]
    show discDepth x = _
    rw [discDepth]
    ring

/-- Non-example. No push of the disc takes the whole disc to the same depth: the boundary stays in
the sphere, and the interior leaves it. -/
theorem not_exists_push_const : ¬ ∃ (P : Push unknot planeDisc) (c : ℝ), ∀ x, P.depth x = c := by
  rintro ⟨P, c, h⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ unknot.carrier := fun h => by
    rw [carrier_unknot] at h
    simpa using h.1
  have h1 := P.depth_eq_zero _ (unknot.apply_mem_carrier 0 0)
  have h2 := (P.depth_mem_Ioo 0 ⟨zero_mem_planeDisc, h0⟩).1
  rw [h] at h1 h2
  exact h2.ne' h1

/-- Non-example. The disc pushed to the depth `(1 - |x|²)² / 4` is tangent to the sphere along its
boundary, so this is no push. -/
theorem not_exists_push_tangent :
    ¬ ∃ P : Push unknot planeDisc, ∀ x, P.depth x = ((1 - ‖x‖ ^ 2) / 2) ^ 2 := by
  rintro ⟨P, h⟩
  have hP : P.depth = fun x => discDepth x ^ 2 := by
    funext x
    rw [h, norm_sq_eq_sum_three, discDepth]
    ring
  have hd := P.fderiv_depth_pos 0 0 (-unknotCurve 0) (neg_unknotCurve_mem_cone 0)
    (fun c => neg_unknotCurve_ne_smul 0 0 c)
  have h' := ((contDiff_discDepth.differentiable (by simp)) (unknot 0 0)).hasFDerivAt.pow 2
  rw [hP, h'.fderiv, discDepth_eq_zero (unknot.apply_mem_carrier 0 0)] at hd
  simp at hd

/-- Value. When the centre of the flat disc is pushed half the way to the centre of the ball, it goes
to the point `(0, 0, 0, -1/2)`.  The point `(0, 0, 0, -3/4)` is on its way, and the point
`(0, 0, 0, -1/4)` is in the cut ball. -/
theorem planeDisc_points (P : Push unknot planeDisc) (h : P.depth 0 = 1 / 2) :
    !₂[0, 0, 0, -1 / 2] ∈ pushIn P ∧ !₂[0, 0, 0, -3 / 4] ∉ cutBall P ∧
      !₂[0, 0, 0, -1 / 4] ∈ cutBall P := by
  have hr : ∀ r : ℝ, r • (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, -r] := fun r => by
    ext i
    fin_cases i <;> simp [stereoInv_apply]
  refine ⟨⟨0, zero_mem_planeDisc, ?_⟩, fun h' => h'.2 (mem_iUnion₂.2
    ⟨1 / 2, by norm_num, 0, zero_mem_planeDisc, ?_⟩), ?_, fun h' => ?_⟩
  · simp only [h, hr]
    norm_num
  · simp only [h, hr]
    norm_num
  · have h' := hr (1 / 4)
    rw [neg_div', eq_comm] at h'
    rw [h', mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere]
    norm_num
  · obtain ⟨t, ht, x, hx, hy⟩ := mem_iUnion₂.1 h'
    have hd := depth_mem_Ico P hx
    have h1 : (1 - t * P.depth x) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
        (1 - 3 / 4 : ℝ) • (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) := by
      rw [hr]
      convert hy using 3
      norm_num
    obtain ⟨h2, rfl⟩ := eq_of_smul_stereoInv_eq
      ((mul_le_of_le_one_left hd.1 ht.2).trans_lt hd.2) (by norm_num) h1
    rw [h] at h2
    linarith [ht.2]

/-! ### The trace -/

/-- Property. The trace consists of the radial segments between the points of the surface in the
sphere and their places in the ball. -/
theorem mem_pushTrace_iff {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ pushTrace P ↔
      ∃ x ∈ F, ∃ r ∈ Icc (1 - P.depth x) 1,
        r • (stereoInv x : EuclideanSpace ℝ (Fin 4)) = y := by
  simp only [pushTrace, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨t, ht, x, hx, h⟩
    have h0 := mul_nonneg ht.1 (depth_mem_Ico P hx).1
    have h1 := mul_le_of_le_one_left (depth_mem_Ico P hx).1 ht.2
    exact ⟨x, hx, _, ⟨by linarith, by linarith⟩, h⟩
  · rintro ⟨x, hx, r, hr, h⟩
    refine ⟨(1 - r) / P.depth x, ⟨div_nonneg (by linarith [hr.2]) (depth_mem_Ico P hx).1,
      div_le_one_of_le₀ (by linarith [hr.1]) (depth_mem_Ico P hx).1⟩, x, hx, ?_⟩
    rcases (depth_mem_Ico P hx).1.eq_or_lt with h0 | h0
    · have hr1 : r = 1 := le_antisymm hr.2 (by linarith [hr.1])
      rw [← h, hr1, sub_self, zero_div, zero_mul, sub_zero]
    · rw [div_mul_cancel₀ _ h0.ne', sub_sub_cancel, h]

/-- Property. The trace joins the surface in the sphere to the pushed surface. -/
theorem subset_pushTrace :
    (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' F ∪ pushIn P ⊆ pushTrace P := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact (mem_pushTrace_iff P).2 ⟨x, hx, 1, ⟨by linarith [(depth_mem_Ico P hx).1], le_rfl⟩,
      one_smul _ _⟩
  · exact (mem_pushTrace_iff P).2 ⟨x, hx, _, ⟨le_rfl, by linarith [(depth_mem_Ico P hx).1]⟩, rfl⟩

/-- Property. The trace meets the sphere of radius `1 - s` in the points that lie under the part of
the surface which is pushed to the depth `s` or deeper. -/
theorem pushTrace_inter_sphere {s : ℝ} (hs : 0 ≤ s) :
    pushTrace P ∩ sphere 0 (1 - s) =
      (fun x => (1 - s) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' {x ∈ F | s ≤ P.depth x} := by
  ext y
  rw [mem_inter_iff, mem_pushTrace_iff]
  constructor
  · rintro ⟨⟨x, hx, r, hr, rfl⟩, h⟩
    have h0 : 0 ≤ r := by linarith [hr.1, (depth_mem_Ico P hx).2]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0]
      at h
    exact ⟨x, ⟨hx, by linarith [hr.1]⟩, by rw [h]⟩
  · rintro ⟨x, ⟨hx, hsx⟩, rfl⟩
    refine ⟨⟨x, hx, 1 - s, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_stereoInv (by linarith [(depth_mem_Ico P hx).2]) x

/-- Property. The trace meets the boundary sphere exactly in the surface. -/
theorem pushTrace_inter_sphere_one :
    pushTrace P ∩ sphere 0 1 = (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' F := by
  have h := pushTrace_inter_sphere P le_rfl
  have hF : {x ∈ F | 0 ≤ P.depth x} = F :=
    sep_eq_self_iff_mem_true.2 fun x hx => (depth_mem_Ico P hx).1
  rw [sub_zero, hF] at h
  rw [h]
  exact image_congr fun x _ => one_smul _ _

/-- Property. The trace of a compact surface is compact. -/
theorem isCompact_pushTrace (hF : IsCompact F) : IsCompact (pushTrace P) := by
  have h : pushTrace P = (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 - p.1 * P.depth p.2) • (stereoInv p.2 : EuclideanSpace ℝ (Fin 4))) '' (Icc 0 1 ×ˢ F) := by
    ext y
    simp only [pushTrace, mem_iUnion, mem_image, exists_prop, Prod.exists, mem_prod, and_assoc]
    exact exists_congr fun t => ⟨fun ⟨ht, x, hx, h⟩ => ⟨x, ht, hx, h⟩,
      fun ⟨x, ht, hx, h⟩ => ⟨ht, x, hx, h⟩⟩
  have hs : Continuous fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp continuous_stereoInv
  rw [h]
  refine (isCompact_Icc.prod hF).image ?_
  exact (continuous_const.sub (continuous_fst.mul
    (P.contDiff_depth.continuous.comp continuous_snd))).smul (hs.comp continuous_snd)

/-! ### The cut ball -/

/-- Property. The cut ball is star-shaped with respect to the centre of the ball. -/
theorem starConvex_cutBall : StarConvex ℝ 0 (cutBall P) := by
  refine starConvex_zero_iff.2 fun y hy t ht0 ht1 => ?_
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy.1
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun h => hy.2 ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_one₀ ht1 (norm_nonneg _) hy1
  · obtain ⟨x, hx, r, hr, h⟩ := (mem_pushTrace_iff P).1 h
    have hr0 : 0 < r := by linarith [hr.1, (depth_mem_Ico P hx).2]
    have hn : r = t * ‖y‖ := by
      have := congrArg norm h
      rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le, norm_smul,
        Real.norm_of_nonneg ht0] at this
    have ht : 0 < t := ht0.lt_of_ne fun h0 => by rw [← h0, zero_mul] at hn; exact hr0.ne' hn
    refine (mem_pushTrace_iff P).2 ⟨x, hx, ‖y‖, ⟨hr.1.trans ?_, hy1⟩, ?_⟩
    · rw [hn]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    · rw [hn, mul_smul] at h
      exact smul_right_injective _ ht.ne' h

/-- Property. The centre of the ball is in the cut ball. -/
theorem zero_mem_cutBall : (0 : EuclideanSpace ℝ (Fin 4)) ∈ cutBall P := by
  refine ⟨mem_closedBall_self zero_le_one, fun h => ?_⟩
  obtain ⟨x, hx, r, hr, h⟩ := (mem_pushTrace_iff P).1 h
  have h0 := congrArg norm h
  have h1 : 0 < r := by linarith [hr.1, (depth_mem_Ico P hx).2]
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_zero, Real.norm_of_nonneg h1.le] at h0
  exact h1.ne' h0

/-- Property. The cut ball is contractible. -/
theorem contractibleSpace_cutBall : ContractibleSpace (cutBall P) :=
  (starConvex_cutBall P).contractibleSpace ⟨0, zero_mem_cutBall P⟩

/-- Property. The cut ball of a compact surface is open in the ball. -/
theorem isOpen_cutBall (hF : IsCompact F) :
    IsOpen (((↑) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ⁻¹'
      cutBall P) := by
  have h : ((↑) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ⁻¹'
      cutBall P = (↑) ⁻¹' (pushTrace P)ᶜ := by
    ext y
    exact and_iff_right y.2
  rw [h]
  exact (isCompact_pushTrace P hF).isClosed.isOpen_compl.preimage continuous_subtype_val

/-- Property. The cut ball of a surface, or of any set without interior points, is dense in the
ball. -/
theorem closure_cutBall (hF : interior F = ∅) : closure (cutBall P) = closedBall 0 1 := by
  refine (closure_minimal (s := cutBall P) sdiff_subset isClosed_closedBall).antisymm ?_
  rw [← closure_ball _ one_ne_zero]
  refine closure_minimal (fun y hy => mem_closure_iff.2 fun U hU hyU => ?_) isClosed_closure
  by_contra h
  have hsub : U ∩ ball 0 1 ⊆ pushTrace P := fun z hz => by
    by_contra hz'
    exact h ⟨z, hz.1, ball_subset_closedBall hz.2, hz'⟩
  obtain ⟨x, hx, r, hr, rfl⟩ := (mem_pushTrace_iff P).1 (hsub ⟨hyU, hy⟩)
  have hr0 : 0 < r := by linarith [hr.1, (depth_mem_Ico P hx).2]
  have hc : Continuous fun x => r • (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
    (continuous_subtype_val.comp continuous_stereoInv).const_smul r
  have hV : (fun x => r • (stereoInv x : EuclideanSpace ℝ (Fin 4))) ⁻¹' (U ∩ ball 0 1) ⊆ F := by
    intro x' hx'
    obtain ⟨x'', hx'', r', hr', h'⟩ := (mem_pushTrace_iff P).1 (hsub hx')
    have := eq_of_smul_stereoInv_eq (f := 1 - r') (f' := 1 - r)
      (by linarith [hr'.1, (depth_mem_Ico P hx'').2]) (by linarith) (by simpa using h')
    exact this.2 ▸ hx''
  exact (hF ▸ interior_maximal hV ((hU.inter isOpen_ball).preimage hc) ⟨hyU, hy⟩ : x ∈ (∅ : Set _))

/-- Property. **The double cover over the cut ball.**  A double cover of the 4-ball branched along
the pushed surface consists, over the cut ball, of two copies of the cut ball: there are two
continuous sections over the cut ball, and every point over it lies on exactly one of them. -/
theorem exists_sections_cutBall {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) 1 M]
    {o : Manifold.Orientation (𝓡∂ 4) M} {π : M → EuclideanSpace ℝ (Fin 4)} (hF : IsCompact F)
    (h : Manifold.IsBranchedDoubleCoverOfBall o π (pushIn P)) :
    ∃ s : Fin 2 → C(cutBall P, M), (∀ i y, π (s i y) = y) ∧
      ∀ q, π q ∈ cutBall P → ∃! i, q ∈ range (s i) := by
  obtain ⟨-, -, -, -, -, hcov, -⟩ := h
  set B := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  set p : π ⁻¹' B → B := B.restrictPreimage π
  -- the cut ball is simply connected and locally path-connected
  let ι : C(cutBall P, B) := ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩
  have hB : LocallyPathConnectedSpace B := (convex_closedBall _ _).locallyPathConnectedSpace
  have hι : IsOpenEmbedding ι := ⟨IsEmbedding.inclusion sdiff_subset, by
    have : range ι = (↑) ⁻¹' cutBall P := range_inclusion sdiff_subset
    rw [this]
    exact isOpen_cutBall P hF⟩
  have := hι.locallyPathConnectedSpace
  have := contractibleSpace_cutBall P
  -- the map is a covering over it
  have hA : ∀ y : B, (y : EuclideanSpace ℝ (Fin 4)) ∈ cutBall P → IsEvenlyCovered p y (Fin 2) :=
    fun y hy => hcov y fun h => hy.2 (subset_pushTrace P (Or.inr h))
  have hcov' : IsCoveringMapOn p ((↑) ⁻¹' cutBall P) := fun y hy =>
    (hA y hy).to_isEvenlyCovered_preimage
  let c : cutBall P := ⟨0, zero_mem_cutBall P⟩
  let e := (hA (ι c) c.2).fiberHomeomorph
  choose S hS hSu using fun i : Fin 2 =>
    hcov'.existsUnique_continuousMap_lifts ι (a₀ := c) (e₀ := e i) (e i).2 fun a => a.2
  refine ⟨fun i => ⟨fun y => S i y, continuous_subtype_val.comp (S i).continuous⟩,
    fun i y => congrArg Subtype.val (congrFun (hS i).2 y), fun q hq => ?_⟩
  -- the section through a given point
  let q' : π ⁻¹' B := ⟨q, hq.1⟩
  obtain ⟨T, ⟨hT, hTp⟩, hTu⟩ := hcov'.existsUnique_continuousMap_lifts ι (a₀ := ⟨π q, hq⟩)
    (e₀ := q') rfl fun a => a.2
  obtain ⟨i, hi⟩ := e.surjective ⟨T c, congrFun hTp c⟩
  have hTi : T = S i := hSu i T ⟨by rw [hi], hTp⟩
  refine ⟨i, ⟨⟨π q, hq⟩, ?_⟩, ?_⟩
  · show (S i ⟨π q, hq⟩ : M) = q
    rw [← hTi, hT]
  · rintro j ⟨y, hy⟩
    have hyq : y = ⟨π q, hq⟩ := Subtype.ext
      ((congrArg Subtype.val (congrFun (hS j).2 y)).symm.trans (congrArg π hy))
    have hTj : S j = T := hTu (S j) ⟨Subtype.ext (by rw [← hyq]; exact hy), (hS j).2⟩
    refine e.injective (Subtype.ext ?_)
    rw [← (hS j).1, ← (hS i).1, hTj, hTi]

end Published3.PushInSanity
