import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Reglue
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.TransferredIsotopy

/-!
# Graphs collared along an embedded cube

A closed graph is collared along an embedded cube when it meets the closed cube only in strands
that cross the middle of the bottom face transversally and in coupons well inside. Then each
strand crosses finitely often, and its part in the open cube consists of segments between
crossings and ends of arcs.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The part of the closed cube at most `ε` above its bottom face. -/
def bottomSlab (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {z | (∀ j, |z j| ≤ 1) ∧ z 1 ≤ -1 + ε}

namespace RibbonTangle

universe u v w

/-- The open cube lies in the closed one. -/
lemma modelBox_subset_closedBox : modelBox ⊆ closedBox := fun _ hz j => (hz j).le

/-- The closed cube is compact. -/
lemma isCompact_closedBox : IsCompact closedBox := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
    (x := (0 : Space)) (r := 2)).subset fun z hz => ?_)
  · rw [show closedBox = ⋂ j, {z : Space | |z j| ≤ 1} by ext; simp [closedBox]]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h : ∀ j, ‖z j‖ ^ 2 ≤ 1 := fun j => by
      rw [Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hz j)
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In the closed cube the graph keeps off the sides and the top; near the bottom its strands
rise in the middle plane, framed as in a drawing, and its coupons stay away from the bottom. -/
structure IsCollared (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (δ : ℝ) :
    Prop where
  pos : 0 < δ
  strand_mem : ∀ e, ∀ t ∈ T.1.domain e, ∀ z ∈ closedBox, T.1.curve e t = φ z →
    |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1
  collar : ∀ e, ∀ t ∈ T.1.domain e, ∀ z ∈ closedBox, T.1.curve e t = φ z → z 1 ≤ -1 + δ →
    z 2 = 0 ∧ ∃ v w : Space, (T.1.velocity e t : E) = mfderiv (𝓡 3) I φ z v ∧
      ((T.1.band e t).2 : E) = mfderiv (𝓡 3) I φ z w ∧
      v 1 ≠ 0 ∧ w 2 = 0 ∧ 0 < v 0 * w 1 - v 1 * w 0
  coupon_mem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ z ∈ closedBox, T.1.coupon c p = φ z →
    z ∈ modelBox ∧ -1 + δ < z 1

/-- A parameter at which a part of a strand in the cube can begin or end. -/
def IsStop (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (e : T.1.Strand)
    (t : ℝ) : Prop :=
  T.1.curve e t ∉ φ '' modelBox ∨ ∃ i, e = Sum.inr i ∧ (t = 0 ∨ t = 1)

/-- A part of a strand in the cube from one stop to the next. -/
structure IsSegment (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (e : T.1.Strand)
    (a b : ℝ) : Prop where
  lt : a < b
  subset : Icc a b ⊆ T.1.domain e
  stop_left : IsStop φ T e a
  stop_right : IsStop φ T e b
  mem : ∀ x ∈ Ioo a b, T.1.curve e x ∈ φ '' modelBox

/-- A strand run affinely, read in space. -/
def liftBand (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (e : T.1.Strand)
    (o d u : ℝ) : TangentBundle (𝓡 3) Space :=
  tangentMap I (𝓡 3) (invFun φ) (T.1.band e (o + d * u))

variable {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {δ : ℝ}

section Lift

variable (hsm : ContMDiff (𝓡 3) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
  (hbij : ∀ q, Bijective (mfderiv (𝓡 3) I φ q))
  {e : T.1.Strand} {o d : ℝ} {D : Set ℝ} (hmaps : MapsTo (fun u => o + d * u) D (T.1.domain e))
  (hrange : ∀ u ∈ D, T.1.curve e (o + d * u) ∈ range φ)
include hsm hemb hbij

include hmaps hrange in
/-- A strand read in space is smooth. -/
lemma contMDiffOn_liftBand :
    ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (liftBand φ T e o d) D := fun u hu => by
  refine (contMDiffAt_tangentMap_invFun hsm hemb hbij (hrange u hu)).comp_contMDiffWithinAt u ?_
  exact ((T.1.contMDiffOn_band e).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn) hmaps) u hu

include hrange in
/-- A strand read in space lies over the strand. -/
lemma tangentMap_liftBand {u : ℝ} (hu : u ∈ D) :
    tangentMap (𝓡 3) I φ (liftBand φ T e o d u) = T.1.band e (o + d * u) :=
  tangentMap_invFun_right hsm hemb hbij (hrange u hu)

omit hsm hemb hbij in
include hrange in
/-- The core of a strand read in space lies over the core. -/
lemma map_liftBand_proj {u : ℝ} (hu : u ∈ D) :
    φ (liftBand φ T e o d u).proj = T.1.curve e (o + d * u) :=
  invFun_eq (hrange u hu)

include hmaps hrange in
/-- The velocity of a strand read in space. -/
lemma smul_velocity_eq {u : ℝ} (hu : u ∈ D) (hD : UniqueMDiffWithinAt 𝓘(ℝ) D u) :
    (d • (T.1.velocity e (o + d * u) : E) : E) =
      mfderiv (𝓡 3) I φ (liftBand φ T e o d u).proj
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => (liftBand φ T e o d x).proj) D u (1 : ℝ)) := by
  refine smul_mfderivWithin_param (hsm.mdifferentiable (by simp))
    (A := fun x => o + d * x) (((hasDerivAt_id u).const_mul d).const_add o |>.congr_deriv
      (mul_one d)) hu hD hmaps
    ((T.1.contMDiffOn_curve e _ (hmaps hu)).mdifferentiableWithinAt (by simp)) ?_
    fun x hx => (map_liftBand_proj hrange hx).symm
  exact (((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : Space → Type _))
    |>.comp_contMDiffOn (contMDiffOn_liftBand hsm hemb hbij hmaps hrange)) u hu
      ).mdifferentiableWithinAt (by simp)

include hmaps hrange in
/-- A strand read in space is immersed, with a framing nowhere tangent to it. -/
lemma linearIndependent_liftBand (hd : d ≠ 0) {u : ℝ} (hu : u ∈ D)
    (hD : UniqueMDiffWithinAt 𝓘(ℝ) D u) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => (liftBand φ T e o d x).proj) D u
      (1 : ℝ) : Space), ((liftBand φ T e o d u).2 : Space)] := by
  let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (liftBand φ T e o d u).proj
  set v : Space := mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => (liftBand φ T e o d x).proj) D u (1 : ℝ)
  set w : Space := (liftBand φ T e o d u).2
  have hv : d • (T.1.velocity e (o + d * u) : E) = L v :=
    smul_velocity_eq hsm hemb hbij hmaps hrange hu hD
  have hw : L w = ((T.1.band e (o + d * u)).2 : E) :=
    congrArg (fun q : TangentBundle I M => (q.2 : E))
      (tangentMap_liftBand hsm hemb hbij hrange hu)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hab' : a • v + b • w = (0 : Space) := hab
  have h0 : a • L v + b • L w = 0 := by rw [← map_smul, ← map_smul, ← map_add, hab', map_zero]
  rw [← hv, hw, smul_smul] at h0
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1
    (T.1.linearIndependent_band e (hmaps hu)) _ _ h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right hd, hb⟩

end Lift

namespace IsCollared

variable [T2Space M] [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
  (hφ : IsPositiveEmbedding o φ) (hT : IsCollared φ T δ)

include hT in
omit [T2Space M] [FiniteDimensional ℝ E] in
/-- A strand meets the boundary of the cube only in the middle of the bottom face. -/
lemma exists_crossing_point {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hK : T.1.curve e t ∈ φ '' closedBox) (hU : T.1.curve e t ∉ φ '' modelBox) :
    ∃ z ∈ closedBox, φ z = T.1.curve e t ∧ z 1 = -1 ∧ |z 0| < 1 ∧ |z 2| < 1 := by
  obtain ⟨z, hz, he⟩ := hK
  obtain ⟨h0, h2, h1⟩ := hT.strand_mem e t ht z hz he.symm
  refine ⟨z, hz, he, ?_, h0, h2⟩
  by_contra hne
  refine hU ⟨z, fun j => ?_, he⟩
  fin_cases j
  · exact h0
  · exact abs_lt.2 ⟨lt_of_le_of_ne (abs_le.1 (hz 1)).1 (Ne.symm hne), h1⟩
  · exact h2

include hT in
omit [T2Space M] [FiniteDimensional ℝ E] in
/-- At a crossing the parameter is inside the parameters of the strand. -/
lemma domain_mem_nhds {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hK : T.1.curve e t ∈ φ '' closedBox) (hU : T.1.curve e t ∉ φ '' modelBox) :
    T.1.domain e ∈ 𝓝 t := by
  rcases e with i | i
  · exact univ_mem
  by_cases hi : t ∈ Ioo (0 : ℝ) 1
  · exact mem_of_superset (Ioo_mem_nhds hi.1 hi.2) Ioo_subset_Icc_self
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact absurd ⟨h0, h1⟩ hi
  obtain ⟨⟨c, p⟩, hp⟩ := T.1.exists_endpoint_eq_inl T.2 (i, b)
  obtain ⟨z, hz, he⟩ := hK
  have hm := (hT.coupon_mem c _ ((T.1.label c).portPoint_mem p) z hz
    ((T.1.attached i b c p hp).2.2.1.symm.trans he.symm)).1
  exact absurd ⟨z, hm, he⟩ hU

include hφ hT in
omit [T2Space M] in
/-- Near an inner parameter of a strand over a low point of the cube the strand, read in space,
changes its height with non-zero slope. -/
lemma exists_height_slope {e : T.1.Strand} {t : ℝ} (hdom : T.1.domain e ∈ 𝓝 t) {z : Space}
    (hz : z ∈ closedBox) (he : φ z = T.1.curve e t) (hle : z 1 ≤ -1 + δ) :
    ∃ (zf : ℝ → Space) (v₁ : ℝ), v₁ ≠ 0 ∧ zf t = z ∧ ContinuousAt zf t ∧
      (∀ᶠ x in 𝓝 t, φ (zf x) = T.1.curve e x) ∧
      Tendsto (slope (fun x => zf x 1) t) (𝓝[≠] t) (𝓝 v₁) := by
  have ht := mem_of_mem_nhds hdom
  obtain ⟨-, v, w, hv, -, hv1, -, -⟩ :=
    hT.collar e t ht z hz he.symm hle
  have hnear : ∀ᶠ x in 𝓝 t, x ∈ T.1.domain e ∧ T.1.curve e x ∈ range φ := by
    have hc := ((T.1.contMDiffOn_curve e).continuousOn t ht).continuousAt hdom
    exact (show ∀ᶠ x in 𝓝 t, x ∈ T.1.domain e from hdom).and
      (hc.preimage_mem_nhds (hφ.1.isOpen_range.mem_nhds ⟨z, he⟩))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set D := Metric.ball t η
  have hmaps : MapsTo (fun u => 0 + 1 * u) D (T.1.domain e) := fun u hu => by
    simpa using (hball u hu).1
  have hrange : ∀ u ∈ D, T.1.curve e (0 + 1 * u) ∈ range φ := fun u hu => by
    simpa using (hball u hu).2
  have htD : t ∈ D := Metric.mem_ball_self hη
  have hun := Metric.isOpen_ball.uniqueMDiffWithinAt (I := 𝓘(ℝ)) htD
  set zf : ℝ → Space := fun x => (liftBand φ T e 0 1 x).proj
  have hzf : zf = fun x => invFun φ (T.1.curve e x) := funext fun x => by
    simp only [zf, liftBand, EmbeddedRibbonGraph.curve, zero_add, one_mul]
    rfl
  have hzt : zf t = z := by
    rw [hzf]
    show invFun φ (T.1.curve e t) = z
    rw [← he]
    exact leftInverse_invFun hφ.1.injective z
  have hdiff : DifferentiableAt ℝ zf t := by
    have := (((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : Space → Type _))
      |>.comp_contMDiffOn (contMDiffOn_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv hmaps hrange))
      t htD).contMDiffAt (Metric.isOpen_ball.mem_nhds htD)
    exact (this.mdifferentiableAt (by simp)).differentiableAt
  have hvel : deriv zf t = v := by
    have h := smul_velocity_eq hφ.2.1 hφ.1 hφ.bijective_mfderiv hmaps hrange htD hun
    change (1 : ℝ) • (T.1.velocity e (0 + 1 * t) : E) =
      differential (𝓡 3) I φ (zf t) (mfderivWithin 𝓘(ℝ) (𝓡 3) zf D t (1 : ℝ)) at h
    rw [one_smul, zero_add, one_mul, hzt, mfderivWithin_eq_fderivWithin,
      fderivWithin_of_isOpen Metric.isOpen_ball htD] at h
    exact ((hφ.bijective_mfderiv z).1 (hv.symm.trans h)).symm
  have hslope : Tendsto (slope (fun x => zf x 1) t) (𝓝[≠] t) (𝓝 (v 1)) :=
    hasDerivAt_iff_tendsto_slope.1
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt).comp_hasDerivAt t
        (hvel ▸ hdiff.hasDerivAt))
  exact ⟨zf, v 1, hv1, hzt, hdiff.continuousAt,
    hnear.mono fun x hx => by rw [hzf]; exact invFun_eq hx.2, hslope⟩

include hφ hT in
omit [T2Space M] in
/-- At a crossing a strand passes from outside the closed cube into the open one, or back. -/
lemma eventually_crossing {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hK : T.1.curve e t ∈ φ '' closedBox) (hU : T.1.curve e t ∉ φ '' modelBox) :
    ((∀ᶠ x in 𝓝[>] t, T.1.curve e x ∈ φ '' modelBox) ∧
        ∀ᶠ x in 𝓝[<] t, T.1.curve e x ∉ φ '' closedBox) ∨
      ((∀ᶠ x in 𝓝[<] t, T.1.curve e x ∈ φ '' modelBox) ∧
        ∀ᶠ x in 𝓝[>] t, T.1.curve e x ∉ φ '' closedBox) := by
  have hdom := hT.domain_mem_nhds ht hK hU
  obtain ⟨z, hz, he, hz1, hz0, hz2⟩ := hT.exists_crossing_point ht hK hU
  obtain ⟨zf, v₁, hv1, hzt, hzc, hnear, hslope⟩ :=
    hT.exists_height_slope hφ hdom hz he (by rw [hz1]; linarith [hT.pos])
  have hside : ∀ᶠ x in 𝓝 t, |zf x 0| < 1 ∧ |zf x 2| < 1 ∧ zf x 1 < 1 ∧
      φ (zf x) = T.1.curve e x := by
    have hc : ∀ j, ContinuousAt (fun x => zf x j) t := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.continuousAt.comp hzc
    filter_upwards [(hc 0).abs.eventually_lt continuousAt_const (by rwa [hzt]),
      (hc 2).abs.eventually_lt continuousAt_const (by rwa [hzt]),
      (hc 1).eventually_lt (continuousAt_const (y := (1 : ℝ))) (by rw [hzt, hz1]; norm_num),
      hnear] with x a b c h
    exact ⟨a, b, c, h⟩
  have hg : zf t 1 = -1 := by rw [hzt, hz1]
  have hin : ∀ x, |zf x 0| < 1 ∧ |zf x 2| < 1 ∧ zf x 1 < 1 ∧ φ (zf x) = T.1.curve e x →
      -1 < zf x 1 → T.1.curve e x ∈ φ '' modelBox := fun x h h1 => by
    refine ⟨zf x, fun j => ?_, h.2.2.2⟩
    fin_cases j
    exacts [h.1, abs_lt.2 ⟨h1, h.2.2.1⟩, h.2.1]
  have hout : ∀ x, |zf x 0| < 1 ∧ |zf x 2| < 1 ∧ zf x 1 < 1 ∧ φ (zf x) = T.1.curve e x →
      zf x 1 < -1 → T.1.curve e x ∉ φ '' closedBox := by
    rintro x h h1 ⟨y, hy, hye⟩
    rw [← h.2.2.2] at hye
    rw [hφ.1.injective hye] at hy
    exact absurd (abs_le.1 (hy 1)).1 (not_le.2 h1)
  have hmul : ∀ x, x ≠ t → slope (fun x => zf x 1) t x * (x - t) = zf x 1 - -1 := fun x hx => by
    rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.2 hx), hg]
  rcases hv1.lt_or_gt with hneg | hpos
  · have hev := hslope.eventually (eventually_lt_nhds hneg)
    refine .inr ⟨?_, ?_⟩
    · filter_upwards [hev.filter_mono (nhdsWithin_mono t fun x hx => ne_of_lt hx),
        hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hs hx hlt
      have h := mul_pos_of_neg_of_neg hs (sub_neg.2 (mem_Iio.1 hlt))
      exact hin x hx (by linarith [hmul x (ne_of_lt hlt), h])
    · filter_upwards [hev.filter_mono (nhdsWithin_mono t fun x hx => ne_of_gt hx),
        hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hs hx hlt
      have h := mul_neg_of_neg_of_pos hs (sub_pos.2 (mem_Ioi.1 hlt))
      exact hout x hx (by linarith [hmul x (ne_of_gt hlt), h])
  · have hev := hslope.eventually (eventually_gt_nhds hpos)
    refine .inl ⟨?_, ?_⟩
    · filter_upwards [hev.filter_mono (nhdsWithin_mono t fun x hx => ne_of_gt hx),
        hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hs hx hlt
      have h := mul_pos hs (sub_pos.2 (mem_Ioi.1 hlt))
      exact hin x hx (by linarith [hmul x (ne_of_gt hlt), h])
    · filter_upwards [hev.filter_mono (nhdsWithin_mono t fun x hx => ne_of_lt hx),
        hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hs hx hlt
      have h := mul_neg_of_pos_of_neg hs (sub_neg.2 (mem_Iio.1 hlt))
      exact hout x hx (by linarith [hmul x (ne_of_lt hlt), h])

include hφ hT in
/-- The crossings within the unit interval are finitely many. -/
lemma finite_crossings (e : T.1.Strand) :
    {t ∈ Icc (0 : ℝ) 1 | T.1.curve e t ∈ φ '' closedBox ∧
      T.1.curve e t ∉ φ '' modelBox}.Finite := by
  have hsub : Icc (0 : ℝ) 1 ⊆ T.1.domain e := by
    rcases e with i | i
    exacts [subset_univ _, Subset.rfl]
  have hc := (T.1.contMDiffOn_curve e).continuousOn.mono hsub
  have hbox : IsOpen (φ '' modelBox) := hφ.1.isOpenMap _ isOpen_modelBox
  have hK := (isCompact_closedBox.image hφ.1.continuous).isClosed
  set X := {t ∈ Icc (0 : ℝ) 1 | T.1.curve e t ∈ φ '' closedBox ∧
    T.1.curve e t ∉ φ '' modelBox}
  have hX : IsClosed X := by
    have : X = (Icc 0 1 ∩ T.1.curve e ⁻¹' (φ '' closedBox ∩ (φ '' modelBox)ᶜ)) := rfl
    rw [this]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc (hK.inter hbox.isClosed_compl)
  by_contra hinf
  obtain ⟨t, htI, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    isCompact_Icc fun x hx => hx.1
  have htX : t ∈ X := isClosed_iff_clusterPt.1 hX t hacc.clusterPt
  have hfreq : ∃ᶠ x in 𝓝[≠] t, x ∈ X := accPt_iff_frequently_nhdsNE.1 hacc
  refine hfreq ?_
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  rcases hT.eventually_crossing hφ (hsub htI) htX.2.1 htX.2.2 with ⟨hr, hl⟩ | ⟨hl, hr⟩
  · exact ⟨hl.mono fun x hx hX => hx hX.2.1, hr.mono fun x hx hX => hX.2.2 hx⟩
  · exact ⟨hl.mono fun x hx hX => hX.2.2 hx, hr.mono fun x hx hX => hx hX.2.1⟩

end IsCollared

namespace IsSegment

variable {e : T.1.Strand} {a b a' b' : ℝ}

/-- A segment has no stop inside. -/
lemma not_isStop (h : IsSegment φ T e a b) {x : ℝ} (hx : x ∈ Ioo a b) : ¬IsStop φ T e x := by
  rintro (hs | ⟨i, rfl, hs⟩)
  · exact hs (h.mem x hx)
  · have ha := (h.subset (left_mem_Icc.2 h.lt.le)).1
    have hb := (h.subset (right_mem_Icc.2 h.lt.le)).2
    rcases hs with rfl | rfl
    · linarith [hx.1]
    · linarith [hx.2]

/-- Overlapping segments are equal. -/
lemma eq_of_mem (h : IsSegment φ T e a b) (h' : IsSegment φ T e a' b') {x : ℝ}
    (hx : x ∈ Ioo a b) (hx' : x ∈ Ioo a' b') : a = a' ∧ b = b' := by
  constructor
  · rcases lt_trichotomy a a' with hlt | rfl | hlt
    · exact absurd h'.stop_left (h.not_isStop ⟨hlt, hx'.1.trans hx.2⟩)
    · rfl
    · exact absurd h.stop_left (h'.not_isStop ⟨hlt, hx.1.trans hx'.2⟩)
  · rcases lt_trichotomy b b' with hlt | rfl | hlt
    · exact absurd h.stop_right (h'.not_isStop ⟨hx'.1.trans hx.2, hlt⟩)
    · rfl
    · exact absurd h'.stop_right (h.not_isStop ⟨hx.1.trans hx'.2, hlt⟩)

/-- Segments with one beginning have one end. -/
lemma right_unique (h : IsSegment φ T e a b) (h' : IsSegment φ T e a b') : b = b' := by
  obtain ⟨x, hax, hxb⟩ := exists_between (lt_min h.lt h'.lt)
  exact (h.eq_of_mem h' ⟨hax, hxb.trans_le (min_le_left _ _)⟩
    ⟨hax, hxb.trans_le (min_le_right _ _)⟩).2

/-- Segments with one end have one beginning. -/
lemma left_unique (h : IsSegment φ T e a b) (h' : IsSegment φ T e a' b) : a = a' := by
  obtain ⟨x, hax, hxb⟩ := exists_between (max_lt h.lt h'.lt)
  exact (h.eq_of_mem h' ⟨(le_max_left _ _).trans_lt hax, hxb⟩
    ⟨(le_max_right _ _).trans_lt hax, hxb⟩).1

/-- Segments of a closed strand can be moved by a period. -/
lemma shift {i : Fin T.1.numLoops} (h : IsSegment φ T (Sum.inl i) a b) (k : ℤ) :
    IsSegment φ T (Sum.inl i) (a + k) (b + k) := by
  have hs : ∀ x, T.1.curve (Sum.inl i) (x + k) = T.1.curve (Sum.inl i) x := fun x =>
    congrArg Bundle.TotalSpace.proj (T.1.band_inl_add_int i x k)
  have hstop : ∀ x, IsStop φ T (Sum.inl i) x → IsStop φ T (Sum.inl i) (x + k) := fun x hx =>
    .inl ((hs x).symm ▸ hx.resolve_right fun ⟨_, hj, _⟩ => Sum.inl_ne_inr hj)
  exact ⟨by linarith [h.lt], subset_univ _, hstop a h.stop_left, hstop b h.stop_right,
    fun x hx => by
      have := h.mem (x - k) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rwa [← hs, sub_add_cancel] at this⟩

/-- The ends of a segment lie over the closed cube. -/
lemma mem_closedBox [T2Space M] (h : IsSegment φ T e a b) (hφc : Continuous φ) {x : ℝ}
    (hx : x ∈ Icc a b) : T.1.curve e x ∈ φ '' closedBox := by
  have hcl : x ∈ closure (Ioo a b) := by rwa [closure_Ioo h.lt.ne]
  have hc : ContinuousWithinAt (T.1.curve e) (Ioo a b) x :=
    (((T.1.contMDiffOn_curve e).continuousOn.mono h.subset) x hx).mono Ioo_subset_Icc_self
  refine closure_minimal ?_ (isCompact_closedBox.image hφc).isClosed (hc.mem_closure_image hcl)
  rintro _ ⟨y, hy, rfl⟩
  exact image_mono modelBox_subset_closedBox (h.mem y hy)

end IsSegment

namespace IsCollared

variable [T2Space M] [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
  (hφ : IsPositiveEmbedding o φ) (hT : IsCollared φ T δ)

include hφ hT in
/-- Two segments do not follow one another. -/
lemma false_of_adjacent {e : T.1.Strand} {a b b' : ℝ} (h : IsSegment φ T e a b)
    (h' : IsSegment φ T e b b') : False := by
  rcases h.stop_right with hs | ⟨i, rfl, hs⟩
  · have hb := h.subset (right_mem_Icc.2 h.lt.le)
    have hl : ∀ᶠ x in 𝓝[<] b, T.1.curve e x ∈ φ '' modelBox := by
      filter_upwards [Ioo_mem_nhdsLT h.lt] using h.mem
    have hr : ∀ᶠ x in 𝓝[>] b, T.1.curve e x ∈ φ '' modelBox := by
      filter_upwards [Ioo_mem_nhdsGT h'.lt] using h'.mem
    rcases hT.eventually_crossing hφ hb
      (h.mem_closedBox hφ.1.continuous (right_mem_Icc.2 h.lt.le)) hs with ⟨-, ho⟩ | ⟨-, ho⟩
    · obtain ⟨x, hx, hxo⟩ := (hl.and ho).exists
      exact hxo (image_mono modelBox_subset_closedBox hx)
    · obtain ⟨x, hx, hxo⟩ := (hr.and ho).exists
      exact hxo (image_mono modelBox_subset_closedBox hx)
  · have := (h.subset (left_mem_Icc.2 h.lt.le)).1
    have := (h'.subset (right_mem_Icc.2 h'.lt.le)).2
    rcases hs with rfl | rfl <;> linarith [h.lt, h'.lt]

include hφ in
omit [T2Space M] in
/-- A parameter of a point in the cube that is not a stop lies in a segment, unless its strand is
a circle in the cube. -/
lemma exists_segment {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hns : ¬IsStop φ T e t) (hloop : ∀ i, e = Sum.inl i → ∃ x, T.1.curve e x ∉ φ '' modelBox) :
    ∃ a b, IsSegment φ T e a b ∧ t ∈ Ioo a b := by
  set S := {x ∈ T.1.domain e | IsStop φ T e x}
  have hbox : IsOpen (φ '' modelBox) := hφ.1.isOpenMap _ isOpen_modelBox
  have hdc : IsClosed (T.1.domain e) := by
    rcases e with i | i
    exacts [isClosed_univ, isClosed_Icc]
  have hS : IsClosed S := by
    have : S = (T.1.domain e ∩ T.1.curve e ⁻¹' (φ '' modelBox)ᶜ) ∪
        {x ∈ T.1.domain e | ∃ i, e = Sum.inr i ∧ (x = 0 ∨ x = 1)} := by
      ext x
      simp only [S, IsStop, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      exact and_or_left
    rw [this]
    refine ((T.1.contMDiffOn_curve e).continuousOn.preimage_isClosed_of_isClosed hdc
      hbox.isClosed_compl).union ?_
    exact ((Set.toFinite {(0 : ℝ), 1}).subset fun x hx => by
      obtain ⟨-, _, -, rfl | rfl⟩ := hx <;> simp).isClosed
  obtain ⟨⟨l, hlS, hlt⟩, ⟨r, hrS, htr⟩⟩ : (∃ l ∈ S, l ≤ t) ∧ ∃ r ∈ S, t ≤ r := by
    rcases e with i | i
    · obtain ⟨x, hx⟩ := hloop i rfl
      have hk : ∀ k : ℤ, x + k ∈ S := fun k => ⟨mem_univ _, .inl (by
        rw [show T.1.curve (Sum.inl i) (x + k) = T.1.curve (Sum.inl i) x from
          congrArg Bundle.TotalSpace.proj (T.1.band_inl_add_int i x k)]
        exact hx)⟩
      exact ⟨⟨_, hk ⌊t - x⌋, by linarith [Int.floor_le (t - x)]⟩,
        ⟨_, hk ⌈t - x⌉, by linarith [Int.le_ceil (t - x)]⟩⟩
    · exact ⟨⟨0, ⟨⟨le_rfl, zero_le_one⟩, .inr ⟨i, rfl, .inl rfl⟩⟩, ht.1⟩,
        ⟨1, ⟨⟨zero_le_one, le_rfl⟩, .inr ⟨i, rfl, .inr rfl⟩⟩, ht.2⟩⟩
  set a := sSup (S ∩ Iic t)
  set b := sInf (S ∩ Ici t)
  have ha : a ∈ S ∩ Iic t :=
    (hS.inter isClosed_Iic).csSup_mem ⟨l, hlS, hlt⟩ ⟨t, fun x hx => hx.2⟩
  have hb : b ∈ S ∩ Ici t :=
    (hS.inter isClosed_Ici).csInf_mem ⟨r, hrS, htr⟩ ⟨t, fun x hx => hx.2⟩
  have hat : a < t := lt_of_le_of_ne ha.2 fun h => hns (h ▸ ha.1.2)
  have htb : t < b := lt_of_le_of_ne hb.2 fun h => hns (h.symm ▸ hb.1.2)
  have hsub : Icc a b ⊆ T.1.domain e := by
    rcases e with i | i
    exacts [subset_univ _, Icc_subset_Icc ha.1.1.1 hb.1.1.2]
  refine ⟨a, b, ⟨hat.trans htb, hsub, ha.1.2, hb.1.2, fun x hx => ?_⟩, hat, htb⟩
  by_contra hxU
  have hxS : x ∈ S := ⟨hsub (Ioo_subset_Icc_self hx), .inl hxU⟩
  rcases le_total x t with h | h
  · exact absurd (le_csSup ⟨t, fun y hy => hy.2⟩ (show x ∈ S ∩ Iic t from ⟨hxS, h⟩))
      (not_le.2 hx.1)
  · exact absurd (csInf_le ⟨t, fun y hy => hy.2⟩ (show x ∈ S ∩ Ici t from ⟨hxS, h⟩))
      (not_le.2 hx.2)

include hφ in
omit [T2Space M] in
/-- An end of an arc in the cube is the end of a segment. -/
lemma exists_segment_end {i : Fin T.1.numEdges} (b : Fin 2)
    (hU : T.1.curve (Sum.inr i) ((b : ℕ) : ℝ) ∈ φ '' modelBox) :
    ∃ a a', IsSegment φ T (Sum.inr i) a a' ∧
      ((b = 0 ∧ a = 0) ∨ (b = 1 ∧ a' = 1)) := by
  have hbox : IsOpen (φ '' modelBox) := hφ.1.isOpenMap _ isOpen_modelBox
  have hev : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ), T.1.curve (Sum.inr i) x ∈ φ '' modelBox :=
    ((T.1.contMDiffOn_curve (Sum.inr i)).continuousOn _ (arcEnd_mem_Icc b)).eventually
      (hbox.mem_nhds hU)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min η 1 / 2
  have hε : 0 < ε := half_pos (lt_min hη one_pos)
  have hεd : ε = min η 1 / 2 := rfl
  have hε' : ε < η ∧ ε < 1 :=
    ⟨by linarith [min_le_left η 1], by linarith [min_le_right η (1 : ℝ)]⟩
  have hin : ∀ x ∈ Icc (0 : ℝ) 1, |x - ((b : ℕ) : ℝ)| < η →
      T.1.curve (Sum.inr i) x ∈ φ '' modelBox := fun x hx h =>
    hball (mem_inter (by rwa [Metric.mem_ball, Real.dist_eq]) hx)
  have hns : ∀ x ∈ Ioo (0 : ℝ) 1, |x - ((b : ℕ) : ℝ)| < η → ¬IsStop φ T (Sum.inr i) x := by
    rintro x hx h (hs | ⟨_, -, rfl | rfl⟩)
    exacts [hs (hin x (Ioo_subset_Icc_self hx) h), lt_irrefl _ hx.1, lt_irrefl _ hx.2]
  have hloop : ∀ j, (Sum.inr i : T.1.Strand) = Sum.inl j →
      ∃ x, T.1.curve (Sum.inr i) x ∉ φ '' modelBox := fun j hj => (Sum.inr_ne_inl hj).elim
  fin_cases b
  · have hx : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε, hε'.2⟩
    obtain ⟨a, a', hs, hat⟩ := exists_segment hφ (Ioo_subset_Icc_self hx)
      (hns ε hx (by simp [abs_of_pos hε, hε'.1])) hloop
    refine ⟨a, a', hs, .inl ⟨rfl, ?_⟩⟩
    by_contra hne
    have ha0 : 0 < a := lt_of_le_of_ne (hs.subset (left_mem_Icc.2 hs.lt.le)).1 (Ne.symm hne)
    exact hns a ⟨ha0, hat.1.trans hε'.2⟩
      (by simp [abs_of_pos ha0, hat.1.trans hε'.1]) hs.stop_left
  · have hx : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε'.2], by linarith⟩
    obtain ⟨a, a', hs, hat⟩ := exists_segment hφ (Ioo_subset_Icc_self hx)
      (hns (1 - ε) hx (by simp [abs_of_pos hε, hε'.1])) hloop
    refine ⟨a, a', hs, .inr ⟨rfl, ?_⟩⟩
    by_contra hne
    have ha1 : a' < 1 := lt_of_le_of_ne (hs.subset (right_mem_Icc.2 hs.lt.le)).2 hne
    refine hns a' ⟨by linarith [hat.2, hε'.2], ha1⟩ ?_ hs.stop_right
    simp only [Nat.cast_one]
    rw [abs_lt]
    constructor <;> linarith [hat.2, hε'.1]

end IsCollared

end RibbonTangle

end Canon.Skein

end
