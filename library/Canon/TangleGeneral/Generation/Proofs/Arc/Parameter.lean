import Canon.TangleGeneral.DimensionZero.Proofs.Sections.Lift
import Canon.TangleGeneral.Generation.Proofs.Arc.Level
import Canon.TangleGeneral.Generation.Proofs.Arc.Member
import Canon.TangleGeneral.Generation.Proofs.Classes.Open
import Canon.TangleGeneral.Generation.Proofs.CurveFamily
import Canon.TangleGeneral.Generation.Proofs.Steps.Centre

/-!
# The parameter of a member which is one arc

Let every member of a marked family of curves be connected with one horizontal point, its centre,
in given gaps. The vertical part of the unit tangent vector of the framing orients the member, and
the level of the height with its sign is a homeomorphism of the member with `(-1, 1)`. So the
signed root of this number parametrises the whole family by the parameters and the line.

## Main definitions

* `TangleGeneral.Generation.IsCentredArc`: the hypothesis.
* `TangleGeneral.Generation.arcParam`: the parameter of a point.

## Main results

* `TangleGeneral.Generation.IsCentredArc.exists_homeomorph`: the family is the product of the
  parameters and the line, by the parameter.
-/

open Set Filter Metric Function HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- A point of a family as a point of its members. -/
def memberPoint (σ : MarkedSimplex kk l) (x : σ.M) : MemberPoint σ.toTangSimplex :=
  ⟨(euclid 0 (k + 1) (x.1.1, x.1.2.1), x.1.2.2), euclid_mem_fibre x.2⟩

/-- It moves continuously. -/
theorem continuous_memberPoint (σ : MarkedSimplex kk l) : Continuous (memberPoint σ) :=
  (((euclid 0 (k + 1)).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val))).prodMk
      ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)).subtype_mk _

/-- The Euclidean vector of box coordinates. -/
theorem euclid_eq_boxVector (a : Fin 0 → ℝ) (y : Fin (k + 1) → ℝ) :
    euclid 0 (k + 1) (a, y) = boxVector y := by
  ext (i | i)
  · exact i.elim0
  · rfl

/-- The unit tangent vector of the framing at a point. -/
def tangentAt (σ : MarkedSimplex kk l) (x : σ.M) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) :=
  tangentLift σ.toTangSimplex (memberPoint σ x, 0)

/-- It moves continuously. -/
theorem continuous_tangentAt (σ : MarkedSimplex kk l) : Continuous (tangentAt σ) :=
  continuous_subtype_val.comp ((tangentLift σ.toTangSimplex).continuous.comp
    ((continuous_memberPoint σ).prodMk continuous_const))

/-- The vertical part of the unit tangent vector. -/
def tangentRise (σ : MarkedSimplex kk l) (x : σ.M) : ℝ :=
  tangentAt σ x (Sum.inr (Fin.last k))

/-- It moves continuously. -/
theorem continuous_tangentRise (σ : MarkedSimplex kk l) : Continuous (tangentRise σ) :=
  (PiLp.continuous_apply 2 _ _).comp (continuous_tangentAt σ)

/-- The tangent vectors of a member are multiples of the unit one. -/
theorem exists_smul_tangentAt (σ : MarkedSimplex kk l) (x : σ.M) {y : Fin (k + 1) → ℝ}
    (hy : ((0 : Fin 0 → ℝ), y) ∈ verticalSpace σ.M x.1) :
    ∃ m : ℝ, boxVector y = m • tangentAt σ x := by
  have hmem : boxVector y ∈ tangentSpace (fibre σ.M x.1.2.2)
      (euclid 0 (k + 1) (x.1.1, x.1.2.1)) := by
    rw [σ.toTangSimplex.tangentSpace_fibre_eq x.2, ← euclid_eq_boxVector 0]
    exact ⟨_, hy, rfl⟩
  have h := tangentSpace_eq_span_tangentLift σ.toTangSimplex (memberPoint σ x)
  rw [show tangentSpace (fibre σ.M x.1.2.2) (euclid 0 (k + 1) (x.1.1, x.1.2.1)) = _ from h,
    Submodule.mem_span_singleton] at hmem
  exact hmem.imp fun _ e => e.symm

/-- The tangent line is horizontal exactly where the vertical part vanishes. -/
theorem tangentRise_eq_zero_iff (σ : MarkedSimplex kk l) (x : σ.M) :
    tangentRise σ x = 0 ↔ IsHorizontal σ.M x.1 := by
  refine (tangentLift_zero_horizontal_iff σ.toTangSimplex (memberPoint σ x)).trans
    ⟨fun h u hu => ?_, fun hh => (horizontalAt σ x.2 hh).2⟩
  have e := h (euclid 0 (k + 1) u) ?_
  · rwa [euclid_eq_boxVector u.1 u.2] at e
  change euclid 0 (k + 1) u ∈ tangentSpace (fibre σ.M x.1.2.2)
    (euclid 0 (k + 1) (x.1.1, x.1.2.1))
  rw [σ.toTangSimplex.tangentSpace_fibre_eq x.2]
  exact ⟨u, hu, rfl⟩

/-- The members are connected, each with one horizontal point, its centre, in given gaps. -/
structure IsCentredArc (σ : MarkedSimplex kk l) (c : ∀ i, Fin (kk i))
    (z : ExtSimplex l → Fin (k + 1) → ℝ) : Prop where
  /-- The centre moves continuously. -/
  continuous : Continuous z
  /-- The members are connected. -/
  isPreconnected : ∀ s, IsPreconnected (memberSet σ s)
  /-- The horizontal points are the centres. -/
  horizontal_iff : ∀ x, (x ∈ σ.M ∧ IsHorizontal σ.M x) ↔ x.2.1 = z x.2.2
  /-- The centres are in the gaps. -/
  mem_gap : ∀ i s, z s i ∈ Ioo ((σ.I i).b (c i).castSucc s) ((σ.I i).a (c i).succ s)

variable (σ : MarkedSimplex kk l) (z : ExtSimplex l → Fin (k + 1) → ℝ)

/-- The level of a point, with the sign of the vertical part of its tangent vector. -/
def signedLevel (x : σ.M) : ℝ :=
  Real.sign (tangentRise σ x) * level ((σ.I (Fin.last k)).a 0 x.1.2.2)
    (z x.1.2.2 (Fin.last k)) ((σ.I (Fin.last k)).b (Fin.last _) x.1.2.2) (x.1.2.1 (Fin.last k))

/-- **The parameter of a point**: the signed root of its signed level. -/
def arcParam (x : σ.M) : ℝ :=
  signedRoot (signedLevel σ z x)

namespace IsCentredArc

variable {σ z} {c : ∀ i, Fin (kk i)} (h : IsCentredArc σ c z)
include h

/-- The centres are in the spans. -/
theorem mem_span (i : Fin (k + 1)) (s : ExtSimplex l) :
    z s i ∈ Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s) :=
  σ.subset_box _ (((h.horizontal_iff ((0 : Fin 0 → ℝ), z s, s)).2 rfl).1) i

/-- The points stay in the gaps in the directions of space. -/
theorem mem_gap_castSucc (x : σ.M) (i : Fin k) : x.1.2.1 i.castSucc ∈
    Ioo ((σ.I i.castSucc).b (c i.castSucc).castSucc x.1.2.2)
      ((σ.I i.castSucc).a (c i.castSucc).succ x.1.2.2) := by
  set s := x.1.2.2
  have hconn := ((h.isPreconnected s).image (fun y : Fin (k + 1) → ℝ => y i.castSucc)
    (continuous_apply _).continuousOn).ordConnected
  have hx : x.1.2.1 i.castSucc ∈ (fun y : Fin (k + 1) → ℝ => y i.castSucc) '' memberSet σ s :=
    ⟨x.1.2.1, by
      change ((0 : Fin 0 → ℝ), x.1.2.1, x.1.2.2) ∈ σ.M
      rw [← Subsingleton.elim x.1.1 0]
      exact x.2, rfl⟩
  have hz : z s i.castSucc ∈ (fun y : Fin (k + 1) → ℝ => y i.castSucc) '' memberSet σ s :=
    ⟨z s, ((h.horizontal_iff ((0 : Fin 0 → ℝ), z s, s)).2 rfl).1, rfl⟩
  have hoff : ∀ t ∈ (fun y : Fin (k + 1) → ℝ => y i.castSucc) '' memberSet σ s, ∀ j,
      ¬ ((σ.I i.castSucc).a j s ≤ t ∧ t ≤ (σ.I i.castSucc).b j s) := by
    rintro _ ⟨y, hy, rfl⟩ j
    exact not_mem_interval_castSucc σ.toPBordSimplex hy i j
  obtain ⟨hz₁, hz₂⟩ := h.mem_gap i.castSucc s
  refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
  · exact hoff _ (hconn.out hx hz ⟨hle, hz₁.le⟩) _ ⟨((σ.I i.castSucc).lt _ s).le, le_rfl⟩
  · exact hoff _ (hconn.out hz hx ⟨hz₂.le, hle⟩) _ ⟨le_rfl, ((σ.I i.castSucc).lt _ s).le⟩

/-- A point with horizontal tangent is the centre. -/
theorem eq_centre {x : σ.M} (hx : tangentRise σ x = 0) : x.1.2.1 = z x.1.2.2 :=
  (h.horizontal_iff x.1).1 ⟨x.2, (tangentRise_eq_zero_iff σ x).1 hx⟩

/-- The signed level lies in `(-1, 1)`. -/
theorem abs_signedLevel_lt_one (x : σ.M) : |signedLevel σ z x| < 1 := by
  have hl := abs_level_lt_one (h.mem_span (Fin.last k) x.1.2.2).1
    (h.mem_span (Fin.last k) x.1.2.2).2 (σ.subset_box _ x.2 (Fin.last k))
  refine lt_of_le_of_lt ?_ hl
  rw [signedLevel, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rcases Real.sign_apply_eq (tangentRise σ x) with e | e | e <;> norm_num [e]

/-- The absolute value of the signed level is that of the level. -/
theorem abs_signedLevel (x : σ.M) : |signedLevel σ z x| = |level ((σ.I (Fin.last k)).a 0 x.1.2.2)
    (z x.1.2.2 (Fin.last k)) ((σ.I (Fin.last k)).b (Fin.last _) x.1.2.2)
      (x.1.2.1 (Fin.last k))| := by
  rw [signedLevel, abs_mul]
  by_cases hx : tangentRise σ x = 0
  · simp [h.eq_centre hx]
  · rcases Real.sign_apply_eq_of_ne_zero _ hx with e | e <;> simp [e]

/-- The signed level moves continuously. -/
theorem continuous_signedLevel : Continuous (signedLevel σ z) := by
  have hs : Continuous fun x : σ.M => x.1.2.2 :=
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hlev := continuous_level ((IntSimplex.continuous_a (σ.I (Fin.last k)) 0).comp hs)
    (((continuous_apply (Fin.last k)).comp h.continuous).comp hs)
    ((IntSimplex.continuous_b (σ.I (Fin.last k)) (Fin.last _)).comp hs)
    ((continuous_apply (Fin.last k)).comp
      ((continuous_fst.comp continuous_snd).comp continuous_subtype_val))
    (fun x => (h.mem_span _ _).1) fun x => (h.mem_span _ _).2
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : tangentRise σ x = 0
  · have h0 : signedLevel σ z x = 0 := by rw [signedLevel, hx, Real.sign_zero, zero_mul]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => ((Real.norm_eq_abs _).trans (h.abs_signedLevel y)).le) ?_
    simpa [h.eq_centre hx] using hlev.abs.tendsto x
  · have hsign : (fun y => Real.sign (tangentRise σ y)) =ᶠ[𝓝 x]
        fun _ => Real.sign (tangentRise σ x) := by
      rcases lt_or_gt_of_ne hx with h0 | h0
      · filter_upwards [(continuous_tangentRise σ).continuousAt.eventually_lt_const h0] with y hy
        rw [Real.sign_of_neg hy, Real.sign_of_neg h0]
      · filter_upwards [(continuous_tangentRise σ).continuousAt.eventually_const_lt h0] with y hy
        rw [Real.sign_of_pos hy, Real.sign_of_pos h0]
    exact ((continuousAt_const.mul hlev.continuousAt).congr
      (hsign.mono fun y hy => by simp only [signedLevel, hy]; rfl))

/-- The parameter moves continuously. -/
theorem continuous_arcParam : Continuous (arcParam σ z) :=
  continuousOn_signedRoot.comp_continuous h.continuous_signedLevel h.abs_signedLevel_lt_one

/-- The signed profile of the parameter is the signed level. -/
theorem signedProfile_arcParam (x : σ.M) :
    signedProfile (arcParam σ z x) = signedLevel σ z x :=
  signedProfile_signedRoot (h.abs_signedLevel_lt_one x)

/-- **Along a chart the parameter increases or decreases with the time**, as the unit tangent
vector and the velocity agree or disagree. -/
theorem exists_strictMonoOn_chart {x : Total 0 (k + 1) l} {g : Graph k l} {δ ε : ℝ}
    (hg : IsChart σ.M x g δ ε) {s : ExtSimplex l} {J : Set ℝ} (hJ : J.OrdConnected)
    (hJd : ∀ a ∈ J, (a, s.1) ∈ g.dom) (P : ℝ → σ.M)
    (hP : ∀ a ∈ J, (P a).1 = ((0 : Fin 0 → ℝ), g.curve (a, s.1), s)) :
    (StrictMonoOn (fun a => arcParam σ z (P a)) J ∧
        ∀ a ∈ J, 0 < inner ℝ (tangentAt σ (P a)) (boxVector (g.velocity (a, s.1)))) ∨
      (StrictAntiOn (fun a => arcParam σ z (P a)) J ∧
        ∀ a ∈ J, inner ℝ (tangentAt σ (P a)) (boxVector (g.velocity (a, s.1))) < 0) := by
  set μ := fun a => inner ℝ (tangentAt σ (P a)) (boxVector (g.velocity (a, s.1))) with hμdef
  have hμ : ∀ a ∈ J, boxVector (g.velocity (a, s.1)) = μ a • tangentAt σ (P a) ∧ μ a ≠ 0 := by
    intro a ha
    obtain ⟨m, hm⟩ := exists_smul_tangentAt σ (P a) (y := g.velocity (a, s.1))
      (by rw [hP a ha]; exact hg.velocity_mem (hJd a ha))
    have h1 : μ a = m := by
      have hn : ‖tangentAt σ (P a)‖ = 1 := by
        simp [tangentAt]
      simp [hμdef, hm, real_inner_smul_right, hn]
    refine ⟨h1 ▸ hm, fun h0 => ?_⟩
    have hp := g.pairing_velocity (hJd a ha)
    rw [h1.symm.trans h0, zero_smul] at hm
    rw [show g.velocity (a, s.1) = 0 from funext fun i => by
      simpa [boxVector] using congrArg (fun u => u (Sum.inr i)) hm, dotProduct_zero] at hp
    exact zero_ne_one hp
  have hcurve : ContinuousOn (fun a => g.curve (a, s.1)) J :=
    g.smooth_curve.continuousOn.comp (by fun_prop) hJd
  have hPc : ContinuousOn P J := by
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact (continuousOn_const.prodMk (hcurve.prodMk continuousOn_const)).congr hP
  have hvel : ContinuousOn (fun a => g.velocity (a, s.1)) J :=
    g.continuousOn_velocity.comp (by fun_prop) hJd
  have hμc : ContinuousOn μ J := by
    have h1 : ContinuousOn (fun a => tangentAt σ (P a)) J :=
      (continuous_tangentAt σ).comp_continuousOn hPc
    exact h1.inner ((boxVectorL k).continuous.comp_continuousOn hvel)
  have hrise : ∀ a ∈ J, g.velocity (a, s.1) (Fin.last k) = μ a * tangentRise σ (P a) := by
    intro a ha
    have e := congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) =>
      u (Sum.inr (Fin.last k))) (hμ a ha).1
    simpa [boxVector, tangentRise] using e
  set R := level ((σ.I (Fin.last k)).a 0 s) (z s (Fin.last k))
    ((σ.I (Fin.last k)).b (Fin.last _) s) with hR
  set F := fun a => Real.sign (g.velocity (a, s.1) (Fin.last k)) *
    R (g.curve (a, s.1) (Fin.last k)) with hF
  have hcentre : ∀ a ∈ J, g.velocity (a, s.1) (Fin.last k) = 0 → g.curve (a, s.1) = z s := by
    intro a ha h0
    rw [hrise a ha, mul_eq_zero, or_iff_right (hμ a ha).2] at h0
    have e := h.eq_centre h0
    rwa [hP a ha] at e
  have hFmono : StrictMonoOn F J := by
    refine strictMonoOn_sign_deriv_mul hJ
      (fun a ha => hasDerivAt_pi.1 (g.hasDerivAt_curve (hJd a ha)) (Fin.last k))
      ((continuous_apply _).comp_continuousOn hvel)
      (strictMono_level (h.mem_span _ s).1 (h.mem_span _ s).2)
      (fun a ha h0 => by simp [hR, hcentre a ha h0]) fun a ha b hb h0 h0' => ?_
    have e := (hcentre a ha h0).trans (hcentre b hb h0').symm
    have e' := congrArg (fun w => g.param (w, s.1)) e
    simp only [g.param_curve (hJd a ha), g.param_curve (hJd b hb)] at e'
    exact congrArg Prod.fst e'
  have hψ : ∀ a ∈ J, signedLevel σ z (P a) = Real.sign (μ a) * F a := by
    intro a ha
    have hval : signedLevel σ z (P a) =
        Real.sign (tangentRise σ (P a)) * R (g.curve (a, s.1) (Fin.last k)) := by
      rw [signedLevel, hP a ha]
    rw [hval, hF, ← mul_assoc]
    congr 1
    rw [hrise a ha]
    rcases lt_or_gt_of_ne (hμ a ha).2 with hm | hm <;>
      rcases lt_trichotomy (tangentRise σ (P a)) 0 with hr | hr | hr
    · rw [Real.sign_of_neg hm, Real.sign_of_neg hr, Real.sign_of_pos (mul_pos_of_neg_of_neg hm hr)]
      ring
    · simp [hr]
    · rw [Real.sign_of_neg hm, Real.sign_of_pos hr, Real.sign_of_neg (mul_neg_of_neg_of_pos hm hr)]
      ring
    · rw [Real.sign_of_pos hm, Real.sign_of_neg hr, Real.sign_of_neg (mul_neg_of_pos_of_neg hm hr)]
      ring
    · simp [hr]
    · rw [Real.sign_of_pos hm, Real.sign_of_pos hr, Real.sign_of_pos (mul_pos hm hr)]
      ring
  have hsame : ∀ a ∈ J, ∀ b ∈ J, 0 < μ a → 0 < μ b := by
    intro a ha b hb hpos
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) (hμ b hb).2.symm
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (hμc.mono (hJ.uIcc_subset ha hb))
      (show (0 : ℝ) ∈ uIcc (μ a) (μ b) from mem_uIcc.2 (Or.inr ⟨hneg.le, hpos.le⟩))
    exact (hμ u (hJ.uIcc_subset ha hb hu)).2 hu0
  by_cases hpos : ∃ a ∈ J, 0 < μ a
  · obtain ⟨a₀, ha₀, hpos⟩ := hpos
    refine Or.inl ⟨fun a ha b hb hab => strictMonoOn_signedRoot (h.abs_signedLevel_lt_one _)
      (h.abs_signedLevel_lt_one _) ?_, fun a ha => hsame a₀ ha₀ a ha hpos⟩
    rw [hψ a ha, hψ b hb, Real.sign_of_pos (hsame a₀ ha₀ a ha hpos),
      Real.sign_of_pos (hsame a₀ ha₀ b hb hpos), one_mul, one_mul]
    exact hFmono ha hb hab
  · simp only [not_exists, not_and, not_lt] at hpos
    have hneg : ∀ a ∈ J, μ a < 0 := fun a ha => lt_of_le_of_ne (hpos a ha) (hμ a ha).2
    refine Or.inr ⟨fun a ha b hb hab => strictMonoOn_signedRoot (h.abs_signedLevel_lt_one _)
      (h.abs_signedLevel_lt_one _) ?_, hneg⟩
    rw [hψ a ha, hψ b hb, Real.sign_of_neg (hneg a ha), Real.sign_of_neg (hneg b hb)]
    linarith [hFmono ha hb hab]

/-- Along a chart, the members near its centre are lines on which the parameter is injective. -/
theorem exists_chartLine {g : Graph k l} {δ ε : ℝ} {x : σ.M} (hg : IsChart σ.M x.1 g δ ε)
    (s : ExtSimplex l) (hs : s.1 ∈ ball x.1.2.2.1 ε) :
    ∃ P : ℝ → σ.M,
      (∀ a ∈ ball (g.param (x.1.2.1, x.1.2.2.1)).1 ε, (a, s.1) ∈ g.dom ∧
        (P a).1 = ((0 : Fin 0 → ℝ), g.curve (a, s.1), s)) ∧
      InjOn (fun a => arcParam σ z (P a)) (ball (g.param (x.1.2.1, x.1.2.2.1)).1 ε) := by
  have hd : ∀ a ∈ ball (g.param (x.1.2.1, x.1.2.2.1)).1 ε, (a, s.1) ∈ g.dom := fun a ha => by
    rw [hg.dom_eq, mem_ball, Prod.dist_eq]
    exact max_lt ha hs
  classical
  let P : ℝ → σ.M := fun a =>
    if ha : (a, s.1) ∈ g.dom then ⟨((0 : Fin 0 → ℝ), g.curve (a, s.1), s), hg.curve_mem ha⟩
    else x
  have hP : ∀ a ∈ ball (g.param (x.1.2.1, x.1.2.2.1)).1 ε,
      (P a).1 = ((0 : Fin 0 → ℝ), g.curve (a, s.1), s) := fun a ha => by simp [P, hd a ha]
  refine ⟨P, fun a ha => ⟨hd a ha, hP a ha⟩, ?_⟩
  rcases h.exists_strictMonoOn_chart hg (convex_ball _ ε).ordConnected hd P hP with hm | hm
  exacts [hm.1.injOn, hm.1.injOn]

/-- With the parameters, the parameter is an open map. -/
theorem isOpenMap_arcParam : IsOpenMap fun x : σ.M => (x.1.2.2, arcParam σ z x) := by
  refine IsOpenMap.of_nhds_le fun y U hU => ?_
  obtain ⟨δ, ε, g, hg, -, -, -⟩ := exists_chartAt σ y.2
  set a₀ := (g.param (y.1.2.1, y.1.2.2.1)).1 with ha₀
  have hε := hg.pos
  rw [mem_map] at hU
  have hsec : ContinuousAt (fun q : ℝ × ExtSimplex l => g.curve (q.1, q.2.1)) (a₀, y.1.2.2) := by
    refine (g.smooth_curve.continuousOn.continuousAt (g.isOpen_dom.mem_nhds ?_)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact hg.param_mem
  have hnear : ∀ᶠ q : ℝ × ExtSimplex l in 𝓝 (a₀, y.1.2.2), (q.1, q.2.1) ∈ g.dom ∧
      ∀ w : σ.M, w.1.2.1 = g.curve (q.1, q.2.1) → w.1.2.2 = q.2 →
        w ∈ (fun x : σ.M => (x.1.2.2, arcParam σ z x)) ⁻¹' U := by
    rw [nhds_subtype_eq_comap, mem_comap] at hU
    obtain ⟨U₀, hU₀, hsub⟩ := hU
    have hcont : ContinuousAt (fun q : ℝ × ExtSimplex l =>
        (((0 : Fin 0 → ℝ), g.curve (q.1, q.2.1), q.2) : Total 0 (k + 1) l)) (a₀, y.1.2.2) :=
      continuousAt_const.prodMk (hsec.prodMk continuous_snd.continuousAt)
    have hy0 : (((0 : Fin 0 → ℝ), g.curve (a₀, y.1.2.2.1), y.1.2.2) : Total 0 (k + 1) l) = y.1 :=
      Prod.ext (Subsingleton.elim _ _) (Prod.ext hg.curve_param rfl)
    refine ((continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousAt.eventually
      (g.isOpen_dom.mem_nhds hg.param_mem)).and ?_
    filter_upwards [hcont.preimage_mem_nhds (by simpa only [hy0] using hU₀)] with q hq w hw hws
    exact hsub (show w.1 ∈ U₀ by
      rwa [show w.1 = ((0 : Fin 0 → ℝ), g.curve (q.1, q.2.1), q.2) from
        Prod.ext (Subsingleton.elim _ _) (Prod.ext hw hws)])
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 hnear
  set η' := min η ε / 2 with hη'
  have hη0 : 0 < η' := half_pos (lt_min hη hε)
  have hηη : η' < η := (half_lt_self (lt_min hη hε)).trans_le (min_le_left _ _)
  have hηε : η' < ε := (half_lt_self (lt_min hη hε)).trans_le (min_le_right _ _)
  have hIcc : Icc (a₀ - η') (a₀ + η') ⊆ ball a₀ ε := fun a ha => by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  have hmemM : ∀ q : ℝ × ExtSimplex l, q.1 ∈ Icc (a₀ - η') (a₀ + η') →
      dist q.2 y.1.2.2 < η' → (q.1, q.2.1) ∈ g.dom := fun q hq hqs => by
    rw [hg.dom_eq, mem_ball, Prod.dist_eq]
    exact max_lt (hIcc hq) (hqs.trans hηε)
  let D : Set (ℝ × ExtSimplex l) := Icc (a₀ - η') (a₀ + η') ×ˢ ball y.1.2.2 η'
  let V : D → ℝ := fun q => arcParam σ z ⟨((0 : Fin 0 → ℝ), g.curve (q.1.1, q.1.2.1), q.1.2),
    hg.curve_mem (hmemM q.1 q.2.1 q.2.2)⟩
  have hVc : Continuous V := h.continuous_arcParam.comp (Continuous.subtype_mk
    (continuous_const.prodMk ((g.smooth_curve.continuousOn.comp_continuous (by fun_prop)
      fun q : D => hmemM q.1 q.2.1 q.2.2).prodMk (by fun_prop))) _)
  let at' : ∀ a ∈ Icc (a₀ - η') (a₀ + η'), ∀ s ∈ ball y.1.2.2 η', D := fun a ha s hs =>
    ⟨(a, s), ha, hs⟩
  have hy₀ : y.1.2.2 ∈ ball y.1.2.2 η' := mem_ball_self hη0
  have hlo : a₀ - η' ∈ Icc (a₀ - η') (a₀ + η') := left_mem_Icc.2 (by linarith)
  have hhi : a₀ + η' ∈ Icc (a₀ - η') (a₀ + η') := right_mem_Icc.2 (by linarith)
  have hmid : a₀ ∈ Icc (a₀ - η') (a₀ + η') := ⟨by linarith, by linarith⟩
  obtain ⟨P, hP, hinj⟩ := h.exists_chartLine hg y.1.2.2 (mem_ball_self hε)
  have hPV : ∀ a (ha : a ∈ Icc (a₀ - η') (a₀ + η')),
      arcParam σ z (P a) = V (at' a ha _ hy₀) := fun a ha =>
    congrArg (arcParam σ z) (Subtype.ext (hP a (hIcc ha)).2)
  have hstrict : arcParam σ z y ∈ Ioo (min (V (at' _ hlo _ hy₀)) (V (at' _ hhi _ hy₀)))
      (max (V (at' _ hlo _ hy₀)) (V (at' _ hhi _ hy₀))) := by
    have hy' : arcParam σ z y = arcParam σ z (P a₀) := congrArg _ (Subtype.ext <|
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext hg.curve_param.symm rfl) :
        y.1 = ((0 : Fin 0 → ℝ), g.curve (a₀, y.1.2.2.1), y.1.2.2)).trans
          (hP a₀ (hIcc hmid)).2.symm)
    rcases h.exists_strictMonoOn_chart hg (convex_ball _ ε).ordConnected
      (fun a ha => (hP a ha).1) P (fun a ha => (hP a ha).2) with hm | hm
    · have h₁ := hm.1 (hIcc hlo) (hIcc hmid) (show a₀ - η' < a₀ by linarith)
      have h₂ := hm.1 (hIcc hmid) (hIcc hhi) (show a₀ < a₀ + η' by linarith)
      rw [← hPV _ hlo, ← hPV _ hhi, hy']
      exact ⟨(min_le_left _ _).trans_lt h₁, h₂.trans_le (le_max_right _ _)⟩
    · have h₁ := hm.1 (hIcc hlo) (hIcc hmid) (show a₀ - η' < a₀ by linarith)
      have h₂ := hm.1 (hIcc hmid) (hIcc hhi) (show a₀ < a₀ + η' by linarith)
      rw [← hPV _ hlo, ← hPV _ hhi, hy']
      exact ⟨(min_le_right _ _).trans_lt h₂, h₁.trans_le (le_max_left _ _)⟩
  have hend : ∀ a (ha : a ∈ Icc (a₀ - η') (a₀ + η')),
      Continuous fun s : ball y.1.2.2 η' => V (at' a ha s.1 s.2) := fun a ha =>
    hVc.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _)
  have hOpen : IsOpen {p : ball y.1.2.2 η' × ℝ |
      p.2 ∈ Ioo (min (V (at' _ hlo p.1.1 p.1.2)) (V (at' _ hhi p.1.1 p.1.2)))
        (max (V (at' _ hlo p.1.1 p.1.2)) (V (at' _ hhi p.1.1 p.1.2)))} :=
    (isOpen_lt (((hend _ hlo).min (hend _ hhi)).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (((hend _ hlo).max (hend _ hhi)).comp continuous_fst))
  have hemb : Topology.IsOpenEmbedding fun p : ball y.1.2.2 η' × ℝ =>
      ((p.1.1, p.2) : ExtSimplex l × ℝ) :=
    (isOpen_ball.isOpenEmbedding_subtypeVal).prodMap .id
  refine mem_of_superset ((hemb.isOpenMap _ hOpen).mem_nhds
    ⟨(⟨_, hy₀⟩, arcParam σ z y), hstrict, rfl⟩) ?_
  rintro _ ⟨⟨⟨s, hs⟩, t⟩, ht, rfl⟩
  have hVs : ContinuousOn (fun a => if ha : a ∈ Icc (a₀ - η') (a₀ + η') then V (at' a ha s hs)
      else 0) (Icc (a₀ - η') (a₀ + η')) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hVc.comp (Continuous.subtype_mk
      ((continuous_subtype_val (p := (· ∈ Icc (a₀ - η') (a₀ + η')))).prodMk
        (continuous_const (y := s))) fun a => ⟨a.2, hs⟩)).congr fun a => ?_
    simp only [domRestrict_apply, dif_pos a.2]
    rfl
  obtain ⟨a, ha, hat⟩ := intermediate_value_uIcc
    (hVs.mono (uIcc_subset_Icc hlo hhi)) (show t ∈ uIcc _ _ by
      simp only [dif_pos hlo, dif_pos hhi]
      exact ⟨ht.1.le, ht.2.le⟩)
  have ha' := uIcc_subset_Icc hlo hhi ha
  simp only [dif_pos ha'] at hat
  obtain ⟨-, hin⟩ := hηsub (y := (a, s)) (by
    rw [Prod.dist_eq]
    refine max_lt ?_ (lt_trans hs hηη)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha'.1, ha'.2])
  have := hin ⟨((0 : Fin 0 → ℝ), g.curve (a, s.1), s), hg.curve_mem (hmemM (a, s) ha' hs)⟩ rfl rfl
  rw [mem_preimage] at this
  convert this using 2
  exact hat.symm

/-- The parameter with the parameter of the member is locally injective and open. -/
theorem isLocalHomeomorph_arcParam :
    IsLocalHomeomorph fun x : σ.M => (x.1.2.2, arcParam σ z x) := by
  have hc : Continuous fun x : σ.M => (x.1.2.2, arcParam σ z x) :=
    ((continuous_snd.comp continuous_snd).comp continuous_subtype_val).prodMk
      h.continuous_arcParam
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨δ, ε, g, hg, hev, -, -⟩ := exists_chartAt σ x.2
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 hev
  refine ⟨W, hWo.mem_nhds hxW,
    .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_ ?_⟩
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ e
    obtain ⟨hs, hv⟩ := Prod.ext_iff.1 e
    obtain ⟨hb, hye⟩ := hW y hy
    obtain ⟨hb', hye'⟩ := hW y' hy'
    have hb2 := hb
    rw [hg.dom_eq, mem_ball, Prod.dist_eq, max_lt_iff] at hb2
    have hb2' := hb'
    rw [hg.dom_eq, mem_ball, Prod.dist_eq, max_lt_iff] at hb2'
    obtain ⟨P, hP, hinj⟩ := h.exists_chartLine hg y.1.2.2 hb2.2
    have key : ∀ w : σ.M, w.1.2.2 = y.1.2.2 → (g.param (w.1.2.1, w.1.2.2.1)).1 ∈
        ball (g.param (x.1.2.1, x.1.2.2.1)).1 ε →
        w.1.2.1 = g.curve (g.param (w.1.2.1, w.1.2.2.1)) →
        P (g.param (w.1.2.1, w.1.2.2.1)).1 = w := by
      intro w hws hwb hwe
      refine Subtype.ext ((hP _ hwb).2.trans (Prod.ext (Subsingleton.elim _ _)
        (Prod.ext ?_ hws.symm)))
      rw [← hws]
      exact hwe.symm
    have e₁ := key y rfl hb2.1 hye
    have e₂ := key y' hs.symm hb2'.1 hye'
    refine Subtype.ext ?_
    change y = y'
    rw [← e₁, ← e₂]
    exact congrArg P (hinj hb2.1 hb2'.1 (by simp only [e₁, e₂]; exact hv))
  exact h.isOpenMap_arcParam.comp hWo.isOpenMap_subtype_val

/-- The parameters over compact sets are those of compact parts of the family. -/
theorem isProperMap_arcParam : IsProperMap fun x : σ.M => (x.1.2.2, arcParam σ z x) := by
  have hc : Continuous fun x : σ.M => (x.1.2.2, arcParam σ z x) :=
    ((continuous_snd.comp continuous_snd).comp continuous_subtype_val).prodMk
      h.continuous_arcParam
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩
  obtain ⟨R, hR⟩ := (hC.image continuous_snd).isBounded.subset_closedBall 0
  set ρ := (max R 0) ^ 2 / (1 + (max R 0) ^ 2) with hρdef
  have hρ : ρ ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  let lo : Fin (k + 1) → ExtSimplex l → ℝ := Fin.lastCases
    (fun s => z s (Fin.last k) - ρ * (z s (Fin.last k) - (σ.I (Fin.last k)).a 0 s))
    fun i s => (σ.I i.castSucc).b (c i.castSucc).castSucc s
  let hi : Fin (k + 1) → ExtSimplex l → ℝ := Fin.lastCases
    (fun s => z s (Fin.last k) + ρ * ((σ.I (Fin.last k)).b (Fin.last _) s - z s (Fin.last k)))
    fun i s => (σ.I i.castSucc).a (c i.castSucc).succ s
  have hcont : ∀ i, Continuous (lo i) ∧ Continuous (hi i) := fun i => by
    induction i using Fin.lastCases with
    | last =>
      have hz := (continuous_apply (Fin.last k)).comp h.continuous
      have h₁ := IntSimplex.continuous_a (σ.I (Fin.last k)) 0
      have h₂ := IntSimplex.continuous_b (σ.I (Fin.last k)) (Fin.last _)
      simp only [lo, hi, Fin.lastCases_last]
      exact ⟨hz.sub (continuous_const.mul (hz.sub h₁)), hz.add (continuous_const.mul (h₂.sub hz))⟩
    | cast i =>
      simp only [lo, hi, Fin.lastCases_castSucc]
      exact ⟨IntSimplex.continuous_b _ _, IntSimplex.continuous_a _ _⟩
  have hbound : ∀ i s, lo i s < hi i s ∨ lo i s = hi i s := fun i s => by
    induction i using Fin.lastCases with
    | last =>
      refine le_iff_lt_or_eq.1 ?_
      simp only [lo, hi, Fin.lastCases_last]
      nlinarith [(h.mem_span (Fin.last k) s).1, (h.mem_span (Fin.last k) s).2, hρ.1]
    | cast i =>
      simp only [lo, hi, Fin.lastCases_castSucc]
      exact Or.inl ((h.mem_gap _ s).1.trans (h.mem_gap _ s).2)
  have hspan : ∀ i s, ∀ t ∈ Icc (lo i s) (hi i s),
      t ∈ Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s) := fun i s t ht => by
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨h₁, h₂⟩ := h.mem_span (Fin.last k) s
      simp only [lo, hi, Fin.lastCases_last] at ht
      exact ⟨by nlinarith [ht.1, hρ.2], by nlinarith [ht.2, hρ.2]⟩
    | cast i =>
      simp only [lo, hi, Fin.lastCases_castSucc] at ht
      exact ⟨lt_of_lt_of_le
          (((σ.I _).a_mono 0 _ (Fin.zero_le _) s).trans_lt ((σ.I _).lt _ s)) ht.1,
        lt_of_le_of_lt ht.2 (((σ.I _).lt _ s).trans_le ((σ.I _).b_mono _ _ (Fin.le_last _) s))⟩
  let mix : (Fin (k + 1) → ℝ) × ExtSimplex l → (Fin (k + 1) → ℝ) × ExtSimplex l := fun q =>
    (fun i => lo i q.2 + q.1 i * (hi i q.2 - lo i q.2), q.2)
  let Q := mix '' ((univ.pi fun _ => Icc (0 : ℝ) 1) ×ˢ (Prod.fst '' C))
  have hQc : IsCompact Q := by
    refine ((isCompact_univ_pi fun _ => isCompact_Icc).prod (hC.image continuous_fst)).image ?_
    refine (continuous_pi fun i => ?_).prodMk continuous_snd
    exact ((hcont i).1.comp continuous_snd).add (((continuous_apply i).comp continuous_fst).mul
      (((hcont i).2.comp continuous_snd).sub ((hcont i).1.comp continuous_snd)))
  have hQbox : Q ⊆ boxFamily σ.I := by
    rintro _ ⟨⟨θ, s⟩, ⟨hθ, -⟩, rfl⟩ i
    have h₁ : lo i s ≤ hi i s := le_iff_lt_or_eq.2 (hbound i s)
    have h₂ : θ i ∈ Icc (0 : ℝ) 1 := hθ i trivial
    exact hspan i s _ ⟨by nlinarith [h₂.1], by nlinarith [h₂.2]⟩
  have hsub : (fun x : σ.M => (x.1.2.2, arcParam σ z x)) ⁻¹' C ⊆
      Subtype.val ⁻¹' (σ.M ∩ Prod.snd ⁻¹' Q) := by
    intro x hx
    refine ⟨x.2, ?_⟩
    have hv : |arcParam σ z x| ≤ max R 0 := by
      have := hR (mem_image_of_mem Prod.snd hx)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      exact this.trans (le_max_left _ _)
    have hlev : |level ((σ.I (Fin.last k)).a 0 x.1.2.2) (z x.1.2.2 (Fin.last k))
        ((σ.I (Fin.last k)).b (Fin.last _) x.1.2.2) (x.1.2.1 (Fin.last k))| ≤ ρ := by
      rw [← h.abs_signedLevel, ← h.signedProfile_arcParam, signedProfile, abs_div, abs_mul,
        abs_abs, abs_mul_abs_self,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + arcParam σ z x ^ 2), hρdef, ← sq,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_self_le_mul_self (abs_nonneg _) hv, abs_mul_abs_self (arcParam σ z x)]
    have hIcc : ∀ i, x.1.2.1 i ∈ Icc (lo i x.1.2.2) (hi i x.1.2.2) := fun i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [lo, hi, Fin.lastCases_last]
        exact mem_Icc_of_abs_level_le (h.mem_span _ _).1 (h.mem_span _ _).2 hlev
      | cast i =>
        simp only [lo, hi, Fin.lastCases_castSucc]
        exact Ioo_subset_Icc_self (h.mem_gap_castSucc x i)
    refine ⟨(fun i => (x.1.2.1 i - lo i x.1.2.2) / (hi i x.1.2.2 - lo i x.1.2.2), x.1.2.2),
      ⟨fun i _ => ?_, ⟨_, hx, rfl⟩⟩, Prod.ext (funext fun i => ?_) rfl⟩
    · obtain ⟨h₁, h₂⟩ := hIcc i
      rcases hbound i x.1.2.2 with hb | hb
      · exact ⟨div_nonneg (sub_nonneg.2 h₁) (sub_pos.2 hb).le,
          (div_le_one (sub_pos.2 hb)).2 (by linarith)⟩
      · simp [hb]
    · obtain ⟨h₁, h₂⟩ := hIcc i
      change lo i x.1.2.2 + _ / (hi i x.1.2.2 - lo i x.1.2.2) * _ = _
      rcases hbound i x.1.2.2 with hb | hb
      · rw [div_mul_cancel₀ _ (sub_pos.2 hb).ne']
        ring
      · rw [hb, sub_self, mul_zero, add_zero]
        linarith
  refine IsCompact.of_isClosed_subset ?_ (hC.isClosed.preimage hc) hsub
  rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_self_of_subset_left inter_subset_left]
  exact σ.proper Q hQbox hQc

/-- The fibres of the parameter are finite. -/
theorem finite_arcParam_eq (q : ExtSimplex l × ℝ) :
    ((fun x : σ.M => (x.1.2.2, arcParam σ z x)) ⁻¹' {q}).Finite :=
  (h.isProperMap_arcParam.isCompact_preimage isCompact_singleton).finite
    (.of_openPartialHomeomorph _ subset_rfl fun e _ =>
      (h.isLocalHomeomorph_arcParam e).imp fun _ hφ => ⟨hφ.1, hφ.2.symm⟩)

/-- **The family is the product of the parameters and the line**, by the parameter. -/
theorem exists_homeomorph :
    ∃ e : σ.M ≃ₜ ExtSimplex l × ℝ, ∀ x, e x = (x.1.2.2, arcParam σ z x) := by
  let Φ : σ.M → ExtSimplex l × ℝ := fun x => (x.1.2.2, arcParam σ z x)
  have hloc : IsLocalHomeomorph Φ := h.isLocalHomeomorph_arcParam
  have hcov : IsCoveringMap Φ := isCoveringMap_iff_isCoveringMapOn_univ.2
    (h.isProperMap_arcParam.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun q _ => h.finite_arcParam_eq q) hloc.isLocalHomeomorphOn)
  let χ : ExtSimplex l × ℝ ≃ₜ (Fin l → ℝ) × ℝ :=
    (DimensionZero.chart l).prodCongr (Homeomorph.refl ℝ)
  have : ContractibleSpace (ExtSimplex l × ℝ) := χ.contractibleSpace
  have : LocallyPathConnectedSpace (ExtSimplex l × ℝ) :=
    χ.isOpenEmbedding.locallyPathConnectedSpace
  let s₀ : ExtSimplex l := ExtSimplex.vertex 0
  have hz₀ := ((h.horizontal_iff ((0 : Fin 0 → ℝ), z s₀, s₀)).2 rfl).1
  let x₀ : σ.M := ⟨_, hz₀⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (.id _) (Φ x₀) x₀ rfl
  have hΦF : ∀ q, Φ (F q) = q := fun q => congrFun hF q
  have hopen : IsOpen (range F) :=
    (IsLocalHomeomorph.of_comp (g := Φ) (f := F) (by
      rw [show Φ ∘ F = id from funext hΦF]
      exact (Homeomorph.refl _).isLocalHomeomorph) hloc F.continuous).isOpenMap.isOpen_range
  have hclosed : IsClosed (range F) := by
    have : range F = {x | F (Φ x) = x} := by
      ext x
      refine ⟨?_, fun hx => ⟨_, hx⟩⟩
      rintro ⟨q, rfl⟩
      exact congrArg F (hΦF q)
    rw [this]
    exact isClosed_eq (F.continuous.comp hloc.continuous) continuous_id
  have hsurj : ∀ x, F (Φ x) = x := fun x => by
    have key : x ∈ range F := by
      obtain ⟨⟨x₀, y, t⟩, hx⟩ := x
      obtain rfl : x₀ = 0 := Subsingleton.elim _ _
      have hin : Continuous fun y : memberSet σ t => (⟨((0 : Fin 0 → ℝ), y.1, t), y.2⟩ : σ.M) := by
        fun_prop
      have : PreconnectedSpace (memberSet σ t) :=
        isPreconnected_iff_preconnectedSpace.1 (h.isPreconnected _)
      rcases isClopen_iff.1 (IsClopen.preimage ⟨hclosed, hopen⟩ hin) with he | he
      · have hFt : (F (t, 0)).1.2.2 = t := congrArg Prod.fst (hΦF (t, 0))
        obtain ⟨⟨⟨w₀, w, t'⟩, hw⟩, hF'⟩ : ∃ p : σ.M, F (t, 0) = p := ⟨_, rfl⟩
        obtain rfl : w₀ = 0 := Subsingleton.elim _ _
        rw [hF'] at hFt
        obtain rfl : t' = t := hFt
        exact absurd ⟨(t', 0), hF'⟩ (eq_empty_iff_forall_notMem.1 he ⟨w, hw⟩)
      · exact eq_univ_iff_forall.1 he ⟨y, hx⟩
    obtain ⟨q, rfl⟩ := key
    exact congrArg F (hΦF q)
  exact ⟨⟨⟨Φ, F, hsurj, hΦF⟩, hloc.continuous, F.continuous⟩, fun _ => rfl⟩

end IsCentredArc

end TangleGeneral.Generation
