import Canon.StableMappingClass.PositiveBoundary.Proofs.DiscCentres
import Canon.StableMappingClass.PositiveBoundary.Proofs.DiscReaches
import Canon.StableMappingClass.PositiveBoundary.Proofs.PositiveCuts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.TietzeExtension

/-!
# Round discs at generic centres

Around generic centres the round discs of one small radius in the charts are disjoint and keep
away from the chosen levels.  With levels at the centres and weights one where the centres are
needed they are the data of a surgery.

## Main results

* `StableMappingClass.PositiveBoundary.exists_discFamily`
-/

open Set Filter Canon.Bordism CobordismProgram CobordismProgram.Submanifolds
open scoped Topology ContDiff

noncomputable section

namespace StableMappingClass.PositiveBoundary

/-- A vector of a nonzero submodule is a multiple by its norm of a unit vector there. -/
theorem exists_unit_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℝ E} (hL : L ≠ ⊥) {v : E} (hv : v ∈ L) :
    ∃ u ∈ L, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  by_cases h0 : v = 0
  · obtain ⟨u, huL, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    exact ⟨‖u‖⁻¹ • u, L.smul_mem _ huL, norm_smul_inv_norm hu, by simp [h0]⟩
  · exact ⟨‖v‖⁻¹ • v, L.smul_mem _ hv, norm_smul_inv_norm h0,
      by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]⟩

/-- A property near every point of a centre over a compact set holds on small balls. -/
theorem eventually_ball {Y P : Type*} [PseudoMetricSpace Y] [TopologicalSpace P] {C : Set P}
    (hC : IsCompact C) {c : Y} {p : Y → P → Prop}
    (h : ∀ s ∈ C, ∀ᶠ z : Y × P in 𝓝 (c, s), p z.1 z.2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ Metric.closedBall c (2 * ρ), ∀ s ∈ C, p y s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hC.eventually_forall_of_forall_eventually h)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hδ))] with ρ hρ y hy
  refine hball (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) ?_))
  have : ρ < δ / 2 := hρ
  linarith

variable {r d : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P : Type} [TopologicalSpace P]
  {v : P → Member D} {ρ : ℝ} {s : P} {e : EuclideanSpace ℝ (Fin (r + 1))}

namespace DiscCentre

variable (Z : DiscCentre d (familyGraph v))

/-- The squared radius about the centre, in units of `ρ`. -/
def radiusOf (ρ : ℝ) (q : EuclideanSpace ℝ (Fin (r + 1)) × P) : ℝ :=
  ‖ρ⁻¹ • ((Z.chart q).1 - Z.centre)‖ ^ 2

/-- The squared radius is smooth along fibres. -/
theorem isSmooth_radiusOf : IsSmoothAlongFibres (Z.radiusOf ρ) Z.chart.source :=
  (IsSmoothAlongFibres.of_contDiffOn_fst (P := P) (W := univ)
    (g := fun y : EuclideanSpace ℝ (Fin (r + 1)) => ‖ρ⁻¹ • (y - Z.centre)‖ ^ 2) isOpen_univ
    ((((contDiff_id.sub contDiff_const).const_smul ρ⁻¹).norm_sq ℝ).contDiffOn)
    fun _ _ => trivial).comp Z.isSmooth_chart Z.chart.open_source isOpen_univ fun _ _ => trivial

/-- A squared radius is at most `4` in the ball of radius `2ρ`. -/
theorem radiusOf_le_iff (hρ : 0 < ρ) {q : EuclideanSpace ℝ (Fin (r + 1)) × P} :
    Z.radiusOf ρ q ≤ 4 ↔ (Z.chart q).1 ∈ Metric.closedBall Z.centre (2 * ρ) := by
  rw [radiusOf, norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le, Metric.mem_closedBall,
    dist_eq_norm, show (4 : ℝ) = 2 ^ 2 by norm_num,
    sq_le_sq₀ (mul_nonneg (inv_pos.2 hρ).le (norm_nonneg _)) zero_le_two,
    inv_mul_le_iff₀ hρ, mul_comm ρ 2]

/-- The disc over the valid parameters is compact. -/
theorem isCompact_core (hρ : 0 < ρ)
    (hball : Metric.closedBall Z.centre (2 * ρ) ×ˢ Z.valid ⊆ Z.chart.target) :
    IsCompact {q ∈ Z.chart.source | q.2 ∈ Z.valid ∧ Z.radiusOf ρ q ≤ 4} := by
  convert ((isCompact_closedBall Z.centre (2 * ρ)).prod Z.isCompact_valid).image_of_continuousOn
    (Z.chart.continuousOn_symm.mono hball) using 1
  ext q
  constructor
  · rintro ⟨hq, hv, hσ⟩
    refine ⟨Z.chart q, ⟨(Z.radiusOf_le_iff hρ).1 hσ, ?_⟩, Z.chart.left_inv hq⟩
    rw [Z.chart_snd q hq]
    exact hv
  · rintro ⟨⟨y, t⟩, hyt, rfl⟩
    obtain ⟨hs, he, -⟩ := Z.pointAt_mem (hball hyt)
    rw [Z.symm_eq (hball hyt)]
    refine ⟨hs, hyt.2, (Z.radiusOf_le_iff hρ).2 ?_⟩
    rw [he]
    exact hyt.1

/-- A point of a member in a disc is given by its coordinates in the plane. -/
theorem exists_pointAt (hρ : 0 < ρ) (he : e ∈ carrier (v s))
    (hc : (e, s) ∈ Z.chart.source) (hσ : Z.radiusOf ρ (e, s) ≤ 4) :
    ∃ y ∈ (Z.plane : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩
      Metric.closedBall Z.centre (2 * ρ), Z.pointAt y s = e := by
  refine ⟨(Z.chart (e, s)).1, ⟨(Z.mem_iff _ hc).1 he, (Z.radiusOf_le_iff hρ).1 hσ⟩, ?_⟩
  rw [pointAt, show ((Z.chart (e, s)).1, s) = Z.chart (e, s) from
    Prod.ext rfl (Z.chart_snd _ hc).symm, Z.chart.left_inv hc]

/-- A point of the plane in the ball gives a point of the disc. -/
theorem pointAt_disc
    (hball : Metric.closedBall Z.centre (2 * ρ) ×ˢ Z.valid ⊆ Z.chart.target) (hs : s ∈ Z.valid)
    {y : EuclideanSpace ℝ (Fin (r + 1))} (hy : y ∈ Z.plane)
    (hyb : y ∈ Metric.closedBall Z.centre (2 * ρ)) :
    Z.pointAt y s ∈ carrier (v s) ∧ (Z.pointAt y s, s) ∈ Z.chart.source ∧
      Z.radiusOf ρ (Z.pointAt y s, s) = ‖ρ⁻¹ • (y - Z.centre)‖ ^ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := Z.pointAt_mem (hball (show (y, s) ∈ _ ×ˢ Z.valid from ⟨hyb, hs⟩))
  exact ⟨h₃ hy, h₁, by rw [radiusOf, h₂]⟩

/-- The disc in a member is the image of the ball in the plane. -/
theorem disc_eq (hρ : 0 < ρ)
    (hball : Metric.closedBall Z.centre (2 * ρ) ×ˢ Z.valid ⊆ Z.chart.target) (hs : s ∈ Z.valid) :
    {e | e ∈ carrier (v s) ∧ (e, s) ∈ {q ∈ Z.chart.source | q.2 ∈ Z.valid ∧ Z.radiusOf ρ q ≤ 4}} =
      (Z.pointAt · s) ''
        ((Z.plane : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩ Metric.closedBall Z.centre
            (2 * ρ)) := by
  ext e
  constructor
  · rintro ⟨he, hc, -, hσ⟩
    obtain ⟨y, hy, hye⟩ := Z.exists_pointAt hρ he hc hσ
    exact ⟨y, hy, hye⟩
  · rintro ⟨y, ⟨hy, hyb⟩, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := Z.pointAt_disc hball hs hy hyb
    refine ⟨h₁, h₂, hs, ?_⟩
    rw [Z.radiusOf_le_iff hρ, (Z.pointAt_mem (hball (show (y, s) ∈ _ ×ˢ Z.valid from
      ⟨hyb, hs⟩))).2.1]
    exact hyb

/-- The points of the coordinates move continuously in the ball. -/
theorem continuousOn_pointAt_ball
    (hball : Metric.closedBall Z.centre (2 * ρ) ×ˢ Z.valid ⊆ Z.chart.target) (hs : s ∈ Z.valid) :
    ContinuousOn (Z.pointAt · s) (Metric.closedBall Z.centre (2 * ρ)) :=
  Z.continuousOn_pointAt.comp (Continuous.prodMk_left s).continuousOn
    fun _ hy => hball ⟨hy, hs⟩

/-- The points of the coordinates depend continuously near the centre over the valid
parameters. -/
theorem continuousAt_pointAt (hs : s ∈ Z.valid) :
    ContinuousAt (fun q : EuclideanSpace ℝ (Fin (r + 1)) × P => Z.pointAt q.1 q.2) (Z.centre, s) :=
  Z.continuousOn_pointAt.continuousAt (Z.chart.open_target.mem_nhds (Z.mem_target s hs))

end DiscCentre

/-- Discs which are the balls of one radius in the plane of a chart are round. -/
theorem DiscCentre.isRound {ι : Type} {G : DiscFamily v ι} {x : ι}
    (Z : DiscCentre d (familyGraph v)) (hd : 2 ≤ d) (hρ : 0 < ρ)
    (hball : Metric.closedBall Z.centre (2 * ρ) ×ˢ Z.valid ⊆ Z.chart.target) (hs : s ∈ Z.valid)
    (hdisc : G.discAt x s = (Z.pointAt · s) ''
      ((Z.plane : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩ Metric.closedBall Z.centre (2 * ρ)))
    (hrad : G.radius x = Z.radiusOf ρ) : G.IsRound x s := by
  have hrank : 1 < Module.rank ℝ Z.plane := by
    rw [← Module.finrank_eq_rank, Z.finrank_plane]
    exact_mod_cast hd
  have hcont := Z.continuousOn_pointAt_ball hball hs
  have hσ : ∀ y ∈ Z.plane, y ∈ Metric.closedBall Z.centre (2 * ρ) →
      G.radius x (Z.pointAt y s, s) = (ρ⁻¹ * ‖y - Z.centre‖) ^ 2 := fun y hy hyb => by
    have := (Z.pointAt_disc hball hs hy hyb).2.2
    rw [hrad]
    rwa [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le] at this
  refine ⟨?_, ?_, fun e he => ?_⟩
  · rw [hdisc]
    exact (((isCompact_closedBall _ _).inter_left
      (Submodule.closed_of_finiteDimensional _))).image_of_continuousOn
        (hcont.mono inter_subset_right)
  · have hsph := (isPreconnected_sphere hrank ⟨Z.centre, Z.centre_mem⟩ (2 * ρ)).image
      (fun y => Z.pointAt (y : EuclideanSpace ℝ (Fin (r + 1))) s)
      (hcont.comp continuous_subtype_val.continuousOn fun y hy => ?_)
    swap
    · rw [mem_sphere_iff_norm] at hy
      exact mem_closedBall_iff_norm.2 hy.le
    convert hsph using 1
    ext e
    constructor
    · rintro ⟨he, h4⟩
      rw [hdisc] at he
      obtain ⟨y, ⟨hy, hyb⟩, rfl⟩ := he
      rw [hσ y hy hyb, show (4 : ℝ) = 2 ^ 2 by norm_num,
        sq_eq_sq₀ (by positivity) zero_le_two, inv_mul_eq_iff_eq_mul₀ hρ.ne'] at h4
      refine ⟨⟨y, hy⟩, mem_sphere_iff_norm.2 ?_, rfl⟩
      show ‖y - Z.centre‖ = 2 * ρ
      rw [h4, mul_comm]
    · rintro ⟨⟨y, hy⟩, hyn, rfl⟩
      have hn : ‖y - Z.centre‖ = 2 * ρ := mem_sphere_iff_norm.1 hyn
      have hyb := mem_closedBall_iff_norm.2 hn.le
      refine ⟨by rw [hdisc]; exact ⟨y, ⟨hy, hyb⟩, rfl⟩, ?_⟩
      rw [hσ y hy hyb, hn]
      field_simp
      norm_num
  · rw [hdisc] at he
    obtain ⟨y, ⟨hy, hyb⟩, rfl⟩ := he
    obtain ⟨u, huL, hu, huy⟩ := exists_unit_direction
      (fun hbot => by
        rw [hbot, rank_bot] at hrank
        exact absurd hrank (not_lt.2 zero_le_one))
      (Z.plane.sub_mem hy Z.centre_mem)
    let c := fun t : ℝ => Z.centre + (ρ * Real.sqrt t) • u
    have hn : ∀ t, ‖c t - Z.centre‖ = ρ * Real.sqrt t := fun t => by
      simp [c, norm_smul, hu, abs_of_pos hρ, abs_of_nonneg (Real.sqrt_nonneg t)]
    have hcb : ∀ t ∈ Icc (0 : ℝ) 4, c t ∈ Metric.closedBall Z.centre (2 * ρ) := fun t ht => by
      rw [mem_closedBall_iff_norm, hn, mul_comm 2 ρ]
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ht.2).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])) hρ.le
    have hcL : ∀ t, c t ∈ Z.plane := fun t =>
      Z.plane.add_mem Z.centre_mem (Z.plane.smul_mem _ huL)
    refine ⟨fun t => Z.pointAt (c t) s, hcont.comp (by fun_prop) hcb,
        fun t ht => ⟨?_, ?_⟩, ?_⟩
    · rw [hdisc]
      exact ⟨c t, ⟨hcL t, hcb t ht⟩, rfl⟩
    · rw [hσ _ (hcL t) (hcb t ht), hn, inv_mul_cancel_left₀ hρ.ne', Real.sq_sqrt ht.1]
    · show Z.pointAt (c (G.radius x (Z.pointAt y s, s))) s = Z.pointAt y s
      congr 1
      simp only [c, hσ y hy hyb, Real.sqrt_sq (show 0 ≤ ρ⁻¹ * ‖y - Z.centre‖ by positivity),
        mul_inv_cancel_left₀ hρ.ne', ← huy, add_sub_cancel]

/-- Discs which are balls in the plane of a chart, levelled at the centre and off a level, are
beside it. -/
theorem DiscCentre.isBeside {ι : Type} {G : DiscFamily v ι} {x : ι}
    (Z : DiscCentre d (familyGraph v)) (hρ : 0 < ρ)
    (hball : Metric.closedBall Z.centre (2 * ρ) ×ˢ Z.valid ⊆ Z.chart.target) (hs : s ∈ Z.valid)
    (hdisc : G.discAt x s = (Z.pointAt · s) ''
      ((Z.plane : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩ Metric.closedBall Z.centre (2 * ρ)))
    (hlev : G.level x s = Z.point s 0) {a : ℝ}
    (hoff : ∀ y ∈ Metric.closedBall Z.centre (2 * ρ), Z.pointAt y s 0 ≠ a) :
    G.IsBeside x s a := by
  have hpc : IsPreconnected ((fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) '' G.discAt
      x s) := by
    rw [hdisc]
    exact ((Z.plane.convex.inter (convex_closedBall _ _)).isPreconnected.image _
      ((Z.continuousOn_pointAt_ball hball hs).mono inter_subset_right)).image _
        (PiLp.continuous_apply 2 _ 0).continuousOn
  have hne : a ∉ (fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) '' G.discAt x s := by
    rw [hdisc]
    rintro ⟨_, ⟨y, ⟨-, hy⟩, rfl⟩, hya⟩
    exact hoff y hy hya
  have hl : G.level x s ∈ (fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) '' G.discAt x s := by
    rw [hdisc, hlev]
    exact ⟨_, ⟨_, ⟨Z.centre_mem, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩, rfl⟩
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hl hne) with hlt | hgt
  · refine Or.inr ⟨fun e he => ?_, hlt⟩
    by_contra hle
    exact hne (hpc.Icc_subset hl ⟨e, he, rfl⟩ ⟨hlt.le, not_lt.1 hle⟩)
  · refine Or.inl ⟨fun e he => ?_, hgt⟩
    by_contra hle
    exact hne (hpc.Icc_subset ⟨e, he, rfl⟩ hl ⟨not_lt.1 hle, hgt.le⟩)

variable [CompactSpace P] [T2Space P] {κ : Type} [Fintype κ] {w : κ → ℝ} {K : κ → Set P}

omit [CompactSpace P] in
/-- One small radius at generic centres: the balls lie in the charts, and the discs are pairwise
disjoint and off the levels. -/
theorem exists_radius (hK : ∀ k, IsCompact (K k)) {ι : Type} [Fintype ι]
    (Z : ι → DiscCentre d (familyGraph v))
    (hZ : IsProperFamily.IsGeneric (height r) w K Z) :
    ∃ ρ > 0,
      (∀ x, Metric.closedBall (Z x).centre (2 * ρ) ×ˢ (Z x).valid ⊆ (Z x).chart.target) ∧
      (∀ x y, x ≠ y → ∀ z ∈ Metric.closedBall ((Z x).centre, (Z y).centre) (2 * ρ),
        ∀ s ∈ (Z x).valid ∩ (Z y).valid, (Z x).pointAt z.1 s ≠ (Z y).pointAt z.2 s) ∧
      ∀ x k, ∀ z ∈ Metric.closedBall ((Z x).centre, w k) (2 * ρ),
        ∀ s ∈ (Z x).valid ∩ K k, (Z x).pointAt z.1 s 0 ≠ z.2 := by
  classical
  have h₁ : ∀ x, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ Metric.closedBall (Z x).centre (2 * ρ),
      ∀ s ∈ (Z x).valid, (y, s) ∈ (Z x).chart.target := fun x =>
    eventually_ball (Z x).isCompact_valid fun s hs =>
      (Z x).chart.open_target.mem_nhds ((Z x).mem_target s hs)
  have h₂ : ∀ x y, x ≠ y → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ Metric.closedBall ((Z x).centre, (Z y).centre) (2 * ρ),
        ∀ s ∈ (Z x).valid ∩ (Z y).valid, (Z x).pointAt z.1 s ≠ (Z y).pointAt z.2 s := fun x y hxy =>
    eventually_ball ((Z x).isCompact_valid.inter_right (Z y).isCompact_valid.isClosed)
        fun s hs => by
      have hx : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin (r + 1)) ×
          EuclideanSpace ℝ (Fin (r + 1))) × P => (Z x).pointAt z.1.1 z.2)
          (((Z x).centre, (Z y).centre), s) :=
        ContinuousAt.comp (g := fun q : EuclideanSpace ℝ (Fin (r + 1)) × P => (Z x).pointAt q.1 q.2)
          (f := fun z => (z.1.1, z.2)) (x := (((Z x).centre, (Z y).centre), s))
          ((Z x).continuousAt_pointAt hs.1) (continuous_fst.fst.prodMk continuous_snd).continuousAt
      have hy : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin (r + 1)) ×
          EuclideanSpace ℝ (Fin (r + 1))) × P => (Z y).pointAt z.1.2 z.2)
          (((Z x).centre, (Z y).centre), s) :=
        ContinuousAt.comp (g := fun q : EuclideanSpace ℝ (Fin (r + 1)) × P => (Z y).pointAt q.1 q.2)
          (f := fun z => (z.1.2, z.2)) (x := (((Z x).centre, (Z y).centre), s))
          ((Z y).continuousAt_pointAt hs.2) (continuous_fst.snd.prodMk continuous_snd).continuousAt
      exact (hx.prodMk hy).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
        (x := ((Z x).point s, (Z y).point s)) (hZ.1 x y hxy s hs))
  have h₃ : ∀ x k, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall ((Z x).centre, w k) (2 * ρ),
      ∀ s ∈ (Z x).valid ∩ K k, (Z x).pointAt z.1 s 0 ≠ z.2 := fun x k =>
    eventually_ball ((Z x).isCompact_valid.inter_right (hK k).isClosed) fun s hs => by
      have hx : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin (r + 1)) × ℝ) × P =>
          (Z x).pointAt z.1.1 z.2) (((Z x).centre, w k), s) :=
        ContinuousAt.comp (g := fun q : EuclideanSpace ℝ (Fin (r + 1)) × P => (Z x).pointAt q.1 q.2)
          (f := fun z => (z.1.1, z.2)) (x := (((Z x).centre, w k), s))
          ((Z x).continuousAt_pointAt hs.1) (continuous_fst.fst.prodMk continuous_snd).continuousAt
      exact (((PiLp.continuous_apply 2 _ 0).continuousAt.comp hx).prodMk
        continuous_fst.snd.continuousAt).eventually (isOpen_ne_fun continuous_fst continuous_snd
          |>.mem_nhds (x := ((Z x).point s 0, w k)) (hZ.2 x k s hs))
  have h₂' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y, x ≠ y →
      ∀ z ∈ Metric.closedBall ((Z x).centre, (Z y).centre) (2 * ρ),
        ∀ s ∈ (Z x).valid ∩ (Z y).valid, (Z x).pointAt z.1 s ≠ (Z y).pointAt z.2 s :=
    eventually_all.2 fun x => eventually_all.2 fun y => by
      by_cases hxy : x = y
      · exact Eventually.of_forall fun _ h => absurd hxy h
      · exact (h₂ x y hxy).mono fun _ h _ => h
  obtain ⟨ρ, ⟨⟨hρ₁, hρ₂⟩, hρ₃⟩, hρ⟩ := ((((eventually_all.2 h₁).and h₂').and
    (eventually_all.2 fun x => eventually_all.2 fun k => h₃ x k)).and
      eventually_mem_nhdsWithin).exists
  exact ⟨ρ, hρ, fun x q hq => hρ₁ x q.1 hq.1 q.2 hq.2, hρ₂, hρ₃⟩

/-- **Round discs** of one small radius at generic centres. -/
theorem exists_discFamily (hd : 2 ≤ d) (hK : ∀ k, IsCompact (K k)) {ι : Type} [Fintype ι]
    (Z : ι → DiscCentre d (familyGraph v))
    (hZ : IsProperFamily.IsGeneric (height r) w K Z) :
    ∃ (G : DiscFamily v ι) (η H : ℝ), 0 < η ∧
      (∀ x, ∀ q ∈ familyGraph v, q ∈ G.core x → |q.1 0| ≤ H) ∧
      (∀ x, ∀ s ∈ G.valid x, G.IsRound x s) ∧
      (∀ x k, ∀ s ∈ G.valid x ∩ K k, ∀ a ∈ Icc (w k - η) (w k + η), G.IsBeside x s a) ∧
      ∀ x, ∀ s ∈ (Z x).needed, G.weight x s = 1 ∧ (Z x).point s ∈ G.discAt x s := by
  classical
  obtain ⟨ρ, hρ, hb₁, hb₂, hb₃⟩ := exists_radius hK Z hZ
  -- levels and weights
  have hlev : ∀ x, ∃ g : C(P, ℝ), ∀ s ∈ (Z x).valid, g s = (Z x).point s 0 := fun x => by
    have hc : Continuous fun s : (Z x).valid => (Z x).point s.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuousOn_iff_continuous_domRestrict.1
        (Z x).continuousOn_point)
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Z x).isCompact_valid.isClosed ⟨_, hc⟩
    exact ⟨g, fun s hs => congrArg (fun f : C((Z x).valid, ℝ) => f ⟨s, hs⟩) hg⟩
  choose lev hlev using hlev
  have hwt : ∀ x, ∃ f : C(P, ℝ), EqOn f 0 (interior (Z x).valid)ᶜ ∧ EqOn f 1 (Z x).needed ∧
      ∀ s, f s ∈ Icc (0 : ℝ) 1 := fun x =>
    exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
      (Z x).isCompact_needed.isClosed
      (disjoint_left.2 fun s hs hs' => hs ((Z x).needed_subset hs'))
  choose wt hwt₀ hwt₁ hwt₂ using hwt
  have hcpt := fun x => (Z x).isCompact_core hρ (hb₁ x)
  let G : DiscFamily v ι :=
    { weight := fun x => wt x
      level := fun x => lev x
      valid := fun x => (Z x).valid
      dom := fun x => (Z x).chart.source
      radius := fun x => (Z x).radiusOf ρ
      continuous_weight := fun x => (wt x).continuous
      weight_mem := hwt₂
      weight_eq_zero := fun x s hs => hwt₀ x fun h => hs (interior_subset h)
      continuous_level := fun x => (lev x).continuous
      isOpen_dom := fun x => (Z x).chart.open_source
      isSmooth_radius := fun x => (Z x).isSmooth_radiusOf
      radius_nonneg := fun _ _ _ => sq_nonneg _
      isClosed_core := fun x => (hcpt x).isClosed
      disjoint := by
        rintro x y ⟨e, s⟩ he ⟨hxs, hxv, hxσ⟩ ⟨hys, hyv, hyσ⟩
        by_contra hxy
        obtain ⟨a, ha, hae⟩ := (Z x).exists_pointAt hρ he hxs hxσ
        obtain ⟨b, hb, hbe⟩ := (Z y).exists_pointAt hρ he hys hyσ
        refine hb₂ x y hxy (a, b) ?_ s ⟨hxv, hyv⟩ (hae.trans hbe.symm)
        rw [← closedBall_prod_same]
        exact ⟨ha.2, hb.2⟩ }
  have hdisc : ∀ x, ∀ s ∈ (Z x).valid, G.discAt x s = ((Z x).pointAt · s) ''
      (((Z x).plane : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩
        Metric.closedBall (Z x).centre (2 * ρ)) := fun x s hs => (Z x).disc_eq hρ (hb₁ x) hs
  have hpoint : ∀ x, ∀ s ∈ (Z x).valid, (Z x).point s ∈ G.discAt x s := fun x s hs => by
    rw [hdisc x s hs]
    exact ⟨(Z x).centre, ⟨(Z x).centre_mem, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, ∀ x, ∀ q ∈ G.core x, |q.1 0| ≤ H := by
    obtain ⟨H, hH⟩ := ((isCompact_iUnion hcpt).image
      (continuous_abs.comp ((PiLp.continuous_apply 2 _ (0 : Fin (r + 1))).comp
        continuous_fst))).bddAbove
    exact ⟨H, fun x q hq => hH ⟨q, mem_iUnion.2 ⟨x, hq⟩, rfl⟩⟩
  refine ⟨G, ρ, H, hρ, fun x q _ hq => hH x q hq,
    fun x s hs => (Z x).isRound hd hρ (hb₁ x) hs (hdisc x s hs) rfl,
    fun x k s hs a ha => (Z x).isBeside hρ (hb₁ x) hs.1 (hdisc x s hs.1) (hlev x s hs.1)
      fun y hy => hb₃ x k (y, a) ?_ s hs,
    fun x s hs => ⟨hwt₁ x hs, hpoint x s (interior_subset ((Z x).needed_subset hs))⟩⟩
  rw [← closedBall_prod_same]
  refine ⟨hy, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [ha.1, ha.2]

end StableMappingClass.PositiveBoundary
