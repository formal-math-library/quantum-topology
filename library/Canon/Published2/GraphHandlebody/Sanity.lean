import Canon.Published2.GraphHandlebody
import Canon.Lemmas.Links2.GraphHandlebody.Attach
import Canon.Lemmas.Links2.GraphHandlebody.SolidTorus

/-!
# Tests for handlebodies as thickened graphs
-/

noncomputable section

namespace Published2.GraphHandlebody.Sanity

open scoped Manifold ContDiff Topology
open Metric Set Filter

/-! ### The standard 1-handle -/

/-- The standard 1-handle in coordinates. -/
theorem mem_oneHandle_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ oneHandle ↔ |p 0| ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
  simp [oneHandle, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- A point of the first coordinate axis lies in the standard 1-handle if and only if it lies on
the core `[-1, 1]`. -/
theorem single_zero_mem_oneHandle_iff (t : ℝ) :
    EuclideanSpace.single 0 t ∈ oneHandle ↔ |t| ≤ 1 := by
  simp [mem_oneHandle_iff]

/-- The standard 1-handle is round and no cube. -/
theorem notMem_oneHandle : !₂[0, 1, 1] ∉ oneHandle := by
  rw [mem_oneHandle_iff]
  rintro ⟨-, h⟩
  change (1 : ℝ) ^ 2 + 1 ^ 2 ≤ 1 at h
  norm_num at h

/-- The standard 1-handle is compact. -/
theorem isCompact_oneHandle : IsCompact oneHandle := by
  have h0 : oneHandle = {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ 1} ∩
      {p | p 1 ^ 2 + p 2 ^ 2 ≤ 1} := Set.ext fun p => mem_oneHandle_iff
  rw [h0]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · refine isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2) |>.subset ?_
    rintro p ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    have h3 : p 0 ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h4 : p 1 ^ 2 + p 2 ^ 2 ≤ 1 := h2
    nlinarith

/-- The 1-handle without its side wall in coordinates. -/
theorem mem_openTube_iff {p : EuclideanSpace ℝ (Fin 3)} : (p 0 ∈ closedBall 0 1 ∧
    !₂[p 1, p 2] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔
      |p 0| ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 < 1 := by
  rw [mem_closedBall_zero_iff, mem_ball_zero_iff, Real.norm_eq_abs, EuclideanSpace.norm_eq,
    Real.sqrt_lt' one_pos]
  simp [Fin.sum_univ_two]

/-- The core of a 1-handle in coordinates. -/
theorem mem_axis_iff {p : EuclideanSpace ℝ (Fin 3)} : (p 0 ∈ closedBall 0 1 ∧
    !₂[p 1, p 2] = (0 : EuclideanSpace ℝ (Fin 2))) ↔ |p 0| ≤ 1 ∧ p 1 = 0 ∧ p 2 = 0 := by
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  refine and_congr_right fun _ => ⟨fun h => ⟨congrArg (fun z => z 0) h, congrArg (fun z => z 1) h⟩,
    fun h => ?_⟩
  ext i
  fin_cases i <;> simp [h]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {V E : Type*} (G : GraphHandlebody o V E)

/-! ### Topology of a handlebody -/

/-- The open handlebody in coordinates. -/
theorem region_eq : G.region = (⋃ v, G.ball v '' Metric.ball 0 1) ∪
    ⋃ e, G.tube e '' {p | |p 0| ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 < 1} := by
  simp only [region, mem_openTube_iff]

/-- The core of a handlebody in coordinates. -/
theorem core_eq : G.core = range (fun v => G.ball v 0) ∪
    (⋃ e, G.tube e '' {p | |p 0| ≤ 1 ∧ p 1 = 0 ∧ p 2 = 0}) ∪
    {m | ∃ e b, ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      G.ball (G.ends e b) x = G.tube e (EuclideanSpace.single 0 (if b then 1 else -1)) ∧
        m = G.ball (G.ends e b) (s • x)} := by
  simp only [core, mem_axis_iff]

/-- A 0-handle is continuous. -/
theorem continuousOn_ball (v : V) : ContinuousOn (G.ball v) (closedBall 0 1) :=
  fun x hx => (G.isLocalDiffeomorphOn_ball v ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt

/-- A 1-handle is continuous. -/
theorem continuousOn_tube (e : E) : ContinuousOn (G.tube e) oneHandle :=
  fun x hx => (G.isLocalDiffeomorphOn_tube e ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt

/-- A handlebody is compact, because it has finitely many handles. -/
theorem isCompact_body : IsCompact G.body := by
  have := G.finite_vertices
  have := G.finite_edges
  exact (isCompact_iUnion fun v => (isCompact_closedBall _ _).image_of_continuousOn
    (continuousOn_ball G v)).union (isCompact_iUnion fun e =>
      isCompact_oneHandle.image_of_continuousOn (continuousOn_tube G e))

/-- The open handlebody is open: the open discs along which the 1-handles are attached lie in its
interior. -/
theorem isOpen_region [T2Space M] : IsOpen G.region := by
  rw [region_eq, isOpen_iff_mem_nhds]
  rintro m (hm | hm)
  · obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hm
    have h1 := (G.isLocalDiffeomorphOn_ball v).isLocalHomeomorphOn.map_nhds_eq
      (ball_subset_closedBall hx)
    rw [← h1]
    refine mem_of_superset (image_mem_map (isOpen_ball.mem_nhds hx)) ?_
    exact subset_union_of_subset_left (subset_iUnion (fun w => G.ball w '' Metric.ball 0 1) v) _
  · obtain ⟨e, p, ⟨hp0, hp⟩, rfl⟩ := mem_iUnion.1 hm
    have hpH : p ∈ oneHandle := mem_oneHandle_iff.2 ⟨hp0, hp.le⟩
    rcases hp0.lt_or_eq with h0 | h0
    · have h1 := (G.isLocalDiffeomorphOn_tube e).isLocalHomeomorphOn.map_nhds_eq hpH
      rw [← h1]
      have h2 : {q : EuclideanSpace ℝ (Fin 3) | |q 0| < 1 ∧ q 1 ^ 2 + q 2 ^ 2 < 1} ∈ 𝓝 p := by
        have h3 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | |q 0| < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        have h4 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 + q 2 ^ 2 < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        exact (h3.inter h4).mem_nhds ⟨h0, hp⟩
      refine mem_of_superset (image_mem_map h2) ?_
      refine subset_union_of_subset_right (Subset.trans ?_ (subset_iUnion _ e)) _
      exact image_mono fun q hq => ⟨hq.1.le, hq.2⟩
    · obtain ⟨b, hb⟩ : ∃ b : Bool, p 0 = if b then 1 else -1 := by
        rcases eq_or_eq_neg_of_abs_eq h0 with h | h
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by simpa using h⟩
      obtain ⟨x, hx, hxp⟩ := G.tube_end_mem e b p hpH hb
      have h1 := Attach.eventually_mem (I := I) (by cases b <;> simp)
        (G.isLocalDiffeomorphOn_ball (G.ends e b)) (fun y hy z hz h => (G.ball_inj _ _ y hy z hz h).2)
        (G.isLocalDiffeomorphOn_tube e ⟨p, hpH⟩) hb hp hx hxp
        (fun q hq hq' => G.tube_end_mem e b q
          (mem_oneHandle_iff.2 ⟨by rw [hq]; cases b <;> simp, hq'.le⟩) hq) (by
          rintro q hq hq' ⟨y, hy, hyq⟩
          exact hq.ne (G.abs_eq_one_of_tube_eq_ball e _ q (mem_oneHandle_iff.2 ⟨hq.le, hq'.le⟩) y hy
            hyq.symm))
      filter_upwards [h1] with m hm
      exact hm.imp (fun h => mem_iUnion.2 ⟨_, h⟩) fun h => mem_iUnion.2 ⟨_, h⟩

/-- The open handlebody lies in the handlebody. -/
theorem region_subset_body : G.region ⊆ G.body :=
  union_subset_union (iUnion_mono fun _ => image_mono ball_subset_closedBall)
    (iUnion_mono fun _ => image_mono fun _ hp => ⟨hp.1, ball_subset_closedBall hp.2⟩)

/-- The handlebody is the closure of the open handlebody. -/
theorem closure_region [T2Space M] : closure G.region = G.body := by
  refine (closure_minimal (region_subset_body G) (isCompact_body G).isClosed).antisymm ?_
  rw [region_eq]
  refine union_subset (iUnion_subset fun v => ?_) (iUnion_subset fun e => ?_)
  · have h1 : ContinuousOn (G.ball v) (closure (Metric.ball 0 1)) := by
      rw [closure_ball _ one_ne_zero]
      exact continuousOn_ball G v
    rw [← closure_ball _ one_ne_zero]
    exact h1.image_closure.trans (closure_mono (subset_union_of_subset_left
      (subset_iUnion (fun w => G.ball w '' Metric.ball 0 1) v) _))
  · rintro _ ⟨p, hp, rfl⟩
    -- shrink the disc factor of the handle
    have h1 : Tendsto (fun s : ℝ => G.tube e !₂[p 0, s * p 1, s * p 2]) (𝓝[<] 1)
        (𝓝 (G.tube e p)) := by
      have h2 : Continuous fun s : ℝ => (!₂[p 0, s * p 1, s * p 2] : EuclideanSpace ℝ (Fin 3)) := by
        fun_prop
      have h3 : !₂[p 0, 1 * p 1, 1 * p 2] = p := by
        ext i
        fin_cases i <;> simp
      have h4 := (G.isLocalDiffeomorphOn_tube e ⟨p, hp⟩).contMDiffAt.continuousAt.tendsto
      refine h4.comp ((h2.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans ?_)
      rw [h3]
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    refine Or.inr (mem_iUnion.2 ⟨e, !₂[p 0, s * p 1, s * p 2],
      ⟨(mem_oneHandle_iff.1 hp).1, ?_⟩, rfl⟩)
    have h5 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have h6 : (s * p 1) ^ 2 + (s * p 2) ^ 2 = s ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by ring
    change (s * p 1) ^ 2 + (s * p 2) ^ 2 < 1
    rw [h6]
    nlinarith [(mem_oneHandle_iff.1 hp).2, sq_nonneg s]

/-- The core graph lies inside the open handlebody. -/
theorem core_subset_region : G.core ⊆ G.region := by
  rw [core_eq, region_eq]
  rintro m ((⟨v, rfl⟩ | hm) | ⟨e, b, x, hx, s, hs, h, rfl⟩)
  · exact Or.inl (mem_iUnion.2 ⟨v, 0, by simp, rfl⟩)
  · obtain ⟨e, p, ⟨h0, h1, h2⟩, rfl⟩ := mem_iUnion.1 hm
    exact Or.inr (mem_iUnion.2 ⟨e, p, ⟨h0, by simp [h1, h2]⟩, rfl⟩)
  · rcases hs.2.lt_or_eq with hs1 | rfl
    · refine Or.inl (mem_iUnion.2 ⟨_, s • x, ?_, rfl⟩)
      rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hx, Real.norm_of_nonneg hs.1]
      simpa using hs1
    · rw [one_smul, h]
      exact Or.inr (mem_iUnion.2 ⟨e, _, by cases b <;> simp, rfl⟩)

/-- The vertices at the ends of an edge are determined by the handles. -/
theorem ends_eq {e : E} {b : Bool} {v : V} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closedBall 0 1)
    (h : G.ball v x = G.tube e (EuclideanSpace.single 0 (if b then 1 else -1))) :
    G.ends e b = v := by
  obtain ⟨y, hy, hyx⟩ := G.tube_end_mem e b (EuclideanSpace.single 0 (if b then 1 else -1))
    (by cases b <;> simp [mem_oneHandle_iff]) (by simp)
  exact (G.ball_inj _ _ y (sphere_subset_closedBall hy) x hx (hyx.trans h.symm)).1

/-! ### Examples in space -/

/-- The unit ball in `ℝ³` is a handlebody with one 0-handle and no 1-handle. -/
def unitBall : GraphHandlebody (Manifold.Orientation.euclidean 3) Unit Empty where
  ends := Empty.elim
  ball _ := id
  tube := Empty.elim
  finite_vertices := inferInstance
  finite_edges := inferInstance
  isLocalDiffeomorphOn_ball _ _ := Diffeomorph.isLocalDiffeomorph (Diffeomorph.refl _ _ _) _
  preservesAt_ball _ x _ := Manifold.Orientation.preservesAt_id _ x
  ball_inj _ _ _ _ _ _ h := ⟨rfl, h⟩
  isLocalDiffeomorphOn_tube := Empty.rec
  preservesAt_tube := Empty.rec
  tube_inj := Empty.rec
  tube_end_mem := Empty.rec
  abs_eq_one_of_tube_eq_ball := Empty.rec

/-- The open handlebody of the unit ball is the open unit ball. -/
theorem region_unitBall : unitBall.region = Metric.ball 0 1 := by
  simp [region, unitBall, iUnion_const]

/-- The core of the unit ball is its centre. -/
theorem core_unitBall : unitBall.core = {0} := by
  simp [core, unitBall]

open SolidTorusModel in
/-- A solid torus in `ℝ³`: a 0-handle and a 1-handle attached to it at both ends, along the circle
of radius 2 in the horizontal plane. -/
def solidTorus : GraphHandlebody (Manifold.Orientation.euclidean 3) Unit Unit where
  ends _ _ := ()
  ball _ := bend
  tube _ := bend ∘ stretch
  finite_vertices := inferInstance
  finite_edges := inferInstance
  isLocalDiffeomorphOn_ball _ x :=
    isLocalDiffeomorphAt_bend (coord_lt_two (mem_closedBall_zero_iff.1 x.2))
  preservesAt_ball _ x hx := preservesAt_bend (coord_lt_two (by simpa using hx))
  ball_inj _ _ x hx y hy h := ⟨rfl, bend_injOn (by simpa using hx) (by simpa using hy) h⟩
  isLocalDiffeomorphOn_tube _ p :=
    isLocalDiffeomorphAt_bend_stretch ((mem_oneHandle_iff.1 p.2).2.trans_lt (by norm_num))
  preservesAt_tube _ p hp :=
    preservesAt_bend_stretch ((mem_oneHandle_iff.1 hp).2.trans_lt (by norm_num))
  tube_inj _ _ p hp q hq h := by
    rw [mem_oneHandle_iff] at hp hq
    exact ⟨rfl, bend_stretch_injOn hp.1 hp.2 hq.1 hq.2 h⟩
  tube_end_mem _ b p hp h := by
    obtain ⟨x, hx, hxp⟩ := bend_stretch_end (mem_oneHandle_iff.1 hp).2 (by cases b <;> simp_all)
    exact ⟨x, by simpa using hx, hxp⟩
  abs_eq_one_of_tube_eq_ball _ _ p hp x hx h := by
    rw [mem_oneHandle_iff] at hp
    exact abs_eq_one_of_bend_stretch_eq hp.1 hp.2 (by simpa using hx) h

open SolidTorusModel Real in
/-- The core of the solid torus is the circle of radius 2 around the vertical axis. -/
theorem core_solidTorus : solidTorus.core = {m | m 0 ^ 2 + m 1 ^ 2 = 4 ∧ m 2 = 0} := by
  have hcircle : ∀ t : ℝ, bend !₂[t, 0, 0] ∈
      {m : EuclideanSpace ℝ (Fin 3) | m 0 ^ 2 + m 1 ^ 2 = 4 ∧ m 2 = 0} := fun t => by
    have h := sin_sq_add_cos_sq t
    refine ⟨?_, rfl⟩
    change ((2 - 0) * cos t) ^ 2 + ((2 - 0) * sin t) ^ 2 = 4
    linear_combination 4 * h
  have haxis : ∀ p : EuclideanSpace ℝ (Fin 3), p 1 = 0 → p 2 = 0 → p = !₂[p 0, 0, 0] := by
    intro p h1 h2
    ext i
    fin_cases i <;> simp [h1, h2]
  have htube : ∀ t : ℝ, stretch !₂[t, 0, 0] = !₂[π + t * (π - 1), 0, 0] := fun t => by
    simp [stretch]
  have hnorm : ∀ t : ℝ, ‖(!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = |t| := fun t => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_sq_eq_abs]
  -- the points where the core of the 1-handle meets the sphere
  have hend : ∀ b : Bool, bend !₂[if b then -1 else 1, 0, 0] =
      bend (stretch (EuclideanSpace.single 0 (if b then 1 else -1))) := by
    intro b
    rw [haxis (EuclideanSpace.single 0 (if b then 1 else -1)) (by simp) (by simp), htube]
    cases b
    · simp
    · have h := bend_sub_two_pi 1 0 0
      simp only [PiLp.single_apply, if_true]
      rw [← h, show π + 1 * (π - 1) = 2 * π - 1 by ring]
  have hπ := pi_gt_three
  rw [core_eq]
  ext m
  constructor
  · rintro ((⟨v, rfl⟩ | hm) | ⟨e, b, x, hx, s, -, h, rfl⟩)
    · change bend 0 ∈ _
      rw [haxis 0 rfl rfl]
      exact hcircle _
    · obtain ⟨e, p, ⟨h0, h1, h2⟩, rfl⟩ := mem_iUnion.1 hm
      change bend (stretch p) ∈ _
      rw [haxis p h1 h2, htube]
      exact hcircle _
    · have h1 : x = !₂[if b then -1 else 1, 0, 0] := by
        refine bend_injOn (by simpa using hx.le) ?_ ?_
        · rw [hnorm]
          cases b <;> simp
        · rw [hend]
          exact h
      change bend (s • x) ∈ _
      rw [haxis (s • x) (by simp [h1]) (by simp [h1])]
      exact hcircle _
  · rintro ⟨h1, h2⟩
    -- the angle of the point
    obtain ⟨t, ht, hm⟩ : ∃ t ∈ Ioc (-π) π, m = bend !₂[t, 0, 0] := by
      have h3 : ‖(⟨m 0, m 1⟩ : ℂ)‖ = 2 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      have h4 := Complex.norm_mul_cos_arg ⟨m 0, m 1⟩
      have h5 := Complex.norm_mul_sin_arg ⟨m 0, m 1⟩
      rw [h3] at h4 h5
      refine ⟨_, Complex.arg_mem_Ioc ⟨m 0, m 1⟩, ?_⟩
      ext i
      fin_cases i
      · simpa [bend] using h4.symm
      · simpa [bend] using h5.symm
      · simpa [bend] using h2
    have hπ1 : π - 1 ≠ 0 := by linarith
    rcases le_or_gt |t| 1 with h3 | h3
    · -- the point lies in the 0-handle
      refine Or.inr ⟨(), decide (t < 0), !₂[if t < 0 then -1 else 1, 0, 0], ?_, |t|,
        ⟨abs_nonneg t, h3⟩, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, hnorm]
        split_ifs <;> simp
      · have h4 := hend (decide (t < 0))
        simp only [decide_eq_true_eq] at h4 ⊢
        exact h4
      · rw [hm]
        change _ = bend (|t| • !₂[if t < 0 then -1 else 1, 0, 0])
        congr 1
        ext i
        fin_cases i
        · by_cases h4 : t < 0
          · simp [h4, abs_of_neg h4]
          · simp [h4, abs_of_nonneg (not_lt.1 h4)]
        · simp
        · simp
    · -- the point lies in the 1-handle
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨(), ?_⟩))
      rcases lt_abs.1 h3 with h4 | h4
      · refine ⟨!₂[(t - π) / (π - 1), 0, 0], ⟨?_, rfl, rfl⟩, ?_⟩
        · change |(t - π) / (π - 1)| ≤ 1
          rw [abs_div, abs_of_pos (show 0 < π - 1 by linarith), div_le_one (by linarith), abs_le]
          constructor <;> linarith [ht.1, ht.2]
        · change bend (stretch _) = m
          rw [htube, div_mul_cancel₀ _ hπ1, hm, add_sub_cancel]
      · refine ⟨!₂[(t + π) / (π - 1), 0, 0], ⟨?_, rfl, rfl⟩, ?_⟩
        · change |(t + π) / (π - 1)| ≤ 1
          rw [abs_div, abs_of_pos (show 0 < π - 1 by linarith), div_le_one (by linarith), abs_le]
          constructor <;> linarith [ht.1, ht.2]
        · change bend (stretch _) = m
          rw [htube, div_mul_cancel₀ _ hπ1, hm, show π + (t + π) = 2 * π - -t by ring,
            bend_sub_two_pi, neg_neg]

open SolidTorusModel in
/-- The vertical axis passes through the hole of the solid torus. -/
theorem disjoint_axis_body_solidTorus :
    Disjoint {m : EuclideanSpace ℝ (Fin 3) | m 0 = 0 ∧ m 1 = 0} solidTorus.body := by
  have h : ∀ x : EuclideanSpace ℝ (Fin 3), x 1 < 2 → ¬ (bend x 0 = 0 ∧ bend x 1 = 0) := by
    rintro x hx ⟨h0, h1⟩
    have h2 : (2 - x 1) * Real.cos (x 0) = 0 := h0
    have h3 : (2 - x 1) * Real.sin (x 0) = 0 := h1
    have h4 : 2 - x 1 ≠ 0 := by linarith
    have h5 := Real.sin_sq_add_cos_sq (x 0)
    rw [(mul_eq_zero.1 h2).resolve_left h4, (mul_eq_zero.1 h3).resolve_left h4] at h5
    norm_num at h5
  rw [Set.disjoint_left]
  rintro m hm (hm' | hm')
  · obtain ⟨_, x, hx, rfl⟩ := mem_iUnion.1 hm'
    exact h x (coord_lt_two (mem_closedBall_zero_iff.1 hx)) hm
  · obtain ⟨_, p, hp, rfl⟩ := mem_iUnion.1 hm'
    refine h (stretch p) ?_ hm
    change p 1 / 2 < 2
    nlinarith [(mem_oneHandle_iff.1 hp).2, sq_nonneg (p 2), sq_nonneg (p 1 - 2)]

/-! ### What is not a handlebody -/

/-- Space itself is not a handlebody, because a handlebody is compact. -/
theorem body_ne_univ (G : GraphHandlebody (Manifold.Orientation.euclidean 3) V E) :
    G.body ≠ univ := by
  intro h
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) (h ▸ isCompact_body G)

/-- A map that preserves one orientation is no handle for the opposite one: no two handlebodies for
opposite orientations of a manifold share a 0-handle. -/
theorem ball_ne_ball_neg {V' E' : Type*} (G : GraphHandlebody o V E) (G' : GraphHandlebody (-o) V' E')
    (v : V) (v' : V') : G.ball v ≠ G'.ball v' := by
  intro h
  have h1 := G.preservesAt_ball v 0 (by simp)
  rw [h] at h1
  exact h1.not_neg (G'.preservesAt_ball v' 0 (by simp))

end Published2.GraphHandlebody.Sanity

end
