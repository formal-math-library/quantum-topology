import Canon.AlgebraicTopology.HQFT.LatticeState
import Mathlib.Topology.Instances.AddCircle.Defs

open Set Metric Topology
open Manifold Topology.CWComplex Filter HQFT
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.HQFT.LatticeState

instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

/-- The circle `ℝ/ℤ`, written additively and of total length one. -/
abbrev Circ : Type :=
  AddCircle (1 : ℝ)

/-- Picks out of each class modulo `ℤ` its member lying in `[0, 1)`. -/
def lift (p : Circ) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)

lemma lift_mem (p : Circ) :
    lift p ∈ Ico (0 : ℝ) 1 :=
  ⟨(AddCircle.equivIco (1 : ℝ) 0 p).2.1,
    (AddCircle.equivIco (1 : ℝ) 0 p).2.2.trans_eq (zero_add 1)⟩

lemma coe_lift (p : Circ) :
    ((lift p : ℝ) : Circ) = p :=
  AddCircle.coe_equivIco

lemma lift_coe {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : lift t = t := by
  refine AddCircle.equivIco_coe_of_mem ?_
  simpa only [zero_add] using ht

lemma lift_pos {p : Circ}
    (hp : p ≠ 0) : 0 < lift p := by
  rcases (lift_mem p).1.lt_or_eq with h | h
  · exact h
  · have hzero : p = 0 := by
      calc p = ((lift p : ℝ) : Circ) := (coe_lift p).symm
        _ = ((0 : ℝ) : Circ) := by rw [← h]
        _ = 0 := by simp
    exact absurd hzero hp

lemma continuousAt_lift {p : Circ}
    (hp : p ≠ 0) : ContinuousAt lift p := by
  have hp' : p ≠ ((0 : ℝ) : Circ) := by simpa using hp
  have hequiv := AddCircle.continuousAt_equivIco (1 : ℝ) 0 hp'
  exact continuous_subtype_val.continuousAt.comp hequiv

lemma coe_ne_zero {s : ℝ}
    (h01 : s ∈ Ioo (0 : ℝ) 1) : (s : Circ) ≠ 0 := fun hz ↦
  h01.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨h01.1.le, h01.2⟩).1 hz)

/-- A loop based at `c`: the interval `[-1, 1]` is wrapped once around `ℝ/ℤ` by
`t ↦ (t + 1)/2 + c`. Both endpoints go to `c`, and the interior is carried bijectively onto
all the other points. -/
def arc (c : Circ) : PartialEquiv ℝ Circ where
  toFun := fun t ↦ (((t + 1) / 2 : ℝ) : Circ) + c
  invFun := fun p ↦ 2 * lift (p - c) - 1
  source := Ioo (-1) 1
  target := {c}ᶜ
  map_source' t ht := by
    have hmid : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2]
    show (((t + 1) / 2 : ℝ) : Circ) + c ≠ c
    exact fun he ↦ coe_ne_zero hmid (add_eq_right.1 he)
  map_target' p hp := by
    have hlow : 0 < lift (p - c) := lift_pos (sub_ne_zero.2 (show p ≠ c from hp))
    have hupp : lift (p - c) < 1 := (lift_mem (p - c)).2
    refine ⟨?_, ?_⟩ <;> linarith
  left_inv' t ht := by
    have hmid : (t + 1) / 2 ∈ Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2]
    calc 2 * lift ((((t + 1) / 2 : ℝ) : Circ) + c - c) - 1
        = 2 * ((t + 1) / 2) - 1 := by rw [add_sub_cancel_right, lift_coe hmid]
      _ = t := by ring
  right_inv' p _ := by
    have hmid : (2 * lift (p - c) - 1 + 1) / 2 = lift (p - c) := by ring
    calc (((2 * lift (p - c) - 1 + 1) / 2 : ℝ) : Circ) + c
        = ((lift (p - c) : ℝ) : Circ) + c := by rw [hmid]
      _ = p - c + c := by rw [coe_lift]
      _ = p := sub_add_cancel p c

lemma arc_apply (c : Circ) (t : ℝ) :
    arc c t = (((t + 1) / 2 : ℝ) : Circ) + c :=
  rfl

lemma arc_symm_apply (c p : Circ) :
    (arc c).symm p = 2 * lift (p - c) - 1 :=
  rfl

lemma arc_neg_one (c : Circ) :
    arc c (-1) = c := by
  have hstart : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
  rw [arc_apply, hstart]
  simp

lemma arc_one (c : Circ) :
    arc c 1 = c := by
  have hend : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [arc_apply, hend, AddCircle.coe_period, zero_add]

lemma continuous_arc (c : Circ) :
    Continuous (arc c) := by
  have hscale : Continuous (fun t : ℝ ↦ (t + 1) / 2) := by fun_prop
  have hwrap := (AddCircle.continuous_mk' (1 : ℝ)).comp hscale
  exact hwrap.add continuous_const

lemma continuousOn_arc_symm (c : Circ) :
    ContinuousOn (arc c).symm {c}ᶜ := by
  intro p hp
  have hcut : ContinuousAt lift (p - c) :=
    continuousAt_lift (sub_ne_zero.2 (show p ≠ c from hp))
  have hcomp := hcut.tendsto.comp ((continuous_sub_right c).tendsto p)
  have hshift : ContinuousAt (fun q : Circ ↦ lift (q - c)) p := hcomp
  have hform : ContinuousAt (fun q : Circ ↦ 2 * lift (q - c) - 1) p :=
    (continuousAt_const.mul hshift).sub continuousAt_const
  exact hform.continuousWithinAt

lemma arc_mem_iff {θ : Circ} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : arc θ t = θ ↔ t = -1 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨hl, hr⟩ := not_or.1 hne
    have hin : t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne (fun e ↦ hl e.symm), ht.2.lt_of_ne hr⟩
    have hout : arc θ t ≠ θ := (arc θ).map_source hin
    exact hout h
  · rintro (h | h)
    · rw [h, arc_neg_one]
    · rw [h, arc_one]

lemma image_arc_Ioo (c : Circ) :
    arc c '' Ioo (-1) 1 = {c}ᶜ := by
  exact PartialEquiv.image_source_eq_target (arc c)

lemma image_arc_Icc (c : Circ) :
    arc c '' Icc (-1) 1 = univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hp : p = c
  · exact ⟨-1, left_mem_Icc.2 (by norm_num), (arc_neg_one c).trans hp.symm⟩
  · have hin : p ∈ (arc c).target := hp
    have hpre : (arc c).symm p ∈ Ioo (-1 : ℝ) 1 := (arc c).map_target hin
    exact ⟨_, Ioo_subset_Icc_self hpre, (arc c).right_inv hin⟩

lemma mem_ball_one {v : Fin 1 → ℝ} :
    v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Ioo (-1 : ℝ) 1 := by
  have hnorm : ‖v‖ < 1 ↔ ∀ i, ‖v i‖ < 1 := pi_norm_lt_iff one_pos
  rw [mem_ball_zero_iff, hnorm, Fin.forall_fin_one, Real.norm_eq_abs]
  exact abs_lt

lemma mem_closedBall_one {v : Fin 1 → ℝ} : v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔
    v 0 ∈ Icc (-1 : ℝ) 1 := by
  have hnorm : ‖v‖ ≤ 1 ↔ ∀ i, ‖v i‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one
  rw [mem_closedBall_zero_iff, hnorm, Fin.forall_fin_one, Real.norm_eq_abs]
  exact abs_le

lemma mem_sphere_iff' {k : ℕ} {v : Fin k → ℝ} : v ∈ sphere (0 : Fin k → ℝ) 1 ↔
    v ∈ closedBall (0 : Fin k → ℝ) 1 ∧
      v ∉ ball (0 : Fin k → ℝ) 1 := by
  have hout : v ∉ ball (0 : Fin k → ℝ) 1 ↔ 1 ≤ ‖v‖ := by
    rw [mem_ball_zero_iff, not_lt]
  rw [hout, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  exact le_antisymm_iff

lemma mem_sphere_one {v : Fin 1 → ℝ} : v ∈ sphere (0 : Fin 1 → ℝ) 1 ↔
    v 0 = -1 ∨ v 0 = 1 := by
  constructor
  · intro hv
    obtain ⟨hc, hb⟩ := mem_sphere_iff'.1 hv
    have hI := mem_closedBall_one.1 hc
    by_contra hne
    obtain ⟨hl, hr⟩ := not_or.1 hne
    exact hb (mem_ball_one.2 ⟨hI.1.lt_of_ne (fun e ↦ hl e.symm), hI.2.lt_of_ne hr⟩)
  · intro hv
    refine mem_sphere_iff'.2 ⟨mem_closedBall_one.2 ?_, fun hb ↦ ?_⟩
    · rcases hv with h | h <;> exact ⟨by linarith, by linarith⟩
    · have hI := mem_ball_one.1 hb
      rcases hv with h | h
      · exact hI.1.ne' h
      · exact hI.2.ne h

lemma sphere_zero_eq :
    sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hz : v = 0 := Subsingleton.elim v 0
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

/-- Picks out of each class modulo `ℤ` its member lying in `[b, b + 1)`. -/
def L (b : ℝ) (p : Circ) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) b p : ℝ)

lemma L_mem (b : ℝ) (p : Circ) :
    L b p ∈ Ico b (b + 1) :=
  (AddCircle.equivIco (1 : ℝ) b p).property

lemma coe_L (b : ℝ) (p : Circ) :
    ((L b p : ℝ) : Circ) = p :=
  AddCircle.coe_equivIco

lemma L_coe {b t : ℝ}
    (ht : t ∈ Ico b (b + 1)) : L b t = t :=
  AddCircle.equivIco_coe_of_mem ht

lemma L_coe_eq (b t : ℝ) :
    L b t = toIcoMod one_pos b t := by
  simp [QuotientAddGroup.equivIcoMod_coe, AddCircle.equivIco, L]

lemma L_ne {b : ℝ} {p : Circ}
    (hp : p ≠ b) : L b p ≠ b := by
  intro h
  apply hp
  calc p = ((L b p : ℝ) : Circ) := (coe_L b p).symm
    _ = ((b : ℝ) : Circ) := by rw [h]

lemma continuousAt_L {b : ℝ} {p : Circ}
    (hp : p ≠ b) : ContinuousAt (L b) p := by
  have hequiv := AddCircle.continuousAt_equivIco (1 : ℝ) b hp
  exact continuous_subtype_val.continuousAt.comp hequiv

lemma coe_ne_of_mem {b t : ℝ}
    (ht : t ∈ Ioo b (b + 1)) : (t : Circ) ≠ b := by
  intro h
  have hb : b ∈ Ico b (b + 1) := left_mem_Ico.2 (lt_add_one b)
  exact ht.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self ht) hb).1 h)

/-- A real number representing the antipode of `p ∈ ℝ/ℤ`. The preferred chart at `p` cuts the
circle open there. -/
def base (p : Circ) : ℝ :=
  L 0 p + 1 / 2

lemma ne_base (p : Circ) :
    p ≠ ((base p : ℝ) : Circ) := by
  intro h
  have hsum : p + ((1 / 2 : ℝ) : Circ) = p := by
    calc p + ((1 / 2 : ℝ) : Circ)
        = ((L 0 p : ℝ) : Circ) + ((1 / 2 : ℝ) : Circ) := by rw [coe_L]
      _ = ((base p : ℝ) : Circ) := by rw [← AddCircle.coe_add, base]
      _ = p := h.symm
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact coe_ne_zero hhalf (add_eq_left.1 hsum)

lemma L_coe_eq' (b t : ℝ) :
    L b t = t - toIcoDiv one_pos b t :=
  (L_coe_eq b t).trans (by rw [← self_sub_toIcoDiv_zsmul, zsmul_one])

/-- The coordinate on the circle with `b` removed: each point goes to its representative in
`(b, b + 1)`, and one returns by reducing modulo `ℤ`. -/
def cchart (b : ℝ) :
    OpenPartialHomeomorph Circ (EuclideanSpace ℝ (Fin 1)) where
  toFun := fun p ↦ WithLp.toLp 2 (fun _ ↦ L b p)
  invFun := fun v ↦ ((v 0 : ℝ) : Circ)
  source := {p | p ≠ b}
  target := {v | v 0 ∈ Ioo b (b + 1)}
  map_source' p hp := by
    obtain ⟨hlo, hhi⟩ := L_mem b p
    exact ⟨hlo.lt_of_ne (L_ne hp).symm, hhi⟩
  map_target' _ hv := coe_ne_of_mem hv
  left_inv' p _ := coe_L b p
  right_inv' v hv := by
    have hv' : v 0 ∈ Ioo b (b + 1) := hv
    have hI : v 0 ∈ Ico b (b + 1) := ⟨hv'.1.le, hv'.2⟩
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact L_coe hI
  open_source := isOpen_ne
  open_target := by
    have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
      PiLp.continuous_apply 2 _ 0
    exact isOpen_Ioo.preimage hcoord
  continuousOn_toFun p hp := by
    have hp' : p ≠ ((b : ℝ) : Circ) := hp
    have hL : ContinuousAt (fun q : Circ ↦ fun _ : Fin 1 ↦ L b q) p :=
      continuousAt_pi.2 fun _ ↦ continuousAt_L hp'
    exact ((PiLp.continuous_toLp 2 _).continuousAt.comp hL).continuousWithinAt
  continuousOn_invFun := by
    have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
      PiLp.continuous_apply 2 _ 0
    exact ((AddCircle.continuous_mk' 1).comp hcoord).continuousOn

instance circCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ where
  atlas := Set.range cchart
  chartAt := fun q ↦ cchart (base q)
  mem_chart_source q := ne_base q
  chart_mem_atlas q := ⟨base q, rfl⟩

/-- Passing from one chart of the circle to another is, locally on the overlap, adding a
constant. -/
lemma ctrans_eventuallyEq (b b' : ℝ)
    {v : EuclideanSpace ℝ (Fin 1)} (hne : ((v 0 : ℝ) : Circ) ≠ b') :
    ∃ d, (fun z ↦ cchart b' ((cchart b).symm z))
      =ᶠ[𝓝 v] fun z ↦ z + d := by
  have hcoord : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (𝓝 v) (𝓝 (v 0)) :=
    Continuous.tendsto (PiLp.continuous_apply 2 _ 0) v
  have hloc := eventuallyEq_toIcoDiv_nhds one_pos b'
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.2 hne)
  have hpull := hloc.comp_tendsto hcoord
  refine ⟨WithLp.toLp 2 (fun _ ↦ -(toIcoDiv one_pos b' (v 0) : ℝ)), ?_⟩
  filter_upwards [hpull] with z hz
  have hz' : toIcoDiv one_pos b' (z 0) = toIcoDiv one_pos b' (v 0) := hz
  have key : L b' ((z 0 : ℝ) : Circ) = z 0 + -(toIcoDiv one_pos b' (v 0) : ℝ) := by
    rw [L_coe_eq', hz', sub_eq_add_neg]
  ext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  exact key

instance circManifold :
    IsManifold (𝓡 1) ∞ Circ := by
  apply isManifold_of_contDiffOn
  intro e e' he he' v hvs
  obtain ⟨b, rfl⟩ := he
  obtain ⟨b', rfl⟩ := he'
  rw [OpenPartialHomeomorph.trans_source] at hvs
  obtain ⟨d, hd⟩ := ctrans_eventuallyEq b b' (v := v) hvs.1.2
  have htr : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z + d) v :=
    contDiffAt_id.add contDiffAt_const
  exact (htr.congr_of_eventuallyEq hd).contDiffWithinAt

/-- The circle with its usual orientation: every chart carries the sign `+1`, which is coherent
because the transition maps are translations. -/
def circOrientation :
    HQFT.ManifoldOrientation (𝓡 1) Circ where
  sign := fun _ ↦ 1
  eventually_coherent p := by
    refine Eventually.of_forall ?_
    intro q
    have hq : ((L (base p) q : ℝ) : Circ) ≠ ((base q : ℝ) : Circ) :=
      fun h ↦ ne_base q ((coe_L (base p) q).symm.trans h)
    obtain ⟨d, hd⟩ :=
      ctrans_eventuallyEq (base p) (base q) (v := extChartAt (𝓡 1) p q) hq
    have hder : fderiv ℝ (fun z ↦ cchart (base q) ((cchart (base p)).symm z))
        (extChartAt (𝓡 1) p q) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      hd.fderiv_eq.trans (by rw [fderiv_add_const, fderiv_fun_id])
    have hchange : tangentCoordChange (𝓡 1) p q q =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      exact hder
    rw [hchange]
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

lemma isPreconnected_univ_circ :
    IsPreconnected (univ : Set Circ) := by
  have himg : IsPreconnected (arc 0 '' Icc (-1) 1) :=
    isPreconnected_Icc.image _ (continuous_arc 0).continuousOn
  rwa [image_arc_Icc] at himg

/-- The circle regarded as an X-manifold over `(ℝ/ℤ, 0)`, with the identity as characteristic
map and `0` as sole base point. -/
def circleX :
    HQFT.XManifold.{0} Circ 0 1 where
  M := Circ
  orientation := circOrientation
  basepoints := {0}
  existsUnique_basepoint p := by
    have hconn : (0 : Circ) ∈ connectedComponent p :=
      isPreconnected_univ_circ.subset_connectedComponent (mem_univ p) (mem_univ 0)
    exact ⟨0, ⟨rfl, hconn⟩, fun _ hq ↦ hq.1⟩
  charMap := ContinuousMap.id Circ
  charMap_basepoint := fun _ hq ↦ hq

/-- The 0-cell of the circle, sitting at the point `0`. -/
def d0 :
    PartialEquiv (Fin 0 → ℝ) Circ where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ 0
  source := ball 0 1
  target := {0}
  map_source' := fun _ _ ↦ rfl
  map_target' := fun _ _ ↦ mem_ball_self one_pos
  left_inv' := fun _ _ ↦ Subsingleton.elim _ _
  right_inv' := fun _ hp ↦ (mem_singleton_iff.1 hp).symm

/-- The 1-cell of the circle, whose interior fills the complement of the vertex `0`. -/
def d1 :
    PartialEquiv (Fin 1 → ℝ) Circ where
  toFun := fun v ↦ arc 0 (v 0)
  invFun := fun p _ ↦ (arc 0).symm p
  source := ball 0 1
  target := {0}ᶜ
  map_source' := fun _ hv ↦ (arc 0).map_source (mem_ball_one.1 hv)
  map_target' := fun _ hp ↦ mem_ball_one.2 ((arc 0).map_target hp)
  left_inv' v hv := by
    have hv0 : v 0 ∈ (arc 0).source := mem_ball_one.1 hv
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact (arc 0).left_inv hv0
  right_inv' := fun _ hp ↦ (arc 0).right_inv hp

/-- Labels for the cells of the circle, dimension by dimension: one vertex, one edge, and
nothing higher. -/
def CCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- Assigns to every cell label of the circle its characteristic map. -/
def CMap :
    (k : ℕ) → CCell k → PartialEquiv (Fin k → ℝ) Circ
  | 0, _ => d0
  | 1, _ => d1
  | _ + 2, c => Empty.elim c

lemma d0_closedBall :
    d0 '' closedBall 0 1 = {0} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
  rintro _ ⟨v, -, rfl⟩
  exact mem_singleton_iff.2 rfl

lemma d1_sphere :
    d1 '' sphere 0 1 = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
    ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), arc_neg_one 0⟩)
  rintro _ ⟨v, hv, rfl⟩
  have hI : v 0 ∈ Icc (-1 : ℝ) 1 :=
    mem_closedBall_one.1 (sphere_subset_closedBall hv)
  have hz : arc 0 (v 0) = 0 := (arc_mem_iff (θ := 0) hI).2 (mem_sphere_one.1 hv)
  exact hz

lemma d1_closedBall :
    d1 '' closedBall 0 1 = univ := by
  apply Set.eq_univ_of_forall
  intro p
  have hp : p ∈ arc 0 '' Icc (-1) 1 := by
    simp only [image_arc_Icc, mem_univ]
  obtain ⟨t, ht, htp⟩ := hp
  exact ⟨fun _ ↦ t, mem_closedBall_one.2 ht, htp⟩

/-- The finite CW structure of the circle, with `0` as its only vertex and a single edge. -/
instance cwC :
    CWComplex (univ : Set Circ) :=
  CWComplex.mkFinite univ CCell CMap
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun
      | 0 => inferInstanceAs (Finite Unit)
      | 1 => inferInstanceAs (Finite Unit)
      | _ + 2 => inferInstanceAs (Finite Empty))
    (fun
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, c => Empty.elim c)
    (fun
      | 0, _ => continuousOn_const
      | 1, _ => (Continuous.comp (continuous_arc 0) (continuous_apply 0)).continuousOn
      | _ + 2, c => Empty.elim c)
    (fun
      | 0, _ => continuousOn_const
      | 1, _ => continuousOn_pi.mpr (fun _ ↦ continuousOn_arc_symm 0)
      | _ + 2, c => Empty.elim c)
    (by
      intro a _ b _ hab
      match a, b with
      | ⟨0, ()⟩, ⟨0, ()⟩ => exact False.elim (hab rfl)
      | ⟨1, ()⟩, ⟨1, ()⟩ => exact False.elim (hab rfl)
      | ⟨0, ()⟩, ⟨1, ()⟩ =>
        refine Set.disjoint_left.mpr ?_
        intro p hvert hedge
        have hp0 : p ∈ d0.target :=
          d0.image_source_eq_target.subset (show p ∈ d0 '' d0.source from hvert)
        have hp1 : p ∈ d1.target :=
          d1.image_source_eq_target.subset (show p ∈ d1 '' d1.source from hedge)
        exact hp1 hp0
      | ⟨1, ()⟩, ⟨0, ()⟩ =>
        refine Set.disjoint_left.mpr ?_
        intro p hedge hvert
        have hp0 : p ∈ d0.target :=
          d0.image_source_eq_target.subset (show p ∈ d0 '' d0.source from hvert)
        have hp1 : p ∈ d1.target :=
          d1.image_source_eq_target.subset (show p ∈ d1 '' d1.source from hedge)
        exact hp1 hp0
      | ⟨_ + 2, c⟩, _ => exact Empty.elim c
      | _, ⟨_ + 2, c⟩ => exact Empty.elim c)
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]
        exact mapsTo_empty _ _
      | 1, _ => fun v hv ↦ by
        have hz : d1 v ∈ ({0} : Set Circ) := d1_sphere.subset (mem_image_of_mem _ hv)
        exact mem_iUnion₂.mpr ⟨0, one_pos, mem_iUnion.mpr ⟨(), by
          have hvert : d1 v ∈ d0 '' closedBall 0 1 := d0_closedBall.symm.subset hz
          exact hvert⟩⟩
      | _ + 2, c => Empty.elim c)
    (eq_univ_of_forall fun p ↦ mem_iUnion₂.mpr ⟨1, (), by
      have hedge : p ∈ d1 '' closedBall 0 1 := d1_closedBall.symm.subset (mem_univ p)
      exact hedge⟩)

instance cwCircleX :
    CWComplex (univ : Set circleX.M) :=
  cwC

lemma vertices_circleX :
    vertices (univ : Set circleX.M) = {(0 : Circ)} := by
  ext x
  simp only [vertices, mem_iUnion]
  constructor
  · rintro ⟨c, hc⟩
    have hx : x ∈ d0 '' closedBall 0 1 := hc
    rw [d0_closedBall] at hx
    exact hx
  · intro hx
    have hx' : x ∈ d0 '' closedBall 0 1 := by
      rw [d0_closedBall]
      exact hx
    exact ⟨(() : CCell 0), hx'⟩

/-- Under the identity map, each vertex of the circle goes to the base point `0`. -/
lemma id_vertex (w : vertices (univ : Set circleX.M)) :
    circleX.charMap w = (0 : Circ) := by
  obtain ⟨p, hp⟩ := w
  rw [vertices_circleX] at hp
  exact hp

/-- For an oriented edge `η` of the circle, the holonomy `g_η` of the identity map along `η`. -/
def circHol (η : OrientedEdge (univ : Set circleX.M)) :
    (FundamentalGroup Circ 0)ᵐᵒᵖ :=
  MulOpposite.op <| FundamentalGroup.fromPath <| Path.Homotopic.Quotient.mk <|
    (η.path.map circleX.charMap.continuous).cast
      (id_vertex η.src).symm (id_vertex η.tgt).symm

lemma circHol_false (a : cell (univ : Set circleX.M) 1) :
    circHol (a, false) = (circHol (a, true))⁻¹ :=
  rfl

/-- The π-system attached to the identity map of the circle. Since there are no faces, the face
relation is vacuous. -/
def circSystem :
    PiSystem (univ : Set circleX.M) (FundamentalGroup Circ 0)ᵐᵒᵖ where
  toFun := circHol
  map_rev := by
    rintro ⟨c, b⟩
    cases b with
    | true => exact circHol_false c
    | false =>
      show circHol (c, true) = (circHol (c, false))⁻¹
      rw [circHol_false c, inv_inv]
  prod_boundary D := (show Empty from D).elim

lemma circPath_apply (a : cell (univ : Set circleX.M) 1)
    (r : unitInterval) :
    ((OrientedEdge.path ((a, true) : OrientedEdge (univ : Set circleX.M))) r : Circ) =
      ((r : ℝ) : Circ) := by
  have hmid : (2 * (r : ℝ) - 1 + 1) / 2 = r := by ring
  show arc 0 (2 * (r : ℝ) - 1) = _
  rw [arc_apply, add_zero, hmid]

/-- The circle `ℝ/ℤ` with its distinguished CW-decomposition (§9.4, Step 1). Its only vertex is
the base point `0`; its only edge `ℝ/ℤ ∖ 0` carries the number `0`, and its canonical direction
agrees with the orientation of the circle, because the preferred charts increase along it. -/
def circleDecomposition :
    XManifold.OrientedCWDecomposition circleX where
  isCWDecomposition :=
    { hasRegularFaces := fun D ↦ (show Empty from D).elim
      basepoints_subset := fun x hx ↦ by
        rw [vertices_circleX]
        exact hx }
  k := 1
  edge := ⟨fun _ ↦ (() : CCell 1), fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
  positive := fun _ ↦ true
  isPositive := fun _ u hu0 hu1 ↦ by
    have hlift : L 0 ((u : ℝ) : Circ) = u := L_coe ⟨hu0.le, by simpa using hu1⟩
    have hcut : base ((u : ℝ) : Circ) = (u : ℝ) + 1 / 2 := by
      rw [base, hlift]
    -- near `u`, on the right, the chart centred at `u` is the translation by `1`
    have shift (r : ℝ) (h0 : (u : ℝ) ≤ r) (h1 : r < (u : ℝ) + 1 / 2) :
        L ((u : ℝ) + 1 / 2) (r : Circ) = r + 1 := by
      rw [← AddCircle.coe_add_period 1 r, L_coe ⟨by linarith, by linarith⟩]
    have hopen : IsOpen {w : unitInterval | (w : ℝ) < (u : ℝ) + 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hgap : (u : ℝ) < (u : ℝ) + 1 / 2 := by linarith
    have hnear : ∀ᶠ w : unitInterval in 𝓝 u, (w : ℝ) < (u : ℝ) + 1 / 2 :=
      hopen.mem_nhds hgap
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with w hw hw'
    have huw : (u : ℝ) < w := hw
    iterate 2 rw [circPath_apply]
    change 0 < ((((1 : ℤˣ) : ℤ) : ℝ)) *
      (L (base ((u : ℝ) : Circ)) ((w : ℝ) : Circ) -
        L (base ((u : ℝ) : Circ)) ((u : ℝ) : Circ))
    rw [hcut, shift (w : ℝ) huw.le hw', shift (u : ℝ) le_rfl hgap]
    norm_num
    exact huw

/-- The unique edge of the circle, taken with its canonical orientation. -/
def circEdge :
    OrientedEdge (univ : Set circleX.M) :=
  ((() : CCell 1), true)

/-- An enriched π-system `(ω, g)` in the sense of §9.2 on the circle `ℝ/ℤ`, for the group
`π = π₁(ℝ/ℤ, 0)ᵐᵒᵖ`. Here `g` is the π-system of the identity map, whose holonomy along the edge
is the generator `[S¹]`, and `ω` sends the base vertex `0` to `[S¹]`; consequently
`(ωg)_e = [S¹] [S¹] [S¹]⁻¹`. -/
def circleEnrichedSystem :
    EnrichedPiSystem (univ : Set circleX.M)
      (FundamentalGroup Circ 0)ᵐᵒᵖ circleX.baseVertices :=
  ⟨fun _ ↦ circHol circEdge,
    circSystem⟩

/-- `circleEnrichedSystem` as a characteristic enriched π-system: the underlying π-system comes
from the characteristic map of the circle, which is the identity. -/
def circleCharacteristicEnrichedSystem :
    circleX.CharacteristicEnrichedSystem :=
  ⟨circleEnrichedSystem,
    circleX.charMap,
    ⟨id_vertex, fun _ ↦ rfl⟩,
    ContinuousMap.HomotopicRel.refl _⟩

end QT.Witnesses.AlgebraicTopology.HQFT.LatticeState
