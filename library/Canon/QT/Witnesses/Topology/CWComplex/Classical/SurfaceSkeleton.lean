import Canon.Topology.CWComplex.Classical.SurfaceSkeleton
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

open Set Metric
open Topology Manifold Topology.CWComplex
open Filter
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Topology.CWComplex.Classical.SurfaceSkeleton

instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The circle, as the quotient `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The flat torus `ℝ²/ℤ²`, as a product of two circles. -/
abbrev Tor := Circ × Circ

/-- The representative in `[0, 1)` of a class in `ℝ/ℤ`. -/
def lift (u : Circ) : ℝ :=
  (AddCircle.equivIco 1 0 u : ℝ)

lemma lift_mem (u : Circ) :
    lift u ∈ Ico (0 : ℝ) 1 := by
  have bounds : lift u ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 u).2
  exact ⟨bounds.1, bounds.2.trans_eq (zero_add (1 : ℝ))⟩

lemma coe_lift (u : Circ) : ((lift u : ℝ) : Circ) = u :=
  AddCircle.coe_equivIco

lemma lift_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : lift t = t := by
  have ht' : t ∈ Ico (0 : ℝ) (0 + 1) := ⟨ht.1, ht.2.trans_eq (zero_add (1 : ℝ)).symm⟩
  exact AddCircle.equivIco_coe_of_mem ht'

lemma lift_pos {u : Circ} (hu : u ≠ 0) :
    0 < lift u := by
  by_contra hneg
  have hz : lift u = 0 := le_antisymm (not_lt.1 hneg) (lift_mem u).1
  have e := coe_lift u
  rw [hz] at e
  exact hu (e.symm.trans (by simp))

lemma continuousAt_lift {u : Circ} (hu : u ≠ 0) : ContinuousAt lift u := by
  refine continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 ?_)
  simpa using hu

lemma coe_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (t : Circ) ≠ 0 := by
  intro hz
  exact ht.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (Ioo_subset_Ico_self ht)).1 hz)

/-- The map `r ↦ (r + 1)/2 + θ` wrapping `[-1, 1]` once around `ℝ/ℤ`, with both ends at `θ`. -/
def arc (a : Circ) :
    PartialEquiv ℝ Circ where
  toFun := fun t ↦ (((t + 1) / 2 : ℝ) : Circ) + a
  invFun := fun u ↦ 2 * lift (u - a) - 1
  source := Ioo (-1) 1
  target := {a}ᶜ
  map_source' t ht := by
    have hne : (((t + 1) / 2 : ℝ) : Circ) ≠ 0 :=
      coe_ne_zero ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro hmem
    have hfix : (((t + 1) / 2 : ℝ) : Circ) + a = a := hmem
    exact hne (add_eq_right.1 hfix)
  map_target' u hu := by
    have hne : u - a ≠ 0 := sub_ne_zero.2 hu
    have hlo := lift_pos hne
    have hhi := (lift_mem (u - a)).2
    exact ⟨by linarith, by linarith⟩
  left_inv' t ht := by
    have hl : lift (((t + 1) / 2 : ℝ) : Circ) = (t + 1) / 2 :=
      lift_coe ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [add_sub_cancel_right, hl]
    ring
  right_inv' u hu := by
    have hl : (2 * lift (u - a) - 1 + 1) / 2 = lift (u - a) := by ring
    change (((2 * lift (u - a) - 1 + 1) / 2 : ℝ) : Circ) + a = u
    rw [hl, coe_lift, sub_add_cancel]

lemma arc_apply (a : Circ) (t : ℝ) :
    arc a t = (((t + 1) / 2 : ℝ) : Circ) + a := rfl

lemma arc_symm_apply (a u : Circ) :
    (arc a).symm u = 2 * lift (u - a) - 1 := rfl

lemma arc_neg_one (a : Circ) : arc a (-1) = a := by
  simp [arc_apply]

lemma arc_one (a : Circ) :
    arc a 1 = a := by
  have hhalf : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [arc_apply, hhalf]
  simp [AddCircle.coe_period]

lemma continuous_arc (a : Circ) : Continuous (arc a) := by
  have haff : Continuous fun t : ℝ ↦ (t + 1) / 2 := by fun_prop
  exact ((AddCircle.continuous_mk' 1).comp haff).add continuous_const

lemma continuousOn_arc_symm (a : Circ) :
    ContinuousOn (arc a).symm {a}ᶜ := by
  intro u hu
  have hl : ContinuousAt lift (u - a) := continuousAt_lift (sub_ne_zero.2 hu)
  have hshift : ContinuousAt (fun w : Circ ↦ lift (w - a)) u :=
    ContinuousAt.comp (f := fun w ↦ w - a) hl (continuous_sub_right a).continuousAt
  have hall : ContinuousAt (fun w : Circ ↦ 2 * lift (w - a) - 1) u :=
    (continuousAt_const.mul hshift).sub continuousAt_const
  exact hall.continuousWithinAt

lemma arc_mem_iff {a : Circ} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : arc a t = a ↔ t = -1 ∨ t = 1 := by
  constructor
  · intro hfix
    by_contra hcon
    obtain ⟨hl, hr⟩ := not_or.1 hcon
    have hmem : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1.lt_of_ne' hl, ht.2.lt_of_ne hr⟩
    exact (arc a).map_source hmem hfix
  · rintro (rfl | rfl)
    · exact arc_neg_one a
    · exact arc_one a

lemma image_arc_Ioo (a : Circ) :
    arc a '' Ioo (-1) 1 = {a}ᶜ :=
  (arc a).image_source_eq_target

lemma image_arc_Icc (a : Circ) :
    arc a '' Icc (-1) 1 = univ := by
  rw [eq_univ_iff_forall]
  intro u
  by_cases hu : u = a
  · exact ⟨-1, ⟨le_rfl, by norm_num⟩, (arc_neg_one a).trans hu.symm⟩
  · have hmem : u ∈ ({a} : Set Circ)ᶜ := hu
    have hpre : (arc a).symm u ∈ Ioo (-1 : ℝ) 1 := (arc a).map_target hmem
    exact ⟨(arc a).symm u, Ioo_subset_Icc_self hpre, (arc a).right_inv hmem⟩

lemma mem_ball_one {v : Fin 1 → ℝ} :
    v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  rw [Fin.forall_fin_one, Real.norm_eq_abs, abs_lt, mem_Ioo]

lemma mem_closedBall_one {v : Fin 1 → ℝ} :
    v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [Fin.forall_fin_one, Real.norm_eq_abs, abs_le, mem_Icc]

lemma mem_sphere_iff' {k : ℕ} {v : Fin k → ℝ} :
    v ∈ sphere (0 : Fin k → ℝ) 1 ↔
      v ∈ closedBall (0 : Fin k → ℝ) 1 ∧ v ∉ ball (0 : Fin k → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  exact le_antisymm_iff

lemma mem_sphere_one {v : Fin 1 → ℝ} :
    v ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ v 0 = -1 ∨ v 0 = 1 := by
  constructor
  · intro hv
    obtain ⟨hc, hb⟩ := mem_sphere_iff'.1 hv
    have hI := mem_closedBall_one.1 hc
    by_contra hcon
    obtain ⟨hl, hr⟩ := not_or.1 hcon
    exact hb (mem_ball_one.2 ⟨hI.1.lt_of_ne' hl, hI.2.lt_of_ne hr⟩)
  · intro hv
    refine mem_sphere_iff'.2 ⟨mem_closedBall_one.2 ?_, fun hb ↦ ?_⟩
    · rcases hv with hv | hv
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · have hI := mem_ball_one.1 hb
      rcases hv with hv | hv
      · exact hI.1.ne' hv
      · exact hI.2.ne hv

lemma mem_ball_two {v : Fin 2 → ℝ} :
    v ∈ ball (0 : Fin 2 → ℝ) 1 ↔ v 0 ∈ Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt, mem_Ioo, mem_Ioo]

lemma mem_closedBall_two {v : Fin 2 → ℝ} :
    v ∈ closedBall (0 : Fin 2 → ℝ) 1 ↔ v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le, mem_Icc, mem_Icc]

/-- The vertex `(θ, θ)`, as a 0-cell. -/
def c0 (a : Circ) :
    PartialEquiv (Fin 0 → ℝ) Tor where
  toFun := fun _ ↦ (a, a)
  invFun := fun _ ↦ 0
  source := ball 0 1
  target := {(a, a)}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' := fun _ _ ↦ Subsingleton.elim _ _
  right_inv' _ hq := hq.symm

/-- The 1-cell running along the horizontal circle `{(x, θ)}`. -/
def cH (a : Circ) :
    PartialEquiv (Fin 1 → ℝ) Tor where
  toFun := fun v ↦ (arc a (v 0), a)
  invFun q _ := (arc a).symm q.1
  source := ball 0 1
  target := {q | q.1 ≠ a ∧ q.2 = a}
  map_source' _ hv :=
    ⟨(arc a).map_source (mem_ball_one.1 hv), rfl⟩
  map_target' _ hq :=
    mem_ball_one.2 ((arc a).map_target hq.1)
  left_inv' v hv := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hI := mem_ball_one.1 hv
    exact (arc a).left_inv hI
  right_inv' _ hq :=
    Prod.ext ((arc a).right_inv hq.1) hq.2.symm

/-- The 1-cell running along the vertical circle `{(θ, y)}`. -/
def cV (a : Circ) :
    PartialEquiv (Fin 1 → ℝ) Tor where
  toFun := fun v ↦ (a, arc a (v 0))
  invFun q _ := (arc a).symm q.2
  source := ball 0 1
  target := {q | q.1 = a ∧ q.2 ≠ a}
  map_source' _ hv :=
    ⟨rfl, (arc a).map_source (mem_ball_one.1 hv)⟩
  map_target' _ hq :=
    mem_ball_one.2 ((arc a).map_target hq.2)
  left_inv' v hv := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hI := mem_ball_one.1 hv
    exact (arc a).left_inv hI
  right_inv' _ hq :=
    Prod.ext hq.1.symm ((arc a).right_inv hq.2)

/-- The open 2-cell: all points `(x, y)` with `x ≠ θ` and `y ≠ θ`. -/
def c2 (a : Circ) :
    PartialEquiv (Fin 2 → ℝ) Tor where
  toFun := fun v ↦ (arc a (v 0), arc a (v 1))
  invFun := fun q ↦ ![(arc a).symm q.1, (arc a).symm q.2]
  source := ball 0 1
  target := {q | q.1 ≠ a ∧ q.2 ≠ a}
  map_source' v hv := by
    obtain ⟨h₀, h₁⟩ := mem_ball_two.1 hv
    exact ⟨(arc a).map_source h₀, (arc a).map_source h₁⟩
  map_target' _ hq :=
    mem_ball_two.2 ⟨(arc a).map_target hq.1, (arc a).map_target hq.2⟩
  left_inv' v hv := by
    obtain ⟨h₀, h₁⟩ := mem_ball_two.1 hv
    funext i
    fin_cases i
    · exact (arc a).left_inv h₀
    · exact (arc a).left_inv h₁
  right_inv' _ hq :=
    Prod.ext ((arc a).right_inv hq.1) ((arc a).right_inv hq.2)

lemma c0_ball (a : Circ) : c0 a '' ball 0 1 = {(a, a)} := by
  have hne : (ball (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, mem_ball_self one_pos⟩
  exact hne.image_const (a, a)

lemma c0_closedBall (a : Circ) : c0 a '' closedBall 0 1 = {(a, a)} := by
  have hne : (closedBall (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  exact hne.image_const (a, a)

lemma sphere_zero_eq :
    sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  refine Set.subset_empty_iff.1 fun v hv ↦ ?_
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
  exact absurd hv zero_ne_one

lemma cH_ball (a : Circ) :
    cH a '' ball 0 1 = {q | q.1 ≠ a ∧ q.2 = a} :=
  (cH a).image_source_eq_target

lemma cV_ball (a : Circ) :
    cV a '' ball 0 1 = {q | q.1 = a ∧ q.2 ≠ a} :=
  (cV a).image_source_eq_target

lemma c2_ball (a : Circ) :
    c2 a '' ball 0 1 = {q | q.1 ≠ a ∧ q.2 ≠ a} :=
  (c2 a).image_source_eq_target

lemma cH_closedBall (a : Circ) :
    cH a '' closedBall 0 1 = {q | q.2 = a} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, -, rfl⟩
    exact (rfl : (cH a v).2 = a)
  · rintro ⟨x, y⟩ hxy
    have hy : y = a := hxy
    have hx : x ∈ arc a '' Icc (-1) 1 := by
      rw [image_arc_Icc]
      exact mem_univ x
    obtain ⟨t, ht, htx⟩ := hx
    exact ⟨fun _ ↦ t, mem_closedBall_one.2 ht, Prod.ext htx hy.symm⟩

lemma cV_closedBall (a : Circ) :
    cV a '' closedBall 0 1 = {q | q.1 = a} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, -, rfl⟩
    exact (rfl : (cV a v).1 = a)
  · rintro ⟨x, y⟩ hxy
    have hx : x = a := hxy
    have hy : y ∈ arc a '' Icc (-1) 1 := by
      rw [image_arc_Icc]
      exact mem_univ y
    obtain ⟨t, ht, hty⟩ := hy
    exact ⟨fun _ ↦ t, mem_closedBall_one.2 ht, Prod.ext hx.symm hty⟩

lemma c2_closedBall (a : Circ) :
    c2 a '' closedBall 0 1 = univ := by
  have hit : ∀ u : Circ, u ∈ arc a '' Icc (-1) 1 := by
    intro u
    rw [image_arc_Icc]
    exact mem_univ u
  rw [eq_univ_iff_forall]
  rintro ⟨x, y⟩
  obtain ⟨t₀, h₀, e₀⟩ := hit x
  obtain ⟨t₁, h₁, e₁⟩ := hit y
  exact ⟨![t₀, t₁], mem_closedBall_two.2 ⟨h₀, h₁⟩, Prod.ext e₀ e₁⟩

lemma cH_sphere (a : Circ) :
    cH a '' sphere 0 1 = {(a, a)} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hI := mem_closedBall_one.1 (mem_sphere_iff'.1 hv).1
    have hend : arc a (v 0) = a := (arc_mem_iff hI).2 (mem_sphere_one.1 hv)
    exact mem_singleton_iff.2 (Prod.ext hend rfl)
  · rintro _ rfl
    exact ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), Prod.ext (arc_neg_one a) rfl⟩

lemma cV_sphere (a : Circ) :
    cV a '' sphere 0 1 = {(a, a)} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hI := mem_closedBall_one.1 (mem_sphere_iff'.1 hv).1
    have hend : arc a (v 0) = a := (arc_mem_iff hI).2 (mem_sphere_one.1 hv)
    exact mem_singleton_iff.2 (Prod.ext rfl hend)
  · rintro _ rfl
    exact ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), Prod.ext rfl (arc_neg_one a)⟩

lemma c2_sphere (a : Circ) :
    c2 a '' sphere 0 1 ⊆ {q | q.1 = a ∨ q.2 = a} := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hc, hb⟩ := mem_sphere_iff'.1 hv
  obtain ⟨h₀, h₁⟩ := mem_closedBall_two.1 hc
  change arc a (v 0) = a ∨ arc a (v 1) = a
  rw [arc_mem_iff h₀, arc_mem_iff h₁]
  by_contra hout
  simp only [not_or] at hout
  obtain ⟨⟨l₀, r₀⟩, l₁, r₁⟩ := hout
  exact hb (mem_ball_two.2
    ⟨⟨h₀.1.lt_of_ne' l₀, h₀.2.lt_of_ne r₀⟩, ⟨h₁.1.lt_of_ne' l₁, h₁.2.lt_of_ne r₁⟩⟩)

lemma continuous_cH (a : Circ) : Continuous (cH a) := by
  have hfst : Continuous fun v : Fin 1 → ℝ ↦ arc a (v 0) :=
    (continuous_arc a).comp (continuous_apply 0)
  exact hfst.prodMk continuous_const

lemma continuous_cV (a : Circ) : Continuous (cV a) := by
  have hsnd : Continuous fun v : Fin 1 → ℝ ↦ arc a (v 0) :=
    (continuous_arc a).comp (continuous_apply 0)
  exact continuous_const.prodMk hsnd

lemma continuous_c2 (a : Circ) : Continuous (c2 a) := by
  have hcoord : ∀ i : Fin 2, Continuous fun v : Fin 2 → ℝ ↦ arc a (v i) := fun i ↦
    (continuous_arc a).comp (continuous_apply i)
  exact (hcoord 0).prodMk (hcoord 1)

lemma continuousOn_cH_symm (a : Circ) : ContinuousOn (cH a).symm (cH a).target := by
  refine continuousOn_pi.2 fun _ ↦ ?_
  exact (continuousOn_arc_symm a).comp continuous_fst.continuousOn fun _ hq ↦ hq.1

lemma continuousOn_cV_symm (a : Circ) : ContinuousOn (cV a).symm (cV a).target := by
  refine continuousOn_pi.2 fun _ ↦ ?_
  exact (continuousOn_arc_symm a).comp continuous_snd.continuousOn fun _ hq ↦ hq.2

lemma continuousOn_c2_symm (a : Circ) :
    ContinuousOn (c2 a).symm (c2 a).target := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact (continuousOn_arc_symm a).comp continuous_fst.continuousOn fun _ hq ↦ hq.1
  · exact (continuousOn_arc_symm a).comp continuous_snd.continuousOn fun _ hq ↦ hq.2

/-- Index types for the cells of `T`: a single vertex, two edges (`true` is the horizontal one and
`false` the vertical one), a single face, and nothing above dimension 2. -/
def TCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | 2 => Unit
  | _ + 3 => Empty

/-- The characteristic maps for the grid whose vertex is `(θ, θ)`. -/
def TMap (a : Circ) :
    (k : ℕ) → TCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, _ => c0 a
  | 1, d => cond d (cH a) (cV a)
  | 2, _ => c2 a
  | _ + 3, z => Empty.elim z

/-- Records, for each coordinate of a point, whether it equals `θ`. The open cell of the grid
containing the point can be read off from this pair. -/
def code (a : Circ) (q : Tor) :
    Prop × Prop :=
  (q.1 = a, q.2 = a)

/-- The common value of `code` on the points of a given open cell. -/
def tcode :
    (Σ k, TCell k) → Prop × Prop
  | ⟨0, _⟩ => (True, True)
  | ⟨1, true⟩ => (False, True)
  | ⟨1, false⟩ => (True, False)
  | ⟨2, _⟩ => (False, False)
  | ⟨_ + 3, z⟩ => Empty.elim z

lemma tcode_injective :
    Function.Injective tcode := by
  classical
  -- the cell can be recovered from its code
  let decode : Prop × Prop → Σ k, TCell k := fun c ↦
    if c.1 then (if c.2 then ⟨0, ()⟩ else ⟨1, false⟩)
    else (if c.2 then ⟨1, true⟩ else ⟨2, ()⟩)
  have hdecode : ∀ τ : Σ k, TCell k, decode (tcode τ) = τ
    | ⟨0, ()⟩ => by simp [decode, tcode]
    | ⟨1, true⟩ => by simp [decode, tcode]
    | ⟨1, false⟩ => by simp [decode, tcode]
    | ⟨2, ()⟩ => by simp [decode, tcode]
    | ⟨_ + 3, z⟩ => Empty.elim z
  exact Function.LeftInverse.injective hdecode

lemma code_eq (a : Circ) :
    ∀ τ : Σ k, TCell k, ∀ q ∈ TMap a τ.1 τ.2 '' ball 0 1, code a q = tcode τ
  | ⟨0, ()⟩, q, hq => by
    change q ∈ c0 a '' ball 0 1 at hq
    rw [c0_ball, mem_singleton_iff] at hq
    rw [hq]
    simp [code, tcode]
  | ⟨1, true⟩, q, hq => by
    change q ∈ cH a '' ball 0 1 at hq
    rw [cH_ball] at hq
    simp [code, tcode, hq.1, hq.2]
  | ⟨1, false⟩, q, hq => by
    change q ∈ cV a '' ball 0 1 at hq
    rw [cV_ball] at hq
    simp [code, tcode, hq.1, hq.2]
  | ⟨2, ()⟩, q, hq => by
    change q ∈ c2 a '' ball 0 1 at hq
    rw [c2_ball] at hq
    simp [code, tcode, hq.1, hq.2]
  | ⟨_ + 3, z⟩, _, _ => z.elim

lemma pairwiseDisjoint_T (a : Circ)
    (S : Set (Σ k, TCell k)) :
    S.PairwiseDisjoint fun τ ↦ TMap a τ.1 τ.2 '' ball 0 1 := by
  intro τ _ ρ _ hne
  refine Set.disjoint_left.2 ?_
  intro q hq hq'
  apply hne
  apply tcode_injective
  calc
    tcode τ = code a q := (code_eq a τ q hq).symm
    _ = tcode ρ := code_eq a ρ q hq'

lemma source_T (a : Circ) :
    ∀ (k : ℕ) (c : TCell k), (TMap a k c).source = ball 0 1
  | 0, _ => rfl
  | 1, false => rfl
  | 1, true => rfl
  | 2, _ => rfl
  | _ + 3, z => z.elim

lemma continuousOn_T (a : Circ) :
    ∀ (k : ℕ) (c : TCell k), ContinuousOn (TMap a k c) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, false => (continuous_cV a).continuousOn
  | 1, true => (continuous_cH a).continuousOn
  | 2, _ => (continuous_c2 a).continuousOn
  | _ + 3, z => z.elim

lemma continuousOn_symm_T (a : Circ) :
    ∀ (k : ℕ) (c : TCell k), ContinuousOn (TMap a k c).symm (TMap a k c).target
  | 0, _ => continuousOn_const
  | 1, false => continuousOn_cV_symm a
  | 1, true => continuousOn_cH_symm a
  | 2, _ => continuousOn_c2_symm a
  | _ + 3, z => z.elim

lemma finite_T :
    ∀ k : ℕ, Finite (TCell k)
  | 0 => (inferInstance : Finite Unit)
  | 1 => (inferInstance : Finite Bool)
  | 2 => (inferInstance : Finite Unit)
  | _ + 3 => (inferInstance : Finite Empty)

lemma mem_vertex (a : Circ) :
    (a, a) ∈ ⋃ (k : ℕ) (_ : k < 1) (c : TCell k), TMap a k c '' closedBall 0 1 := by
  have hvert : (a, a) ∈ TMap a 0 () '' closedBall 0 1 :=
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), hvert⟩⟩

lemma mapsTo_T (a : Circ) :
    ∀ (k : ℕ) (c : TCell k), MapsTo (TMap a k c) (sphere 0 1)
      (⋃ (l : ℕ) (_ : l < k) (d : TCell l), TMap a l d '' closedBall 0 1)
  | 0, _ => by
    rw [sphere_zero_eq]
    exact mapsTo_empty _ _
  | 1, true => fun v hv ↦ by
    have hp : cH a v = (a, a) :=
      mem_singleton_iff.1 ((cH_sphere a).subset (mem_image_of_mem (cH a) hv))
    have hvert := mem_vertex a
    rw [← hp] at hvert
    exact hvert
  | 1, false => fun v hv ↦ by
    have hp : cV a v = (a, a) :=
      mem_singleton_iff.1 ((cV_sphere a).subset (mem_image_of_mem (cV a) hv))
    have hvert := mem_vertex a
    rw [← hp] at hvert
    exact hvert
  | 2, _ => fun v hv ↦ by
    rcases c2_sphere a (mem_image_of_mem (c2 a) hv) with h | h
    · have hV : c2 a v ∈ cV a '' closedBall 0 1 := by
        rw [cV_closedBall]
        exact h
      exact mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨false, hV⟩⟩
    · have hH : c2 a v ∈ cH a '' closedBall 0 1 := by
        rw [cH_closedBall]
        exact h
      exact mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨true, hH⟩⟩
  | _ + 3, z => z.elim

/-- The CW structure `T` on the torus, given by the grid whose lines meet at `(0, 0)`. -/
instance cwT :
    CWComplex (univ : Set Tor) :=
  CWComplex.mkFinite univ TCell
    (TMap 0)
    (Filter.eventually_atTop.2 ⟨3, fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    finite_T
    (source_T 0) (continuousOn_T 0)
    (continuousOn_symm_T 0) (pairwiseDisjoint_T 0 _)
    (mapsTo_T 0)
    (eq_univ_of_forall fun q ↦ mem_iUnion₂.2 ⟨2, (), by
      rw [show TMap 0 2 () = c2 0 from rfl, c2_closedBall]
      trivial⟩)

/-- The index types for the cells of the graph `Γ`: a single vertex carrying two loops. -/
def GCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | _ + 2 => Empty

/-- The characteristic maps of `Γ`, whose edges are the two grid lines meeting at `(a, a)`. -/
def GMap (a : Circ) :
    (k : ℕ) → GCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, _ => c0 a
  | 1, d => cond d (cH a) (cV a)
  | _ + 2, z => Empty.elim z

/-- The class of `1/2` in `ℝ/ℤ`. -/
def half : Circ :=
  ((1 / 2 : ℝ) : Circ)

/-- The underlying set of `Γ`, the union of the closed curves `y = 1/2` and `x = 1/2`. -/
def G : Set Tor :=
  {q | q.2 = half} ∪ {q | q.1 = half}

/-- Regards a cell of `Γ` as a cell of the torus grid, so that disjointness of the open cells
can be read off from the grid. -/
def GtoT :
    (Σ k, GCell k) → Σ k, TCell k
  | ⟨0, ()⟩ => ⟨0, ()⟩
  | ⟨1, d⟩ => ⟨1, d⟩
  | ⟨_ + 2, z⟩ => Empty.elim z

lemma GtoT_injective :
    Function.Injective GtoT := by
  rintro ⟨k, c⟩ ⟨l, d⟩ h
  match k, c, l, d, h with
  | 0, (), 0, (), _ => rfl
  | 1, true, 1, true, _ => rfl
  | 1, false, 1, false, _ => rfl
  | _ + 2, z, _, _, _ => exact z.elim
  | _, _, _ + 2, z, _ => exact z.elim
  | 1, false, 1, true, h =>
    have e : True = False := congrArg (fun τ ↦ (tcode τ).1) h
    exact (e.mp trivial).elim
  | 1, true, 1, false, h =>
    have e : False = True := congrArg (fun τ ↦ (tcode τ).1) h
    exact (e.mpr trivial).elim
  | 0, (), 1, _, h =>
    have e : (0 : ℕ) = 1 := congrArg Sigma.fst h
    exact absurd e (by decide)
  | 1, _, 0, (), h =>
    have e : (1 : ℕ) = 0 := congrArg Sigma.fst h
    exact absurd e (by decide)

lemma GMap_eq (a : Circ) :
    ∀ τ : Σ k, GCell k, HEq (GMap a τ.1 τ.2) (TMap a (GtoT τ).1 (GtoT τ).2)
  | ⟨0, ()⟩ => HEq.refl _
  | ⟨1, _⟩ => HEq.refl _
  | ⟨_ + 2, z⟩ => z.elim

/-- The graph `Γ` as a CW complex. -/
instance cwG : CWComplex G :=
  CWComplex.mkFinite G GCell
    (GMap half)
    (Filter.eventually_atTop.2 ⟨2, fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun
      | 0 => inferInstanceAs <| Finite Unit
      | 1 => inferInstanceAs <| Finite Bool
      | _ + 2 => inferInstanceAs <| Finite Empty)
    (fun
      | 0, _ => rfl
      | 1, true => rfl
      | 1, false => rfl
      | _ + 2, z => z.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, true => (continuous_cH half).continuousOn
      | 1, false => (continuous_cV half).continuousOn
      | _ + 2, z => z.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, true => continuousOn_cH_symm half
      | 1, false => continuousOn_cV_symm half
      | _ + 2, z => z.elim)
    (by
      intro τ _ ρ _ hne
      have hdis := pairwiseDisjoint_T half univ
        (mem_univ (GtoT τ)) (mem_univ (GtoT ρ))
        (fun heq ↦ hne (GtoT_injective heq))
      match τ, ρ, hdis with
      | ⟨0, ()⟩, ⟨0, ()⟩, hd => exact hd
      | ⟨0, ()⟩, ⟨1, _⟩, hd => exact hd
      | ⟨1, _⟩, ⟨0, ()⟩, hd => exact hd
      | ⟨1, _⟩, ⟨1, _⟩, hd => exact hd
      | ⟨_ + 2, z⟩, _, _ => exact z.elim
      | _, ⟨_ + 2, z⟩, _ => exact z.elim)
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]
        exact mapsTo_empty _ _
      | 1, true => fun v hv ↦ by
        have hp : cH half v = (half, half) :=
          mem_singleton_iff.1 ((cH_sphere half).subset (mem_image_of_mem (cH half) hv))
        have hvert : cH half v ∈ GMap half 0 () '' closedBall 0 1 :=
          ⟨0, mem_closedBall_self zero_le_one, hp.symm⟩
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), hvert⟩⟩
      | 1, false => fun v hv ↦ by
        have hp : cV half v = (half, half) :=
          mem_singleton_iff.1 ((cV_sphere half).subset (mem_image_of_mem (cV half) hv))
        have hvert : cV half v ∈ GMap half 0 () '' closedBall 0 1 :=
          ⟨0, mem_closedBall_self zero_le_one, hp.symm⟩
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), hvert⟩⟩
      | _ + 2, z => z.elim)
    (by
      refine subset_antisymm (iUnion₂_subset fun k c ↦ ?_) (union_subset ?_ ?_)
      · match k, c with
        | 0, () =>
          intro q hq
          have hv : q = (half, half) :=
            mem_singleton_iff.1 ((c0_closedBall half).subset hq)
          subst hv
          exact Or.inr rfl
        | 1, true =>
          intro q hq
          exact Or.inl ((cH_closedBall half).subset hq)
        | 1, false =>
          intro q hq
          exact Or.inr ((cV_closedBall half).subset hq)
        | _ + 2, z => exact z.elim
      · intro q hq
        have hH : q ∈ cH half '' closedBall 0 1 := (cH_closedBall half).symm.subset hq
        exact mem_iUnion₂.2 ⟨1, true, hH⟩
      · intro q hq
        have hV : q ∈ cV half '' closedBall 0 1 := (cV_closedBall half).symm.subset hq
        exact mem_iUnion₂.2 ⟨1, false, hV⟩)

/-- The representative in `[c, c + 1)` of a point `u` of `ℝ/ℤ`. -/
def L (c : ℝ) (u : Circ) : ℝ :=
  (AddCircle.equivIco 1 c u : ℝ)

lemma L_mem (c : ℝ) (u : Circ) : L c u ∈ Ico c (c + 1) :=
  (AddCircle.equivIco 1 c u).property

lemma coe_L (c : ℝ) (u : Circ) : ((L c u : ℝ) : Circ) = u :=
  AddCircle.coe_equivIco

lemma L_coe {c t : ℝ} (ht : t ∈ Ico c (c + 1)) : L c t = t :=
  AddCircle.equivIco_coe_of_mem ht

lemma L_coe_eq (c t : ℝ) :
    L c t = toIcoMod one_pos c t := by
  simp [QuotientAddGroup.equivIcoMod_coe, AddCircle.equivIco, L]

lemma L_ne {c : ℝ} {u : Circ} (hu : u ≠ c) : L c u ≠ c := by
  intro h
  exact hu ((coe_L c u).symm.trans (congrArg (fun t : ℝ ↦ (t : Circ)) h))

lemma continuousAt_L {c : ℝ} {u : Circ} (hu : u ≠ c) : ContinuousAt (L c) u := by
  have h := AddCircle.continuousAt_equivIco 1 c hu
  exact continuous_subtype_val.continuousAt.comp h

/-- The point of the Euclidean plane with coordinates `x` and `y`. -/
def vec (x y : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma vec_zero (x y : ℝ) :
    vec x y 0 = x := rfl

@[simp] lemma vec_one (x y : ℝ) :
    vec x y 1 = y := rfl

lemma vec_eta (v : EuclideanSpace ℝ (Fin 2)) :
    vec (v 0) (v 1) = v := by
  ext k
  fin_cases k <;> rfl

lemma vec_add (x y x' y' : ℝ) :
    vec x y + vec x' y' = vec (x + x') (y + y') := by
  ext k
  fin_cases k <;> rfl

lemma continuous_vec : Continuous fun q : ℝ × ℝ ↦ vec q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact continuous_fst
  · exact continuous_snd

lemma coe_ne_of_mem {c t : ℝ} (ht : t ∈ Ioo c (c + 1)) :
    (t : Circ) ≠ c := by
  intro h
  have key := L_coe (Ioo_subset_Ico_self ht)
  rw [h, L_coe (left_mem_Ico.2 (lt_add_one c))] at key
  exact ht.1.ne key

/-- A chart of the torus onto the square `(1, 2)²`, which lies in the interior of the half-plane.
Its inverse sends `(s, t)` to the class of `(s - 1 + c, t - 1 + d)` modulo `ℤ²`. -/
def tchart (c d : ℝ) :
    OpenPartialHomeomorph Tor (EuclideanHalfSpace 2) where
  toFun q := ⟨vec (L c q.1 + 1 - c) (L d q.2 + 1 - d), by
    have h := (mem_Ico.1 (L_mem c q.1)).1
    simp only [vec_zero]
    linarith⟩
  invFun z := (((z.1 0 - 1 + c : ℝ) : Circ), ((z.1 1 - 1 + d : ℝ) : Circ))
  source := {q | q.1 ≠ c ∧ q.2 ≠ d}
  target := {z | z.1 0 ∈ Ioo 1 2 ∧ z.1 1 ∈ Ioo 1 2}
  map_source' q hq := by
    obtain ⟨h1, h2⟩ := mem_Ico.1 (L_mem c q.1)
    obtain ⟨h3, h4⟩ := mem_Ico.1 (L_mem d q.2)
    have h5 := lt_of_le_of_ne h1 (Ne.symm (L_ne hq.1))
    have h6 := lt_of_le_of_ne h3 (Ne.symm (L_ne hq.2))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [vec_zero, vec_one] <;> linarith
  map_target' z hz :=
    ⟨coe_ne_of_mem ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      coe_ne_of_mem ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  left_inv' q _ := by
    have hc : L c q.1 + 1 - c - 1 + c = L c q.1 := by ring
    have hd : L d q.2 + 1 - d - 1 + d = L d q.2 := by ring
    show ((((L c q.1 + 1 - c - 1 + c : ℝ)) : Circ), (((L d q.2 + 1 - d - 1 + d : ℝ)) : Circ)) = q
    rw [hc, hd, coe_L, coe_L]
  right_inv' z hz := by
    have m₀ : z.1 0 - 1 + c ∈ Ico c (c + 1) :=
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have m₁ : z.1 1 - 1 + d ∈ Ico d (d + 1) :=
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have e₀ : z.1 0 - 1 + c + 1 - c = z.1 0 := by ring
    have e₁ : z.1 1 - 1 + d + 1 - d = z.1 1 := by ring
    apply Subtype.ext
    show vec (L c ((z.1 0 - 1 + c : ℝ) : Circ) + 1 - c)
      (L d ((z.1 1 - 1 + d : ℝ) : Circ) + 1 - d) = z.1
    rw [L_coe m₀, L_coe m₁, e₀, e₁]
    exact vec_eta z.1
  open_source := by
    have hfst : IsOpen {q : Tor | q.1 ≠ (c : Circ)} :=
      isOpen_ne_fun continuous_fst continuous_const
    have hsnd : IsOpen {q : Tor | q.2 ≠ (d : Circ)} :=
      isOpen_ne_fun continuous_snd continuous_const
    exact hfst.inter hsnd
  open_target := by
    have hco (k : Fin 2) : Continuous fun z : EuclideanHalfSpace 2 ↦ z.1 k :=
      (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
    exact (isOpen_Ioo.preimage (hco 0)).inter (isOpen_Ioo.preimage (hco 1))
  continuousOn_toFun := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun r : Tor ↦ L c r.1 + 1 - c) q :=
      (((continuousAt_L hq.1).comp continuous_fst.continuousAt).add continuousAt_const).sub
        continuousAt_const
    have hd : ContinuousAt (fun r : Tor ↦ L d r.2 + 1 - d) q :=
      (((continuousAt_L hq.2).comp continuous_snd.continuousAt).add continuousAt_const).sub
        continuousAt_const
    exact ContinuousAt.codRestrict
      (t := {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) _
      (continuous_vec.continuousAt.comp (hc.prodMk hd))
  continuousOn_invFun := by
    have hco (k : Fin 2) : Continuous fun z : EuclideanHalfSpace 2 ↦ z.1 k :=
      (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
    have hcl (k : Fin 2) (r : ℝ) :
        Continuous fun z : EuclideanHalfSpace 2 ↦ ((z.1 k - 1 + r : ℝ) : Circ) := by
      have hr : Continuous fun z : EuclideanHalfSpace 2 ↦ z.1 k - 1 + r :=
        ((hco k).sub continuous_const).add continuous_const
      exact (AddCircle.continuous_mk' 1).comp hr
    exact ((hcl 0 c).prodMk (hcl 1 d)).continuousOn

/-- The parameter at which the preferred chart around `u ∈ ℝ/ℤ` is cut open; it represents the
point opposite to `u`. -/
def base (u : Circ) : ℝ :=
  L 0 u + 1 / 2

lemma ne_base (u : Circ) :
    u ≠ ((base u : ℝ) : Circ) := by
  have h : ((base u : ℝ) : Circ) ≠ ((L 0 u : ℝ) : Circ) :=
    coe_ne_of_mem ⟨by unfold base; linarith, by unfold base; linarith⟩
  rw [coe_L 0 u] at h
  exact h.symm

instance torusCharted :
    ChartedSpace (EuclideanHalfSpace 2) Tor where
  atlas := range fun r : ℝ × ℝ ↦ tchart r.1 r.2
  chartAt q := tchart (base q.1) (base q.2)
  mem_chart_source q := ⟨ne_base q.1, ne_base q.2⟩
  chart_mem_atlas q := ⟨(base q.1, base q.2), rfl⟩

/-- The coordinate expression of the change of charts from `tchart c d` to `tchart c' d'`. -/
def trans (c d c' d' : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (tchart c' d' ((tchart c d).symm ((𝓡∂ 2).symm v))).1

lemma symm_val {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : ((𝓡∂ 2).symm v).1 = v := by
  have hmem : v ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
    exact hv
  exact (𝓡∂ 2).right_inv hmem

lemma L_coe_eq' (c t : ℝ) :
    L c t = t - toIcoDiv one_pos c t := by
  rw [L_coe_eq]
  rw [← self_sub_toIcoDiv_zsmul, zsmul_one]

/-- Near a point whose image avoids the cut lines of the second chart, the change of charts on the
torus is a translation. -/
lemma trans_eventuallyEq (c d c' d' : ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < v 0) (hne₀ : ((v 0 - 1 + c : ℝ) : Circ) ≠ c')
    (hne₁ : ((v 1 - 1 + d : ℝ) : Circ) ≠ d') :
    ∃ s, trans c d c' d' =ᶠ[𝓝 v] fun z ↦ z + s := by
  have coord (k : Fin 2) : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z k :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k
  have shift (k : Fin 2) (r : ℝ) :
      Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k - 1 + r) (𝓝 v) (𝓝 (v k - 1 + r)) :=
    (((coord k).sub continuous_const).add continuous_const).tendsto v
  have const0 := (eventuallyEq_toIcoDiv_nhds one_pos c'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hne₀)).comp_tendsto (shift 0 c)
  have const1 := (eventuallyEq_toIcoDiv_nhds one_pos d'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hne₁)).comp_tendsto (shift 1 d)
  have inside : ∀ᶠ z : EuclideanSpace ℝ (Fin 2) in 𝓝 v, 0 < z 0 :=
    (coord 0).continuousAt.eventually (lt_mem_nhds hpos)
  refine ⟨vec (c - c' - toIcoDiv one_pos c' (v 0 - 1 + c))
    (d - d' - toIcoDiv one_pos d' (v 1 - 1 + d)), ?_⟩
  filter_upwards [inside, const0, const1] with z hz k0 k1
  simp only [Function.comp_apply] at k0 k1
  change vec (L c' ((((𝓡∂ 2).symm z).1 0 - 1 + c : ℝ) : Circ) + 1 - c')
    (L d' ((((𝓡∂ 2).symm z).1 1 - 1 + d : ℝ) : Circ) + 1 - d') = _
  rw [symm_val hz.le, L_coe_eq', L_coe_eq', k0, k1]
  conv_rhs => rw [← vec_eta z]
  rw [vec_add]
  congr 1 <;> ring

lemma range_mem_nhds {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < y 0) :
    range (𝓡∂ 2) ∈ 𝓝 y := by
  have inside : ∀ᶠ w : EuclideanSpace ℝ (Fin 2) in 𝓝 y, 0 < w 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.eventually (lt_mem_nhds hy)
  filter_upwards [inside] with w hw
  rw [range_modelWithCornersEuclideanHalfSpace]; exact (show 0 ≤ w 0 from hw.le)

instance torusManifold :
    IsManifold (𝓡∂ 2) ∞ Tor := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨c, d⟩, rfl⟩ ⟨⟨c', d'⟩, rfl⟩ v ⟨hsrc, hrange⟩
  rw [OpenPartialHomeomorph.trans_source] at hsrc
  obtain ⟨htarget, hsource⟩ := hsrc
  have hval := (𝓡∂ 2).right_inv hrange
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hval
  have hone : 1 < v 0 := by
    rw [← hval]
    exact htarget.1.1
  have hpos : 0 < v 0 := by linarith
  obtain ⟨s, hs⟩ := trans_eventuallyEq c d c' d' (v := v) hpos
    (by have := hsource.1; rwa [← hval]) (by have := hsource.2; rwa [← hval])
  have smooth : ContDiffAt ℝ ∞ (trans c d c' d') v :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hs
  exact smooth.contDiffWithinAt

/-- The orientation of the torus in which all charts are positive; it is coherent because the
transition maps are translations. -/
def torusOrientation :
    HQFT.ManifoldOrientation (𝓡∂ 2) Tor where
  sign _ := 1
  eventually_coherent p := by
    refine Eventually.of_forall fun q ↦ ?_
    have back (r : ℝ) (u : Circ) : ((L r u + 1 - r - 1 + r : ℝ) : Circ) = u := by
      rw [show L r u + 1 - r - 1 + r = L r u by ring, coe_L]
    have hpos : 0 < (extChartAt (𝓡∂ 2) p q) 0 := by
      have hlow := (mem_Ico.1 (L_mem (base p.1) q.1)).1
      show 0 < L (base p.1) q.1 + 1 - base p.1
      linarith
    obtain ⟨s, hs⟩ := trans_eventuallyEq (base p.1) (base p.2) (base q.1) (base q.2) hpos
      (by
        show ((L (base p.1) q.1 + 1 - base p.1 - 1 + base p.1 : ℝ) : Circ) ≠ _
        rw [back]
        exact ne_base q.1)
      (by
        show ((L (base p.2) q.2 + 1 - base p.2 - 1 + base p.2 : ℝ) : Circ) ≠ _
        rw [back]
        exact ne_base q.2)
    have hderiv : tangentCoordChange (𝓡∂ 2) p q q = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def, fderivWithin_of_mem_nhds (range_mem_nhds hpos)]
      change fderiv ℝ (trans (base p.1) (base p.2) (base q.1) (base q.2)) _ = _
      rw [hs.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rw [hderiv, ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

/-- The empty type as a manifold of dimension `1`. -/
instance emptyCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Empty :=
  ChartedSpace.empty _ _

instance emptyManifoldSmooth :
    IsManifold (𝓡 1) ∞ Empty :=
  isManifold_of_contDiffOn _ _ _ fun e _ he ↦ (he : e ∈ (∅ : Set _)).elim

/-- The closed `1`-manifold with no points, which serves as the boundary of a closed surface. -/
def emptyManifold :
    HQFT.PointedClosedManifold.{0} 1 where
  M := Empty
  orientation := { sign := fun p ↦ p.elim, eventually_coherent := fun p ↦ p.elim }
  basepoints := ∅
  existsUnique_basepoint p := p.elim

lemma isClosedEmbedding_empty : IsClosedEmbedding (fun x : Empty ↦ (x.elim : Tor)) := by
  refine .of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (fun x ↦ x.elim) ?_
  intro s _
  rw [Set.eq_empty_of_isEmpty s, image_empty]
  exact isClosed_empty

lemma boundary_torus :
    (𝓡∂ 2).boundary Tor = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 ?_ hp
  have hlow := (mem_Ico.1 (L_mem (base p.1) p.1)).1
  rw [ModelWithCorners.IsInteriorPoint,
    interior_range_modelWithCornersEuclideanHalfSpace]
  show 0 < L (base p.1) p.1 + 1 - base p.1
  linarith

/-- The closed oriented surface `ℝ²/ℤ²`, regarded as a cobordism whose two ends are empty. -/
def torus :
    HQFT.Cobordism.{0} 1 where
  W := Tor
  chartedSpace := torusCharted
  isManifold := torusManifold
  orientation := torusOrientation
  base₀ := emptyManifold
  base₁ := emptyManifold
  incl₀ p := (p : Empty).elim
  incl₁ p := (p : Empty).elim
  isClosedEmbedding₀ :=
    isClosedEmbedding_empty
  isClosedEmbedding₁ :=
    isClosedEmbedding_empty
  contMDiff₀ p := (p : Empty).elim
  contMDiff₁ p := (p : Empty).elim
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨m, -⟩ _
    exact (m : Empty).elim
  range_union := by
    rw [Set.range_eq_empty_iff.2 (inferInstanceAs (IsEmpty Empty)),
      union_empty]
    exact boundary_torus.symm
  orientation₀ p := (p : Empty).elim
  orientation₁ p := (p : Empty).elim

lemma torus_boundary :
    torus.boundary = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x (⟨m, -⟩ | ⟨m, -⟩)
  all_goals exact (m : Empty).elim

lemma torus_boundaryBasepoints :
    torus.boundaryBasepoints = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x (⟨m, -, -⟩ | ⟨m, -, -⟩)
  all_goals exact (m : Empty).elim

lemma half_ne_zero : half ≠ 0 :=
  coe_ne_zero ⟨by norm_num, by norm_num⟩

/-- Removing `Γ` from the torus leaves the open square `(1/2, 3/2)²`. -/
lemma compl_G :
    Gᶜ = c2 half '' ball 0 1 := by
  rw [c2_ball]
  ext p
  simp only [G, not_or, mem_union, mem_compl_iff, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

lemma isPreconnected_compl_G :
    IsPreconnected Gᶜ := by
  have hball := (convex_ball (0 : Fin 2 → ℝ) 1).isPreconnected
  rw [compl_G]
  exact hball.image _ (continuous_c2 half).continuousOn

lemma connectedComponentIn_G {q : Tor} (hq : q ∉ G) :
    connectedComponentIn Gᶜ q = Gᶜ :=
  IsPreconnected.connectedComponentIn isPreconnected_compl_G hq

lemma zero_notMem_G :
    ((0 : Circ), (0 : Circ)) ∉ G := by
  intro hG
  rcases hG with h | h
  all_goals exact half_ne_zero (Eq.symm h)

/-- The homeomorphism between source and target given by a partial equivalence that is continuous
on its source and whose inverse is continuous on its target. -/
def homeomorphOf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : PartialEquiv X Y) (hφ : ContinuousOn φ φ.source)
    (hψ : ContinuousOn φ.symm φ.target) :
    φ.source ≃ₜ φ.target where
  toFun x := ⟨φ x, φ.map_source x.2⟩
  invFun y := ⟨φ.symm y, φ.map_target y.2⟩
  left_inv x := Subtype.ext (φ.left_inv x.2)
  right_inv y := Subtype.ext (φ.right_inv y.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hφ).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _

/-- A homeomorphism from the open unit square, i.e. the sup-norm ball of `ℝ²`, to the open
Euclidean unit disc. -/
def ballHomeomorph :
    ball (0 : Fin 2 → ℝ) 1 ≃ₜ
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.unitBall (E := Fin 2 → ℝ)).symm.trans <|
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm.trans <|
      Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin 2))

/-- A homeomorphism from the complement of `Γ` to the open disc. -/
def complHomeomorph :
    (Gᶜ : Set Tor) ≃ₜ
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.setCongr
    (show Gᶜ = (c2 half).target from
      compl_G.trans (c2 half).image_source_eq_target)).trans <|
    (homeomorphOf (c2 half)
      (continuous_c2 half).continuousOn (continuousOn_c2_symm half)).symm.trans
      ballHomeomorph

instance isGraph_G :
    IsGraph G where
  isEmpty_cell n hn := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (IsEmpty Empty)

instance finite_G :
    RelCWComplex.Finite G where
  eventually_isEmpty_cell :=
    Filter.eventually_atTop.2 ⟨2, fun k hk ↦ isGraph_G.isEmpty_cell k hk⟩
  finite_cell
    | 0 => (inferInstance : Finite Unit)
    | 1 => (inferInstance : Finite Bool)
    | _ + 2 => (inferInstance : Finite Empty)

lemma G_vertex (w : cell G 0) :
    map 0 w ![] = ((half, half) : Tor) := rfl

/-- The graph `Γ = {x = 1/2} ∪ {y = 1/2}` as a skeleton of the torus. It has a single vertex, of
valency 4, and two loops, and its complement is one open disc. -/
def skel : torus.Skeleton where
  carrier := G
  cwComplex := cwG
  isGraph := isGraph_G
  finite := finite_G
  valency_ne_zero v := by
    refine (ENat.card_ne_zero_iff_nonempty _).2
      ⟨⟨((true : cell G 1), true), ?_⟩⟩
    change (arc half ((-1 : Fin 1 → ℝ) 0), half) = ((half, half) : Tor)
    simp only [Pi.neg_apply, Pi.one_apply, arc_neg_one]
  component p hp := by
    left
    refine ⟨?_, ⟨(Homeomorph.setCongr (connectedComponentIn_G hp)).trans complHomeomorph⟩⟩
    rw [torus_boundary]
    exact disjoint_empty _
  boundary_vertex p _ hp := by
    rw [torus_boundary] at hp
    exact hp.elim
  disjoint_basepoints := by
    rw [torus_boundaryBasepoints]
    exact disjoint_empty _

/-- The torus with its grid CW structure `T`: the vertex `(0, 0)`, the edges `y = 0` and `x = 0`,
and a single face. -/
instance cwTorus :
    CWComplex (univ : Set torus.W) :=
  cwT

/-- The permutation exchanging the two edges. -/
def notEquiv : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

lemma skeleton_one :
    (skeleton (univ : Set torus.W) 1 : Set torus.W) =
      {q : Tor | q.1 = 0 ∨ q.2 = 0} := by
  rw [RelCWComplex.coe_skeletonLT]
  rw [empty_union]
  apply Set.ext
  intro q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn, i, hi⟩
    have hn2 : n < 2 := by
      have : (n : ℕ∞) < ((2 : ℕ) : ℕ∞) := by simpa [one_add_one_eq_two] using hn
      exact_mod_cast this
    match n, hn2, i, hi with
    | 0, _, i, hi =>
      have hq : q ∈ c0 0 '' closedBall 0 1 := hi
      rw [c0_closedBall] at hq
      exact Or.inl (congrArg Prod.fst hq)
    | 1, _, false, hi =>
      have hq : q ∈ cV 0 '' closedBall 0 1 := hi
      rw [cV_closedBall] at hq
      exact Or.inl hq
    | 1, _, true, hi =>
      have hq : q ∈ cH 0 '' closedBall 0 1 := hi
      rw [cH_closedBall] at hq
      exact Or.inr hq
  · rintro (hq | hq)
    · refine ⟨1, by norm_num,
        (false : cell (univ : Set torus.W) 1), ?_⟩
      show q ∈ cV 0 '' closedBall 0 1
      rw [cV_closedBall]
      exact hq
    · refine ⟨1, by norm_num,
        (true : cell (univ : Set torus.W) 1), ?_⟩
      show q ∈ cH 0 '' closedBall 0 1
      rw [cH_closedBall]
      exact hq

lemma half_mem_open2 :
    ((half, half) : Tor) ∈ c2 0 '' ball 0 1 := by
  have h := half_ne_zero
  rw [c2_ball]
  exact ⟨h, h⟩

lemma zero_mem_component {p : torus.W} (hp : p ∉ skel.carrier) :
    ((0 : Circ), (0 : Circ)) ∈
      connectedComponentIn (skel.carrierᶜ : Set torus.W) p := by
  have h0 := zero_notMem_G
  show ((0 : Circ), (0 : Circ)) ∈ connectedComponentIn (Gᶜ : Set Tor) p
  rw [connectedComponentIn_G hp]
  exact h0

lemma not_isFoot (v : cell skel.carrier 0) : ¬ skel.IsFoot v := by
  intro hfoot
  have hmem := hfoot.1
  rw [torus_boundary] at hmem
  exact hmem

/-- The skeleton `Γ` is dual to the CW structure `T` of the torus: its one vertex lies in the face
of `T`, and each edge of `T` is crossed by one loop of `Γ`. -/
theorem inhabitant_IsDualSkeleton :
    HQFT.Cobordism.Skeleton.IsDualSkeleton skel where
  vertex_mem := fun _ ↦
    Or.inl ⟨(), half_mem_open2⟩
  existsUnique_face := fun _ ↦
    ⟨(), half_mem_open2, fun _ _ ↦ rfl⟩
  existsUnique_boundary d hd := by
    rw [torus_boundary] at hd
    exact absurd (subset_empty_iff.1 hd) (RelCWComplex.openCell_nonempty 1 d).ne_empty
  dualEdge := by
    have covers : ∀ w : Tor, w ∈ c2 0 '' closedBall 0 1 := by
      intro w
      rw [c2_closedBall]
      trivial
    refine ⟨notEquiv, ?_⟩
    intro k
    match k with
    | false =>
      have corner : ((half, half) : Tor) ∈ cV half '' sphere 0 1 := by
        rw [cV_sphere]; rfl
      refine ⟨⟨(half, (0 : Circ)), ?_⟩, ?_,
        fun _ _ ↦ ⟨(half, half), corner, half_mem_open2⟩⟩
      · change (cV half '' closedBall 0 1) ∩ _ = _
        rw [cV_closedBall, skeleton_one]
        refine Set.Subset.antisymm ?_ ?_
        · rintro ⟨x, y⟩ ⟨hx, hy⟩
          have ex : x = half := hx
          have ey : x = 0 ∨ y = 0 := hy
          rcases ey with e | e
          · exact absurd (ex.symm.trans e) half_ne_zero
          · show ((x, y) : Tor) = (half, 0)
            exact Prod.ext ex e
        · exact singleton_subset_iff.2 ⟨rfl, Or.inr rfl⟩
      · intro w hw
        have onEdge : w ∈ cV half '' closedBall 0 1 := hw
        rw [cV_closedBall] at onEdge
        have ex : w.1 = half := onEdge
        have off : w.1 ≠ 0 := fun e ↦ half_ne_zero (ex.symm.trans e)
        by_cases ey : w.2 = 0
        · left
          show w ∈ cH 0 '' ball 0 1
          rw [cH_ball]
          exact ⟨off, ey⟩
        · right
          have inFace : w ∈ c2 0 '' ball 0 1 := by
            rw [c2_ball]
            exact ⟨off, ey⟩
          exact mem_iUnion₂.2 ⟨(), fun v _ ↦ covers v, inFace⟩
    | true =>
      have corner : ((half, half) : Tor) ∈ cH half '' sphere 0 1 := by
        rw [cH_sphere]; rfl
      refine ⟨⟨((0 : Circ), half), ?_⟩, ?_,
        fun _ _ ↦ ⟨(half, half), corner, half_mem_open2⟩⟩
      · change (cH half '' closedBall 0 1) ∩ _ = _
        rw [cH_closedBall, skeleton_one]
        refine Set.Subset.antisymm ?_ ?_
        · rintro ⟨x, y⟩ ⟨hy, hx⟩
          have ey : y = half := hy
          have ex : x = 0 ∨ y = 0 := hx
          rcases ex with e | e
          · show ((x, y) : Tor) = (0, half)
            exact Prod.ext e ey
          · exact absurd (ey.symm.trans e) half_ne_zero
        · exact singleton_subset_iff.2 ⟨rfl, Or.inl rfl⟩
      · intro w hw
        have onEdge : w ∈ cH half '' closedBall 0 1 := hw
        rw [cH_closedBall] at onEdge
        have ey : w.2 = half := onEdge
        have off : w.2 ≠ 0 := fun e ↦ half_ne_zero (ey.symm.trans e)
        by_cases ex : w.1 = 0
        · left
          show w ∈ cV 0 '' ball 0 1
          rw [cV_ball]
          exact ⟨ex, off⟩
        · right
          have inFace : w ∈ c2 0 '' ball 0 1 := by
            rw [c2_ball]
            exact ⟨ex, off⟩
          exact mem_iUnion₂.2 ⟨(), fun v _ ↦ covers v, inFace⟩
  existsUnique_vertex := fun _ hout ↦
    ⟨(), zero_mem_component hout, fun _ _ ↦ rfl⟩

/-- Conversely, `T` is a CW decomposition dual to `Γ`: its vertex `(0, 0)` lies in the disc
`W \ Γ`, each of its edges meets exactly one loop of `Γ`, in a single point, and its face contains
the vertex of `Γ`. -/
theorem inhabitant_IsDualDecomposition :
    HQFT.Cobordism.Skeleton.IsDualDecomposition skel where
  vertex_not_mem _ := zero_notMem_G
  existsUnique_vertex := fun _ hout ↦
    ⟨(), zero_mem_component hout, fun _ _ ↦ rfl⟩
  vertex_mem_boundary _ w hw := by rw [torus_boundary] at hw; exact hw.elim
  vertex_eq_basepoint _ w hw := by rw [torus_boundaryBasepoints] at hw; exact hw.elim
  dualEdge := by
    refine ⟨notEquiv, ?_⟩
    intro k
    match k with
    | false =>
      have cross : (((0 : Circ), half) : Tor) ∈ cH half '' ball 0 1 := by
        rw [cH_ball]
        exact ⟨half_ne_zero.symm, rfl⟩
      refine ⟨((0 : Circ), half), ?_, ?_, fun _ ↦ cross⟩
      · change (cV 0 '' closedBall 0 1) ∩ G = _
        rw [cV_closedBall]
        refine Set.Subset.antisymm ?_ ?_
        · rintro ⟨x, y⟩ ⟨hx, hG⟩
          have ex : x = 0 := hx
          have eG : y = half ∨ x = half := hG
          rcases eG with e | e
          · show ((x, y) : Tor) = (0, half)
            exact Prod.ext ex e
          · exact absurd (e.symm.trans ex) half_ne_zero
        · exact singleton_subset_iff.2 ⟨rfl, Or.inl rfl⟩
      · rintro ⟨w, hw, _⟩
        exact absurd hw (not_isFoot w)
    | true =>
      have cross : ((half, (0 : Circ)) : Tor) ∈ cV half '' ball 0 1 := by
        rw [cV_ball]
        exact ⟨rfl, half_ne_zero.symm⟩
      refine ⟨(half, (0 : Circ)), ?_, ?_, fun _ ↦ cross⟩
      · change (cH 0 '' closedBall 0 1) ∩ G = _
        rw [cH_closedBall]
        refine Set.Subset.antisymm ?_ ?_
        · rintro ⟨x, y⟩ ⟨hy, hG⟩
          have ey : y = 0 := hy
          have eG : y = half ∨ x = half := hG
          rcases eG with e | e
          · exact absurd (e.symm.trans ey) half_ne_zero
          · show ((x, y) : Tor) = (half, 0)
            exact Prod.ext e ey
        · exact singleton_subset_iff.2 ⟨rfl, Or.inr rfl⟩
      · rintro ⟨w, hw, _⟩
        exact absurd hw (not_isFoot w)
  existsUnique_face := fun _ ↦
    ⟨(), ⟨not_isFoot _, half_mem_open2⟩, fun _ _ ↦ rfl⟩
  exists_face := fun _ _ ↦
    ⟨(), half_mem_open2⟩

/-- For `0 ≤ l < r ≤ 1`, the affine parametrisation `t ↦ l + (t + 1)/2 · (r - l)` by `(-1, 1)` of
the open segment from `l` to `r` in `ℝ/ℤ`. -/
def seg (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    PartialEquiv ℝ Circ where
  toFun t := ((l + (t + 1) / 2 * (r - l) : ℝ) : Circ)
  invFun u := 2 * (lift u - l) / (r - l) - 1
  source := Ioo (-1) 1
  target := {u | lift u ∈ Ioo l r}
  map_source' t ht := by
    have width : 0 < r - l := sub_pos.2 hlr
    have lo : 0 < (t + 1) / 2 * (r - l) := mul_pos (by linarith [ht.1]) width
    have hi : (t + 1) / 2 * (r - l) < r - l := by
      nlinarith [mul_pos width (sub_pos.2 ht.2)]
    have e : lift ((l + (t + 1) / 2 * (r - l) : ℝ) : Circ) = l + (t + 1) / 2 * (r - l) :=
      lift_coe ⟨by linarith, by linarith⟩
    show lift ((l + (t + 1) / 2 * (r - l) : ℝ) : Circ) ∈ Ioo l r
    rw [e]
    exact ⟨by linarith, by linarith⟩
  map_target' u hu := by
    have inside : lift u ∈ Ioo l r := hu
    have width : 0 < r - l := sub_pos.2 hlr
    have lo : 0 < (lift u - l) / (r - l) := div_pos (sub_pos.2 inside.1) width
    have hi : (lift u - l) / (r - l) < 1 := (div_lt_one width).2 (by linarith [inside.2])
    show 2 * (lift u - l) / (r - l) - 1 ∈ Ioo (-1 : ℝ) 1
    rw [mul_div_assoc]
    exact ⟨by linarith, by linarith⟩
  left_inv' t ht := by
    have width : 0 < r - l := sub_pos.2 hlr
    have lo : 0 < (t + 1) / 2 * (r - l) := mul_pos (by linarith [ht.1]) width
    have hi : (t + 1) / 2 * (r - l) < r - l := by
      nlinarith [mul_pos width (sub_pos.2 ht.2)]
    have e : lift ((l + (t + 1) / 2 * (r - l) : ℝ) : Circ) = l + (t + 1) / 2 * (r - l) :=
      lift_coe ⟨by linarith, by linarith⟩
    show 2 * (lift ((l + (t + 1) / 2 * (r - l) : ℝ) : Circ) - l) / (r - l) - 1 = t
    rw [e]
    have nonzero : r - l ≠ 0 := width.ne'
    field_simp
    ring
  right_inv' u _ := by
    have nonzero : r - l ≠ 0 := (sub_pos.2 hlr).ne'
    have back : l + (2 * (lift u - l) / (r - l) - 1 + 1) / 2 * (r - l) = lift u := by
      field_simp
      ring
    show ((l + (2 * (lift u - l) / (r - l) - 1 + 1) / 2 * (r - l) : ℝ) : Circ) = u
    rw [back, coe_lift]

section seg

variable {l r : ℝ} {hl : 0 ≤ l}
  {hlr : l < r} {hr : r ≤ 1}

lemma seg_apply (t : ℝ) :
    seg l r hl hlr hr t = ((l + (t + 1) / 2 * (r - l) : ℝ) : Circ) := rfl

lemma seg_neg_one :
    seg l r hl hlr hr (-1) = ((l : ℝ) : Circ) := by
  have e : l + (-1 + 1) / 2 * (r - l) = l := by ring
  rw [seg_apply, e]

lemma seg_one :
    seg l r hl hlr hr 1 = ((r : ℝ) : Circ) := by
  have e : l + (1 + 1) / 2 * (r - l) = r := by ring
  rw [seg_apply, e]

lemma continuous_seg : Continuous (seg l r hl hlr hr) := by
  have affine : Continuous fun t : ℝ ↦ l + (t + 1) / 2 * (r - l) := by fun_prop
  exact (AddCircle.continuous_mk' 1).comp affine

lemma continuousOn_seg_symm :
    ContinuousOn (seg l r hl hlr hr).symm
      (seg l r hl hlr hr).target := by
  intro u hu
  have inside : lift u ∈ Ioo l r := hu
  have nonzero : u ≠ 0 := by
    intro hu0
    have e : lift ((0 : ℝ) : Circ) = 0 := lift_coe ⟨le_rfl, one_pos⟩
    rw [AddCircle.coe_zero] at e
    have e' : lift u = 0 := (congrArg lift hu0).trans e
    linarith [inside.1]
  have inner : ContinuousAt (fun w : Circ ↦ lift w - l) u :=
    (continuousAt_lift nonzero).sub continuousAt_const
  have outer : ContinuousAt (fun w : Circ ↦ 2 * (lift w - l) / (r - l) - 1) u :=
    ((continuousAt_const.mul inner).div_const _).sub continuousAt_const
  exact outer.continuousWithinAt

end seg

/-- The first half `[0, 1/2]` of the circle `ℝ/ℤ`. -/
abbrev sA : PartialEquiv ℝ Circ :=
  seg 0 (1 / 2) le_rfl (by norm_num) (by norm_num)

/-- The second half `[1/2, 1]` of the circle `ℝ/ℤ`. -/
abbrev sB : PartialEquiv ℝ Circ :=
  seg (1 / 2) 1 (by norm_num) (by norm_num) le_rfl

/-- The edge `s ↦ (φ (s 0), 0)`, lying on the horizontal circle `y = 0`. -/
def hEdge (φ : PartialEquiv ℝ Circ)
    (hφ : φ.source = Ioo (-1) 1) :
    PartialEquiv (Fin 1 → ℝ) Tor where
  toFun u := (φ (u 0), 0)
  invFun q := fun _ ↦ φ.symm q.1
  source := ball 0 1
  target := {q | q.1 ∈ φ.target ∧ q.2 = 0}
  map_source' u hu := by
    have h : u 0 ∈ φ.source := by
      rw [hφ]
      exact mem_ball_one.1 hu
    exact ⟨φ.map_source h, rfl⟩
  map_target' q hq := mem_ball_one.2 (hφ ▸ φ.map_target hq.1)
  left_inv' u hu := by
    have h : u 0 ∈ φ.source := by
      rw [hφ]
      exact mem_ball_one.1 hu
    funext k
    rw [Subsingleton.elim k 0]
    exact φ.left_inv h
  right_inv' q hq := Prod.ext (φ.right_inv hq.1) hq.2.symm

/-- The diagonal edge `s ↦ ((s + 1)/4, (s + 1)/2)`, running from `(0, 0)` to
`(1/2, 1) = (1/2, 0)`. -/
def dEdge :
    PartialEquiv (Fin 1 → ℝ) Tor where
  toFun u := (sA (u 0), arc 0 (u 0))
  invFun q := fun _ ↦ (arc 0).symm q.2
  source := ball 0 1
  target := {q | q.2 ≠ 0 ∧ q.1 = sA ((arc 0).symm q.2)}
  map_source' u hu := by
    have h := mem_ball_one.1 hu
    refine ⟨(arc 0).map_source h, ?_⟩
    show sA (u 0) = sA ((arc 0).symm (arc 0 (u 0)))
    rw [(arc 0).left_inv h]
  map_target' q hq := mem_ball_one.2 ((arc 0).map_target hq.1)
  left_inv' u hu := by
    have h := mem_ball_one.1 hu
    funext k
    rw [Subsingleton.elim k 0]
    exact (arc 0).left_inv h
  right_inv' q hq := Prod.ext hq.2.symm ((arc 0).right_inv hq.1)

/-- The two-cell `s ↦ ((s₀ + 1)/2 + (s₁ + 1)/4, (s₁ + 1)/2)`, whose image is the complement of the
graph. -/
def face :
    PartialEquiv (Fin 2 → ℝ) Tor where
  toFun u := (arc (sA (u 1)) (u 0), arc 0 (u 1))
  invFun q := ![(arc (sA ((arc 0).symm q.2))).symm q.1, (arc 0).symm q.2]
  source := ball 0 1
  target := {q | q.2 ≠ 0 ∧ q.1 ≠ sA ((arc 0).symm q.2)}
  map_source' u hu := by
    have ⟨hu0, hu1⟩ := mem_ball_two.1 hu
    refine ⟨(arc 0).map_source hu1, ?_⟩
    show arc (sA (u 1)) (u 0) ≠ sA ((arc 0).symm (arc 0 (u 1)))
    rw [(arc 0).left_inv hu1]
    exact (arc _).map_source hu0
  map_target' q hq := mem_ball_two.2 ⟨(arc _).map_target hq.2, (arc 0).map_target hq.1⟩
  left_inv' u hu := by
    have ⟨hu0, hu1⟩ := mem_ball_two.1 hu
    funext k
    fin_cases k
    · show (arc (sA ((arc 0).symm (arc 0 (u 1))))).symm (arc (sA (u 1)) (u 0)) = u 0
      rw [(arc 0).left_inv hu1]
      exact (arc _).left_inv hu0
    · exact (arc 0).left_inv hu1
  right_inv' q hq := Prod.ext ((arc (sA ((arc 0).symm q.2))).right_inv hq.2)
    ((arc 0).right_inv hq.1)

lemma continuous_face :
    Continuous face := by
  have second : Continuous fun u : Fin 2 → ℝ ↦ u 1 := continuous_apply 1
  have height : Continuous fun u : Fin 2 → ℝ ↦ arc 0 (u 1) :=
    (continuous_arc 0).comp second
  have start : Continuous fun u : Fin 2 → ℝ ↦ sA (u 1) :=
    continuous_seg.comp second
  have affine : Continuous fun u : Fin 2 → ℝ ↦ (u 0 + 1) / 2 := by fun_prop
  have turn : Continuous fun u : Fin 2 → ℝ ↦ (((u 0 + 1) / 2 : ℝ) : Circ) :=
    (AddCircle.continuous_mk' 1).comp affine
  exact (turn.add start).prodMk height

lemma continuousAt_arc_symm {x : Circ} (hx : x ≠ 0) : ContinuousAt (arc 0).symm x := by
  refine (continuousOn_arc_symm 0).continuousAt ?_
  exact isOpen_compl_singleton.mem_nhds hx

lemma continuousOn_face_symm :
    ContinuousOn face.symm face.target := by
  refine continuousOn_pi.2 ?_
  intro k
  fin_cases k
  · intro q hq
    have hd : ContinuousAt (fun z : Tor ↦ z.1 - sA ((arc 0).symm z.2)) q :=
      continuous_fst.continuousAt.sub
        (continuous_seg.continuousAt.comp
          ((continuousAt_arc_symm hq.1).comp continuous_snd.continuousAt))
    have hl : ContinuousAt (fun z : Tor ↦ lift (z.1 - sA ((arc 0).symm z.2))) q :=
      ContinuousAt.comp (f := fun z : Tor ↦ z.1 - sA ((arc 0).symm z.2))
        (continuousAt_lift (sub_ne_zero.2 hq.2)) hd
    have total :
        ContinuousAt (fun z : Tor ↦ 2 * lift (z.1 - sA ((arc 0).symm z.2)) - 1) q :=
      (continuousAt_const.mul hl).sub continuousAt_const
    exact total.continuousWithinAt
  · exact (continuousOn_arc_symm 0).comp continuous_snd.continuousOn fun _ hq ↦ hq.1

/-- The zero-cell at the point `q`. -/
def pt (q : Tor) :
    PartialEquiv (Fin 0 → ℝ) Tor where
  toFun _ := q
  invFun _ := 0
  source := ball 0 1
  target := {q}
  map_source' _ _ := rfl
  map_target' _ _ := Metric.mem_ball_self one_pos
  left_inv' u _ := Subsingleton.elim _ u
  right_inv' _ hw := hw.symm

/-- The vertices of the graph: `(0, 0)` and `(1/2, 0)`. -/
def vpt : Fin 2 → Tor :=
  ![(0, 0), (half, 0)]

lemma lift_zero : lift 0 = 0 := by
  have e : lift ((0 : ℝ) : Circ) = 0 := lift_coe ⟨le_rfl, one_pos⟩
  rwa [AddCircle.coe_zero] at e

lemma lift_half :
    lift half = 1 / 2 :=
  lift_coe ⟨by norm_num, by norm_num⟩

lemma vpt_injective :
    Function.Injective vpt := by
  intro i j hij
  have hfst := congrArg Prod.fst hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (half_ne_zero hfst.symm).elim
  · exact (half_ne_zero hfst).elim
  · rfl

/-- The edges of the graph: the two halves of `y = 0`, then the diagonal one. -/
def EMap : Fin 3 → PartialEquiv (Fin 1 → ℝ) Tor :=
  ![hEdge sA rfl, hEdge sB rfl, dEdge]

/-- The index of the vertex at which the edge `k` starts (`true`, parameter `-1`) or ends
(`false`, parameter `1`). -/
def endV (k : Fin 3) (start : Bool) : Fin 2 :=
  cond start (![0, 1, 0] k) (![1, 0, 1] k)

lemma EMap_neg_one (k : Fin 3) :
    EMap k (-1) = vpt (endV k true) := by
  have coord : (-1 : Fin 1 → ℝ) 0 = -1 := by
    rw [Pi.neg_apply, Pi.one_apply]
  have hA : sA ((-1 : Fin 1 → ℝ) 0) = 0 := by
    rw [coord, seg_neg_one, AddCircle.coe_zero]
  have hB : sB ((-1 : Fin 1 → ℝ) 0) = half := by
    rw [coord]
    exact seg_neg_one
  have hD : arc 0 ((-1 : Fin 1 → ℝ) 0) = 0 := by
    rw [coord, arc_neg_one]
  fin_cases k
  · change ((sA ((-1 : Fin 1 → ℝ) 0), 0) : Tor) = (0, 0)
    exact Prod.ext hA rfl
  · change ((sB ((-1 : Fin 1 → ℝ) 0), 0) : Tor) = (half, 0)
    exact Prod.ext hB rfl
  · change ((sA ((-1 : Fin 1 → ℝ) 0), arc 0 ((-1 : Fin 1 → ℝ) 0)) : Tor) = (0, 0)
    exact Prod.ext hA hD

lemma EMap_one (k : Fin 3) :
    EMap k 1 = vpt (endV k false) := by
  have coord : (1 : Fin 1 → ℝ) 0 = 1 := by
    rw [Pi.one_apply]
  have hA : sA ((1 : Fin 1 → ℝ) 0) = half := by
    rw [coord]
    exact seg_one
  have hB : sB ((1 : Fin 1 → ℝ) 0) = 0 := by
    rw [coord, seg_one, AddCircle.coe_period]
  have hD : arc 0 ((1 : Fin 1 → ℝ) 0) = 0 := by
    rw [coord, arc_one]
  fin_cases k
  · change ((sA ((1 : Fin 1 → ℝ) 0), 0) : Tor) = (half, 0)
    exact Prod.ext hA rfl
  · change ((sB ((1 : Fin 1 → ℝ) 0), 0) : Tor) = (0, 0)
    exact Prod.ext hB rfl
  · change ((sA ((1 : Fin 1 → ℝ) 0), arc 0 ((1 : Fin 1 → ℝ) 0)) : Tor) = (half, 0)
    exact Prod.ext hA hD

lemma EMap_source (j : Fin 3) : (EMap j).source = ball 0 1 := by
  fin_cases j <;> rfl

lemma continuous_EMap (k : Fin 3) :
    Continuous (EMap k) := by
  fin_cases k
  exacts [(continuous_seg.comp (continuous_apply 0)).prodMk continuous_const,
    (continuous_seg.comp (continuous_apply 0)).prodMk continuous_const,
    (continuous_seg.comp (continuous_apply 0)).prodMk
      ((continuous_arc 0).comp (continuous_apply 0))]

lemma continuousOn_EMap_symm (k : Fin 3) :
    ContinuousOn (EMap k).symm (EMap k).target := by
  fin_cases k
  · exact continuousOn_pi.2 fun _ ↦
      continuousOn_seg_symm.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
  · exact continuousOn_pi.2 fun _ ↦
      continuousOn_seg_symm.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
  · exact continuousOn_pi.2 fun _ ↦
      (continuousOn_arc_symm 0).comp continuous_snd.continuousOn fun _ hq ↦ hq.1

/-- The cells of the theta graph, by dimension: two vertices and three edges. -/
def HCell : ℕ → Type
  | 0 => Fin 2
  | 1 => Fin 3
  | _ + 2 => Empty

/-- The characteristic map of each cell of the theta graph. -/
def HMap :
    (k : ℕ) → HCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, v => pt (vpt v)
  | 1, k => EMap k
  | _ + 2, c => Empty.elim c

/-- The underlying set of the theta graph: the slanted arc together with the circle `y = 0`. -/
def H : Set Tor := {q | q.2 = 0} ∪ {q | q.1 = sA ((arc 0).symm q.2)}

open _root_.Classical in
/-- A number telling the open cells of the theta graph apart; points off the circle `y = 0`, on
the slanted edge or in the face, get `4`. -/
def hcode (q : Tor) : ℕ :=
  if q.2 = 0 then
    (if lift q.1 = 0 then 0 else if lift q.1 = 1 / 2 then 1 else if lift q.1 < 1 / 2 then 2 else 3)
  else 4

/-- The number attached to a cell: vertices first, then edges. -/
def hidx : (Σ n, HCell n) → ℕ
  | ⟨0, v⟩ => (show Fin 2 from v).val
  | ⟨1, k⟩ => 2 + (show Fin 3 from k).val
  | ⟨_ + 2, c⟩ => Empty.elim c

lemma hidx_injective :
    Function.Injective hidx := by
  rintro ⟨n, a⟩ ⟨m, b⟩ h
  match n, a, m, b, h with
  | 0, a, 0, b, h =>
    obtain rfl : a = b := Fin.ext (n := 2) h
    rfl
  | 1, a, 1, b, h =>
    obtain rfl : a = b := Fin.ext (n := 3) (Nat.add_left_cancel h)
    rfl
  | 0, a, 1, b, h =>
    have hlt : Fin.val (n := 2) a < 2 := Fin.isLt (n := 2) a
    have heq : Fin.val (n := 2) a = 2 + Fin.val (n := 3) b := h
    omega
  | 1, a, 0, b, h =>
    have hlt : Fin.val (n := 2) b < 2 := Fin.isLt (n := 2) b
    have heq : 2 + Fin.val (n := 3) a = Fin.val (n := 2) b := h
    omega
  | _ + 2, c, _, _, _ => exact c.elim
  | _, _, _ + 2, c, _ => exact c.elim

lemma hcode_vpt (k : Fin 2) :
    hcode (vpt k) = k := by
  have hhalf : lift half ≠ 0 := by
    rw [lift_half]
    norm_num
  fin_cases k
  · change hcode ((0, 0) : Tor) = 0
    unfold hcode
    rw [if_pos rfl, if_pos lift_zero]
  · change hcode ((half, 0) : Tor) = 1
    unfold hcode
    rw [if_pos rfl, if_neg hhalf, if_pos lift_half]

lemma hcode_EMap (k : Fin 3) {u : Fin 1 → ℝ}
    (hu : u ∈ ball 0 1) :
    hcode (EMap k u) = 2 + k := by
  fin_cases k
  · obtain ⟨hx, hy⟩ : lift (EMap 0 u).1 ∈ Ioo (0 : ℝ) (1 / 2) ∧ (EMap 0 u).2 = 0 :=
      (EMap 0).map_source (x := u) hu
    change hcode (EMap 0 u) = 2
    unfold hcode
    rw [if_pos hy, if_neg hx.1.ne', if_neg hx.2.ne, if_pos hx.2]
  · obtain ⟨hx, hy⟩ : lift (EMap 1 u).1 ∈ Ioo (1 / 2 : ℝ) 1 ∧ (EMap 1 u).2 = 0 :=
      (EMap 1).map_source (x := u) hu
    have hpos : 0 < lift (EMap 1 u).1 := by linarith [hx.1]
    change hcode (EMap 1 u) = 3
    unfold hcode
    rw [if_pos hy, if_neg hpos.ne', if_neg hx.1.ne', if_neg hx.1.not_gt]
  · have hy : (EMap 2 u).2 ≠ 0 := ((EMap 2).map_source (x := u) hu).1
    change hcode (EMap 2 u) = 4
    unfold hcode
    rw [if_neg hy]

lemma hcode_eq :
    ∀ τ : Σ k, HCell k, ∀ q ∈ HMap τ.1 τ.2 '' ball 0 1,
      hcode q = hidx τ
  | ⟨0, v⟩, _, ⟨_, _, rfl⟩ => hcode_vpt v
  | ⟨1, k⟩, _, ⟨_, hmem, rfl⟩ => hcode_EMap k hmem
  | ⟨_ + 2, c⟩, _, _ => c.elim

lemma mem_closed_of_snd {q : Tor} (hq : q.2 = 0) :
    q ∈ ⋃ (k : ℕ) (c : HCell k), HMap k c '' closedBall 0 1 := by
  obtain ⟨hl, hu⟩ := lift_mem q.1
  rcases lt_or_ge (lift q.1) (1 / 2) with h | h
  · have e : (0 : ℝ) + (4 * lift q.1 - 1 + 1) / 2 * (1 / 2 - 0) = lift q.1 := by ring
    refine mem_iUnion₂.2 ⟨1, ((0 : Fin 3) : HCell 1), fun _ ↦ 4 * lift q.1 - 1,
      mem_closedBall_one.2 ⟨by linarith, by linarith⟩, Prod.ext ?_ hq.symm⟩
    change ((0 + (4 * lift q.1 - 1 + 1) / 2 * (1 / 2 - 0) : ℝ) : Circ) = q.1
    rw [e, coe_lift]
  · have e : (1 / 2 : ℝ) + (4 * lift q.1 - 3 + 1) / 2 * (1 - 1 / 2) = lift q.1 := by ring
    refine mem_iUnion₂.2 ⟨1, ((1 : Fin 3) : HCell 1), fun _ ↦ 4 * lift q.1 - 3,
      mem_closedBall_one.2 ⟨by linarith, by linarith⟩, Prod.ext ?_ hq.symm⟩
    change ((1 / 2 + (4 * lift q.1 - 3 + 1) / 2 * (1 - 1 / 2) : ℝ) : Circ) = q.1
    rw [e, coe_lift]

lemma EMap_mem_H (k : Fin 3) {u : Fin 1 → ℝ}
    (hu : u ∈ closedBall 0 1) :
    EMap k u ∈ H := by
  have hI := mem_closedBall_one.1 hu
  fin_cases k
  · left; rfl
  · left; rfl
  · by_cases h : arc 0 (u 0) = 0
    · left
      change arc 0 (u 0) = 0
      exact h
    · obtain ⟨hl, hr⟩ := not_or.1 (mt (arc_mem_iff hI).2 h)
      have hmem : u 0 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hI.1 (Ne.symm hl), lt_of_le_of_ne hI.2 hr⟩
      right
      change sA (u 0) = sA ((arc 0).symm (arc 0 (u 0)))
      rw [(arc 0).left_inv hmem]

lemma vpt_snd (i : Fin 2) : (vpt i).2 = 0 := by
  match i with
  | 0 => rfl
  | 1 => rfl

lemma union_H :
    ⋃ (k : ℕ) (c : HCell k), HMap k c '' closedBall 0 1 = H := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun n c ↦ ?_
    match n, c with
    | 0, v =>
      rintro _ ⟨_, -, rfl⟩
      exact Or.inl (vpt_snd v)
    | 1, k =>
      rintro _ ⟨_, hmem, rfl⟩
      exact EMap_mem_H k hmem
    | _ + 2, c => exact c.elim
  · rintro q (hq | hq)
    · exact mem_closed_of_snd hq
    · have hx : q.1 = sA ((arc 0).symm q.2) := hq
      by_cases hy : q.2 = 0
      · exact mem_closed_of_snd hy
      · have hr := (arc 0).map_target (x := q.2) hy
        refine mem_iUnion₂.2 ⟨1, ((2 : Fin 3) : HCell 1),
          fun _ ↦ (arc 0).symm q.2,
          mem_closedBall_one.2 (Ioo_subset_Icc_self hr), Prod.ext hx.symm ?_⟩
        exact (arc 0).right_inv (x := q.2) hy

/-- The theta graph as a finite CW complex. -/
instance cwH : CWComplex H :=
  CWComplex.mkFinite H HCell HMap
    (Filter.eventually_atTop.2 ⟨2, fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun
      | 0 => inferInstanceAs (_root_.Finite (Fin 2))
      | 1 => inferInstanceAs (_root_.Finite (Fin 3))
      | _ + 2 => inferInstanceAs (_root_.Finite Empty))
    (fun
      | 0, _ => rfl
      | 1, k => EMap_source k
      | _ + 2, c => c.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, k => (continuous_EMap k).continuousOn
      | _ + 2, c => c.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, k => continuousOn_EMap_symm k
      | _ + 2, c => c.elim)
    (fun σ _ τ _ hne ↦ Set.disjoint_left.2 fun q hσ hτ ↦
      hne (hidx_injective ((hcode_eq σ q hσ).symm.trans (hcode_eq τ q hτ))))
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]
        exact mapsTo_empty _ _
      | 1, k => fun u hu ↦ by
        obtain ⟨v, hv⟩ : ∃ v, HMap 1 k u = vpt v := by
          obtain hend | hend := mem_sphere_one.1 hu
          · have hu1 : u = -1 := funext fun l ↦ by rw [Subsingleton.elim l 0, hend]; rfl
            rw [hu1]
            exact ⟨_, EMap_neg_one k⟩
          · have hu1 : u = 1 := funext fun l ↦ by rw [Subsingleton.elim l 0, hend]; rfl
            rw [hu1]
            exact ⟨_, EMap_one k⟩
        rw [hv]
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨v, ⟨0, mem_closedBall_self zero_le_one,
          rfl⟩⟩⟩
      | _ + 2, c => c.elim)
    union_H

instance isGraph_H :
    IsGraph H where
  isEmpty_cell m hm := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm]
    exact inferInstanceAs (IsEmpty Empty)

instance finite_H :
    RelCWComplex.Finite H where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun m hm ↦ isGraph_H.isEmpty_cell m hm⟩
  finite_cell
    | 0 => (inferInstance : Finite (Fin 2))
    | 1 => (inferInstance : Finite (Fin 3))
    | _ + 2 => (inferInstance : Finite Empty)

lemma src_H (η : OrientedEdge H) :
    (η.src : Tor) = vpt (endV η.1 η.2) := by
  rcases η with ⟨k, _ | _⟩
  · exact EMap_one k
  · exact EMap_neg_one k

lemma card_endV (w : Fin 2) :
    ENat.card {z : Fin 3 × Bool // endV z.1 z.2 = w} = 3 := by
  have key : Fintype.card {z : Fin 3 × Bool // endV z.1 z.2 = w} = 3 := by
    fin_cases w <;> decide
  rw [ENat.card_eq_coe_fintype_card, key]
  rfl

/-- Three edge ends meet at every vertex of the theta graph. -/
lemma valency_H (w : cell H 0) :
    valency w = 3 := by
  have ends : {ε : OrientedEdge H // (ε.src : Tor) = map 0 w ![]} ≃
      {z : Fin 3 × Bool // endV z.1 z.2 = w} :=
    Equiv.subtypeEquiv (Equiv.refl (Fin 3 × Bool)) fun η ↦ by
      rw [src_H]
      exact vpt_injective.eq_iff
  exact (ENat.card_congr ends).trans (card_endV w)

lemma compl_H :
    Hᶜ = face.target := by
  refine Set.ext fun q ↦ ?_
  change ¬(q.2 = 0 ∨ q.1 = sA ((arc 0).symm q.2)) ↔
    q.2 ≠ 0 ∧ q.1 ≠ sA ((arc 0).symm q.2)
  exact not_or

lemma connectedComponentIn_H {y : Tor} (hy : y ∉ H) :
    connectedComponentIn Hᶜ y = Hᶜ := by
  have himg := (convex_ball (0 : Fin 2 → ℝ) 1).isPreconnected.image _
    continuous_face.continuousOn
  have whole : face '' ball 0 1 = Hᶜ :=
    face.image_source_eq_target.trans compl_H.symm
  have hconn : IsPreconnected Hᶜ := by
    rw [← whole]
    exact himg
  exact hconn.connectedComponentIn hy

/-- Removing the theta graph from the torus leaves an open disc. -/
def complHomeomorphH :
    (Hᶜ : Set Tor) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Homeomorph.trans (Homeomorph.setCongr compl_H) <|
    (homeomorphOf face continuous_face.continuousOn
      continuousOn_face_symm).symm.trans ballHomeomorph

/-- The skeleton of the torus given by the theta graph: three edges joining the trivalent vertices
`(0, 0)` and `(1/2, 0)`, with a single open disc as complement. -/
def skelTheta :
    torus.Skeleton where
  carrier := H
  cwComplex := cwH
  isGraph := isGraph_H
  finite := finite_H
  valency_ne_zero w := (valency_H w).trans_ne (by decide)
  component y hy := by
    left
    refine ⟨?_, ⟨?_⟩⟩
    · rw [torus_boundary]
      exact disjoint_empty _
    · exact (Homeomorph.setCongr (connectedComponentIn_H hy)).trans complHomeomorphH
  boundary_vertex y _ hy := by
    rw [torus_boundary] at hy
    exact hy.elim
  disjoint_basepoints := by
    rw [torus_boundaryBasepoints]
    exact disjoint_empty _

/-- The theta graph is trivalent as a skeleton of the torus. The torus has no boundary, so both
vertices are interior, each of valency `3`, and there are no legs. -/
theorem inhabitant_IsTrivalent :
    HQFT.Cobordism.Skeleton.IsTrivalent skelTheta where
  valency_eq w _ := valency_H w
  exists_interior :=
    ⟨((0 : Fin 2) : cell H 0),
      by
        rw [torus_boundary]
        exact notMem_empty _,
      fun _ ⟨w, hw, _⟩ ↦ by
        have hb := hw.1
        rw [torus_boundary] at hb
        exact hb.elim⟩

end QT.Witnesses.Topology.CWComplex.Classical.SurfaceSkeleton
