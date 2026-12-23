import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.AlgebraicTopology.HQFT.Lattice.Sanity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set Metric Topology
open Manifold Topology.CWComplex Filter HQFT
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.HQFT.Lattice

instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

/-- The circle `ℝ/ℤ`, that is, the additive circle whose period is one. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The torus `ℝ²/ℤ²`, taken to be the product of two copies of `ℝ/ℤ`. -/
abbrev Tor := Circ × Circ

/-- The unique real number in `[0, 1)` representing a given class in `ℝ/ℤ`. -/
def lift (z : Circ) : ℝ :=
  (AddCircle.equivIco 1 0 z : ℝ)

theorem lift_mem (z : Circ) :
    lift z ∈ Ico (0 : ℝ) 1 := by
  have key : lift z ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 z).2
  exact ⟨key.1, key.2.trans_eq (zero_add 1)⟩

theorem coe_lift (z : Circ) :
    ((lift z : ℝ) : Circ) = z :=
  AddCircle.coe_equivIco

theorem lift_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    lift t = t := by
  refine AddCircle.equivIco_coe_of_mem ?_
  rwa [zero_add]

theorem lift_pos {z : Circ} (hz : z ≠ 0) :
    0 < lift z := by
  refine lt_of_le_of_ne (lift_mem z).1 fun h0 ↦ hz ?_
  calc z = ((lift z : ℝ) : Circ) := (coe_lift z).symm
    _ = ((0 : ℝ) : Circ) := by rw [← h0]
    _ = 0 := by simp

theorem continuousAt_lift {z : Circ} (hz : z ≠ 0) :
    ContinuousAt lift z := by
  refine continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 ?_)
  simpa using hz

theorem coe_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : Circ) ≠ 0 := by
  have hIco : t ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self ht
  exact fun h0 ↦ ht.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hIco).1 h0)

/-- The map `t ↦ (t + 1)/2 + a` from `[-1, 1]` to `ℝ/ℤ`. It goes once around the circle,
starting and ending at `a`. -/
def arc (a : Circ) : PartialEquiv ℝ Circ where
  toFun t := (((t + 1) / 2 : ℝ) : Circ) + a
  invFun z := 2 * lift (z - a) - 1
  source := Ioo (-1) 1
  target := {a}ᶜ
  map_source' t ht := by
    have hhalf : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hne : (((t + 1) / 2 : ℝ) : Circ) ≠ 0 := coe_ne_zero hhalf
    exact mem_compl_singleton_iff.2 fun h ↦ hne (add_eq_right.1 h)
  map_target' z hz := by
    have h0 : 0 < lift (z - a) := lift_pos (sub_ne_zero.2 hz)
    have h1 : lift (z - a) < 1 := (lift_mem (z - a)).2
    exact ⟨by linarith, by linarith⟩
  left_inv' t ht := by
    have hhalf : lift (((t + 1) / 2 : ℝ) : Circ) = (t + 1) / 2 :=
      lift_coe ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc 2 * lift ((((t + 1) / 2 : ℝ) : Circ) + a - a) - 1
        = 2 * ((t + 1) / 2) - 1 := by rw [add_sub_cancel_right, hhalf]
      _ = t := by ring
  right_inv' z _ := by
    have hhalf : (2 * lift (z - a) - 1 + 1) / 2 = lift (z - a) := by ring
    calc (((2 * lift (z - a) - 1 + 1) / 2 : ℝ) : Circ) + a
        = ((lift (z - a) : ℝ) : Circ) + a := by rw [hhalf]
      _ = z := by rw [coe_lift, sub_add_cancel]

theorem arc_apply (a : Circ) (t : ℝ) :
    arc a t = (((t + 1) / 2 : ℝ) : Circ) + a := rfl

theorem arc_symm_apply (a z : Circ) :
    (arc a).symm z = 2 * lift (z - a) - 1 := rfl

theorem arc_neg_one (a : Circ) :
    arc a (-1) = a := by
  simp [arc_apply]

theorem arc_one (a : Circ) :
    arc a 1 = a := by
  simp [arc_apply, AddCircle.coe_period]

theorem continuous_arc (a : Circ) :
    Continuous (arc a) := by
  have hhalf : Continuous fun t : ℝ ↦ (t + 1) / 2 := by fun_prop
  have hmk : Continuous fun t : ℝ ↦ (((t + 1) / 2 : ℝ) : Circ) :=
    (AddCircle.continuous_mk' 1).comp hhalf
  exact hmk.add continuous_const

theorem continuousOn_arc_symm (a : Circ) :
    ContinuousOn (arc a).symm {a}ᶜ := by
  intro z hz
  have hlift : ContinuousAt lift (z - a) := continuousAt_lift (sub_ne_zero.2 hz)
  have hsub : ContinuousAt (fun w : Circ ↦ lift (w - a)) z :=
    ContinuousAt.comp (f := fun w ↦ w - a) hlift (continuous_sub_right a).continuousAt
  have hsymm : ContinuousAt (arc a).symm z :=
    (continuousAt_const.mul hsub).sub continuousAt_const
  exact hsymm.continuousWithinAt

theorem arc_mem_iff {a : Circ} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    arc a t = a ↔ t = -1 ∨ t = 1 := by
  constructor
  · intro hta
    rcases eq_or_lt_of_le ht.1 with h₁ | h₁
    · exact Or.inl h₁.symm
    rcases eq_or_lt_of_le ht.2 with h₂ | h₂
    · exact Or.inr h₂
    have hopen : t ∈ Ioo (-1 : ℝ) 1 := ⟨h₁, h₂⟩
    exact False.elim ((arc a).map_source hopen hta)
  · rintro (hend | hend)
    · rw [hend, arc_neg_one]
    · rw [hend, arc_one]

theorem image_arc_Ioo (a : Circ) :
    arc a '' Ioo (-1) 1 = {a}ᶜ :=
  (arc a).image_source_eq_target

theorem image_arc_Icc (a : Circ) :
    arc a '' Icc (-1) 1 = univ := by
  ext z
  refine ⟨fun _ ↦ mem_univ z, fun _ ↦ ?_⟩
  by_cases hz : z = a
  · exact ⟨-1, left_mem_Icc.2 (by norm_num), (arc_neg_one a).trans hz.symm⟩
  · have hopen : z ∈ arc a '' Ioo (-1) 1 := by
      rw [image_arc_Ioo]
      exact hz
    obtain ⟨t, ht, htz⟩ := hopen
    exact ⟨t, Ioo_subset_Icc_self ht, htz⟩

theorem mem_ball_one {v : Fin 1 → ℝ} :
    v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Ioo (-1 : ℝ) 1 := by
  calc
    v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ ∀ k, ‖v k‖ < 1 := by
      rw [mem_ball_zero_iff]
      exact pi_norm_lt_iff one_pos
    _ ↔ ‖v 0‖ < 1 := Fin.forall_fin_one
    _ ↔ v 0 ∈ Ioo (-1 : ℝ) 1 := by rw [Real.norm_eq_abs, abs_lt, mem_Ioo]

theorem mem_closedBall_one {v : Fin 1 → ℝ} :
    v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Icc (-1 : ℝ) 1 := by
  calc
    v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ ∀ k, ‖v k‖ ≤ 1 := by
      rw [mem_closedBall_zero_iff]
      exact pi_norm_le_iff_of_nonneg zero_le_one
    _ ↔ ‖v 0‖ ≤ 1 := Fin.forall_fin_one
    _ ↔ v 0 ∈ Icc (-1 : ℝ) 1 := by rw [Real.norm_eq_abs, abs_le, mem_Icc]

theorem mem_sphere_iff' {k : ℕ} {v : Fin k → ℝ} :
    v ∈ sphere (0 : Fin k → ℝ) 1 ↔
      v ∈ closedBall (0 : Fin k → ℝ) 1 ∧ v ∉ ball (0 : Fin k → ℝ) 1 := by
  constructor
  · intro hv
    exact ⟨sphere_subset_closedBall hv, fun hin ↦ (mem_ball.1 hin).ne (mem_sphere.1 hv)⟩
  · rintro ⟨hle, hout⟩
    exact mem_sphere.2
      (le_antisymm (mem_closedBall.1 hle) (not_lt.1 fun hlt ↦ hout (mem_ball.2 hlt)))

theorem mem_sphere_one {v : Fin 1 → ℝ} :
    v ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ v 0 = -1 ∨ v 0 = 1 := by
  constructor
  · intro hv
    obtain ⟨hle, hout⟩ := mem_sphere_iff'.1 hv
    have hI := mem_closedBall_one.1 hle
    rcases eq_or_lt_of_le hI.1 with h₁ | h₁
    · exact Or.inl h₁.symm
    rcases eq_or_lt_of_le hI.2 with h₂ | h₂
    · exact Or.inr h₂
    exact (hout (mem_ball_one.2 ⟨h₁, h₂⟩)).elim
  · intro hv
    refine mem_sphere_iff'.2 ⟨mem_closedBall_one.2 ?_, fun hin ↦ ?_⟩
    · rcases hv with hend | hend <;> exact ⟨by linarith, by linarith⟩
    · have hI := mem_ball_one.1 hin
      rcases hv with hend | hend
      · exact hI.1.ne' hend
      · exact hI.2.ne hend

theorem mem_ball_two {v : Fin 2 → ℝ} :
    v ∈ ball (0 : Fin 2 → ℝ) 1 ↔
      v 0 ∈ Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Ioo (-1 : ℝ) 1 := by
  calc
    v ∈ ball (0 : Fin 2 → ℝ) 1 ↔ ∀ k, ‖v k‖ < 1 := by
      rw [mem_ball_zero_iff]
      exact pi_norm_lt_iff one_pos
    _ ↔ ‖v 0‖ < 1 ∧ ‖v 1‖ < 1 := Fin.forall_fin_two
    _ ↔ v 0 ∈ Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Ioo (-1 : ℝ) 1 := by
      simp only [Real.norm_eq_abs, abs_lt, mem_Ioo]

theorem mem_closedBall_two {v : Fin 2 → ℝ} :
    v ∈ closedBall (0 : Fin 2 → ℝ) 1 ↔
      v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 ∈ Icc (-1 : ℝ) 1 := by
  calc
    v ∈ closedBall (0 : Fin 2 → ℝ) 1 ↔ ∀ k, ‖v k‖ ≤ 1 := by
      rw [mem_closedBall_zero_iff]
      exact pi_norm_le_iff_of_nonneg zero_le_one
    _ ↔ ‖v 0‖ ≤ 1 ∧ ‖v 1‖ ≤ 1 := Fin.forall_fin_two
    _ ↔ v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 ∈ Icc (-1 : ℝ) 1 := by
      simp only [Real.norm_eq_abs, abs_le, mem_Icc]

/-- The only vertex of the grid, which is the point `(a, a)`. -/
def c0 (a : Circ) : PartialEquiv (Fin 0 → ℝ) Tor where
  toFun _ := (a, a)
  invFun _ := 0
  source := ball 0 1
  target := {(a, a)}
  map_source' _ _ := mem_singleton _
  map_target' _ _ := mem_ball_self one_pos
  left_inv' v _ := Subsingleton.elim _ v
  right_inv' _ hq := (mem_singleton_iff.1 hq).symm

/-- The horizontal edge of the grid: the points `(x, a)` with `x ≠ a`. -/
def cH (a : Circ) : PartialEquiv (Fin 1 → ℝ) Tor where
  toFun w := (arc a (w 0), a)
  invFun z _ := (arc a).symm z.1
  source := ball 0 1
  target := {z | z.1 ≠ a ∧ z.2 = a}
  map_source' w hw := ⟨(arc a).map_source (mem_ball_one.1 hw), rfl⟩
  map_target' z hz := mem_ball_one.2 ((arc a).map_target hz.1)
  left_inv' w hw := by
    refine funext (Fin.forall_fin_one.2 ?_)
    exact (arc a).left_inv (mem_ball_one.1 hw)
  right_inv' z hz := Prod.ext ((arc a).right_inv hz.1) hz.2.symm

/-- The vertical edge of the grid: the points `(a, y)` with `y ≠ a`. -/
def cV (a : Circ) : PartialEquiv (Fin 1 → ℝ) Tor where
  toFun w := (a, arc a (w 0))
  invFun z _ := (arc a).symm z.2
  source := ball 0 1
  target := {z | z.1 = a ∧ z.2 ≠ a}
  map_source' w hw := ⟨rfl, (arc a).map_source (mem_ball_one.1 hw)⟩
  map_target' z hz := mem_ball_one.2 ((arc a).map_target hz.2)
  left_inv' w hw := by
    refine funext (Fin.forall_fin_one.2 ?_)
    exact (arc a).left_inv (mem_ball_one.1 hw)
  right_inv' z hz := Prod.ext hz.1.symm ((arc a).right_inv hz.2)

/-- The face of the grid: the points `(x, y)` for which `x ≠ a` and `y ≠ a`. -/
def c2 (a : Circ) : PartialEquiv (Fin 2 → ℝ) Tor where
  toFun w := (arc a (w 0), arc a (w 1))
  invFun z := ![(arc a).symm z.1, (arc a).symm z.2]
  source := ball 0 1
  target := {z | z.1 ≠ a ∧ z.2 ≠ a}
  map_source' w hw :=
    ⟨(arc a).map_source (mem_ball_two.1 hw).1, (arc a).map_source (mem_ball_two.1 hw).2⟩
  map_target' z hz := mem_ball_two.2 ⟨(arc a).map_target hz.1, (arc a).map_target hz.2⟩
  left_inv' w hw := by
    obtain ⟨hw₀, hw₁⟩ := mem_ball_two.1 hw
    refine funext fun k ↦ ?_
    fin_cases k
    · exact (arc a).left_inv hw₀
    · exact (arc a).left_inv hw₁
  right_inv' z hz := Prod.ext ((arc a).right_inv hz.1) ((arc a).right_inv hz.2)

theorem c0_ball (a : Circ) :
    c0 a '' ball 0 1 = {(a, a)} :=
  (c0 a).image_source_eq_target

theorem c0_closedBall (a : Circ) :
    c0 a '' closedBall 0 1 = {(a, a)} := by
  ext q
  constructor
  · rintro ⟨w, -, rfl⟩
    exact mem_singleton_iff.2 rfl
  · intro hq
    exact ⟨0, mem_closedBall_self zero_le_one, (mem_singleton_iff.1 hq).symm⟩

theorem sphere_zero_eq :
    sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  refine Set.subset_empty_iff.1 fun w hw ↦ ?_
  rw [Subsingleton.elim w 0, mem_sphere_zero_iff_norm, norm_zero] at hw
  exact absurd hw zero_ne_one

theorem cH_ball (a : Circ) :
    cH a '' ball 0 1 = {z | z.1 ≠ a ∧ z.2 = a} :=
  (cH a).image_source_eq_target

theorem cV_ball (a : Circ) :
    cV a '' ball 0 1 = {z | z.1 = a ∧ z.2 ≠ a} :=
  (cV a).image_source_eq_target

theorem c2_ball (a : Circ) :
    c2 a '' ball 0 1 = {z | z.1 ≠ a ∧ z.2 ≠ a} :=
  (c2 a).image_source_eq_target

theorem cH_closedBall (a : Circ) :
    cH a '' closedBall 0 1 = {z | z.2 = a} := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨w, -, rfl⟩
    exact (rfl : (cH a w).2 = a)
  · obtain ⟨t, ht, htq⟩ : q.1 ∈ arc a '' Icc (-1) 1 := by
      simp only [image_arc_Icc, mem_univ]
    exact ⟨fun _ ↦ t, mem_closedBall_one.2 ht, Prod.ext htq (Eq.symm hq)⟩

theorem cV_closedBall (a : Circ) :
    cV a '' closedBall 0 1 = {z | z.1 = a} := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨w, -, rfl⟩
    exact (rfl : (cV a w).1 = a)
  · obtain ⟨t, ht, htq⟩ : q.2 ∈ arc a '' Icc (-1) 1 := by
      simp only [image_arc_Icc, mem_univ]
    exact ⟨fun _ ↦ t, mem_closedBall_one.2 ht, Prod.ext (Eq.symm hq) htq⟩

theorem c2_closedBall (a : Circ) :
    c2 a '' closedBall 0 1 = univ := by
  have hsurj (z : Circ) : z ∈ arc a '' Icc (-1) 1 := by
    simp only [image_arc_Icc, mem_univ]
  refine eq_univ_iff_forall.2 fun q ↦ ?_
  obtain ⟨t₀, ht₀, e₀⟩ := hsurj q.1
  obtain ⟨t₁, ht₁, e₁⟩ := hsurj q.2
  exact ⟨![t₀, t₁], mem_closedBall_two.2 ⟨ht₀, ht₁⟩, Prod.ext e₀ e₁⟩

theorem cH_sphere (a : Circ) :
    cH a '' sphere 0 1 = {(a, a)} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
  · rintro _ ⟨w, hw, rfl⟩
    have hwa : arc a (w 0) = a :=
      (arc_mem_iff (mem_closedBall_one.1 (sphere_subset_closedBall hw))).2 (mem_sphere_one.1 hw)
    exact mem_singleton_iff.2 (Prod.ext hwa rfl)
  · exact ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), Prod.ext (arc_neg_one a) rfl⟩

theorem cV_sphere (a : Circ) :
    cV a '' sphere 0 1 = {(a, a)} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
  · rintro _ ⟨w, hw, rfl⟩
    have hwa : arc a (w 0) = a :=
      (arc_mem_iff (mem_closedBall_one.1 (sphere_subset_closedBall hw))).2 (mem_sphere_one.1 hw)
    exact mem_singleton_iff.2 (Prod.ext rfl hwa)
  · exact ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), Prod.ext rfl (arc_neg_one a)⟩

theorem c2_sphere (a : Circ) :
    c2 a '' sphere 0 1 ⊆ {z | z.1 = a ∨ z.2 = a} := by
  have hopen (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (hta : ¬arc a t = a) :
      t ∈ Ioo (-1 : ℝ) 1 := by
    rw [arc_mem_iff ht, not_or] at hta
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hta.1), lt_of_le_of_ne ht.2 hta.2⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hle, hout⟩ := mem_sphere_iff'.1 hw
  obtain ⟨hw₀, hw₁⟩ := mem_closedBall_two.1 hle
  change arc a (w 0) = a ∨ arc a (w 1) = a
  by_cases e₀ : arc a (w 0) = a
  · exact Or.inl e₀
  by_cases e₁ : arc a (w 1) = a
  · exact Or.inr e₁
  exact (hout (mem_ball_two.2 ⟨hopen _ hw₀ e₀, hopen _ hw₁ e₁⟩)).elim

theorem continuous_cH (a : Circ) :
    Continuous (cH a) := by
  have hfst : Continuous fun w : Fin 1 → ℝ ↦ arc a (w 0) :=
    (continuous_arc a).comp (continuous_apply 0)
  exact hfst.prodMk continuous_const

theorem continuous_cV (a : Circ) :
    Continuous (cV a) := by
  have hsnd : Continuous fun w : Fin 1 → ℝ ↦ arc a (w 0) :=
    (continuous_arc a).comp (continuous_apply 0)
  exact continuous_const.prodMk hsnd

theorem continuous_c2 (a : Circ) :
    Continuous (c2 a) := by
  have hcoord (k : Fin 2) : Continuous fun w : Fin 2 → ℝ ↦ arc a (w k) :=
    (continuous_arc a).comp (continuous_apply k)
  exact (hcoord 0).prodMk (hcoord 1)

theorem continuousOn_cH_symm (a : Circ) :
    ContinuousOn (cH a).symm (cH a).target := by
  refine continuousOn_pi.2 fun _ ↦ ?_
  exact (continuousOn_arc_symm a).comp continuous_fst.continuousOn fun _ hz ↦ hz.1

theorem continuousOn_cV_symm (a : Circ) :
    ContinuousOn (cV a).symm (cV a).target := by
  refine continuousOn_pi.2 fun _ ↦ ?_
  exact (continuousOn_arc_symm a).comp continuous_snd.continuousOn fun _ hz ↦ hz.2

theorem continuousOn_c2_symm (a : Circ) :
    ContinuousOn (c2 a).symm (c2 a).target := by
  refine continuousOn_pi.2 fun j ↦ ?_
  fin_cases j
  · exact (continuousOn_arc_symm a).comp continuous_fst.continuousOn fun _ hz ↦ hz.1
  · exact (continuousOn_arc_symm a).comp continuous_snd.continuousOn fun _ hz ↦ hz.2

/-- The types indexing the cells of the torus. There is one vertex, there are two edges (`true`
is the horizontal one and `false` the vertical one), there is one face, and there are no cells of
dimension three or more. -/
def TCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | 2 => Unit
  | _ + 3 => Empty

/-- The characteristic maps of the cells, for the grid with its lines crossing at `(a, a)`. -/
def TMap (a : Circ) :
    (k : ℕ) → TCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, _ => c0 a
  | 1, i => cond i (cH a) (cV a)
  | 2, _ => c2 a
  | _ + 3, i => Empty.elim i

/-- Two propositions, saying of each coordinate of a point whether it is `a`. Together they
determine the open cell in which the point lies. -/
def code (a : Circ) (z : Tor) : Prop × Prop :=
  (z.1 = a, z.2 = a)

/-- The value of `code` on the open cell with a given index. -/
def tcode :
    (Σ k, TCell k) → Prop × Prop
  | ⟨0, _⟩ => (True, True)
  | ⟨1, true⟩ => (False, True)
  | ⟨1, false⟩ => (True, False)
  | ⟨2, _⟩ => (False, False)
  | ⟨_ + 3, i⟩ => Empty.elim i

theorem tcode_injective :
    Function.Injective tcode := by
  rintro ⟨m, i⟩ ⟨n, j⟩ hcd
  match m, i, n, j, hcd with
  | 0, (), 0, (), _ => rfl
  | 1, true, 1, true, _ => rfl
  | 1, false, 1, false, _ => rfl
  | 2, (), 2, (), _ => rfl
  | _ + 3, i, _, _, _ => exact Empty.elim i
  | _, _, _ + 3, j, _ => exact Empty.elim j
  | 0, (), 1, true, hcd => simp [tcode] at hcd
  | 0, (), 1, false, hcd => simp [tcode] at hcd
  | 0, (), 2, (), hcd => simp [tcode] at hcd
  | 1, true, 0, (), hcd => simp [tcode] at hcd
  | 1, true, 1, false, hcd => simp [tcode] at hcd
  | 1, true, 2, (), hcd => simp [tcode] at hcd
  | 1, false, 0, (), hcd => simp [tcode] at hcd
  | 1, false, 1, true, hcd => simp [tcode] at hcd
  | 1, false, 2, (), hcd => simp [tcode] at hcd
  | 2, (), 0, (), hcd => simp [tcode] at hcd
  | 2, (), 1, true, hcd => simp [tcode] at hcd
  | 2, (), 1, false, hcd => simp [tcode] at hcd

theorem code_eq (a : Circ) :
    ∀ s : Σ k, TCell k, ∀ z ∈ TMap a s.1 s.2 '' ball 0 1, code a z = tcode s
  | ⟨0, ()⟩, z, hz => by
    obtain rfl : z = (a, a) := mem_singleton_iff.1 ((c0_ball a).subset hz)
    simp [code, tcode]
  | ⟨1, true⟩, z, hz => by
    obtain ⟨hx, hy⟩ := (cH_ball a).subset hz
    simp [code, tcode, hx, hy]
  | ⟨1, false⟩, z, hz => by
    obtain ⟨hx, hy⟩ := (cV_ball a).subset hz
    simp [code, tcode, hx, hy]
  | ⟨2, ()⟩, z, hz => by
    obtain ⟨hx, hy⟩ := (c2_ball a).subset hz
    simp [code, tcode, hx, hy]
  | ⟨_ + 3, i⟩, _, _ => Empty.elim i

theorem pairwiseDisjoint_T (a : Circ) (S : Set (Σ k, TCell k)) :
    S.PairwiseDisjoint (fun s ↦ TMap a s.1 s.2 '' ball 0 1) := by
  intro s _ t _ hst
  refine Set.disjoint_left.2 fun z hs ht ↦ hst ?_
  apply tcode_injective
  calc tcode s = code a z := (code_eq a s z hs).symm
    _ = tcode t := code_eq a t z ht

theorem source_T (a : Circ) (k : ℕ) (i : TCell k) :
    (TMap a k i).source = ball 0 1 :=
  match k, i with
  | 0, _ => rfl
  | 1, true => rfl
  | 1, false => rfl
  | 2, _ => rfl
  | _ + 3, i => Empty.elim i

theorem continuousOn_T (a : Circ) (k : ℕ) (i : TCell k) :
    ContinuousOn (TMap a k i) (closedBall 0 1) :=
  match k, i with
  | 0, _ => continuousOn_const
  | 1, true => (continuous_cH a).continuousOn
  | 1, false => (continuous_cV a).continuousOn
  | 2, _ => (continuous_c2 a).continuousOn
  | _ + 3, i => Empty.elim i

theorem continuousOn_symm_T (a : Circ) (k : ℕ) (i : TCell k) :
    ContinuousOn (TMap a k i).symm (TMap a k i).target :=
  match k, i with
  | 0, _ => continuousOn_const
  | 1, true => continuousOn_cH_symm a
  | 1, false => continuousOn_cV_symm a
  | 2, _ => continuousOn_c2_symm a
  | _ + 3, i => Empty.elim i

theorem finite_T (k : ℕ) :
    Finite (TCell k) :=
  match k with
  | 0 => (inferInstance : Finite Unit)
  | 1 => (inferInstance : Finite Bool)
  | 2 => (inferInstance : Finite Unit)
  | _ + 3 => (inferInstance : Finite Empty)

theorem mem_vertex (a : Circ) :
    (a, a) ∈ ⋃ (k : ℕ) (_ : k < 1) (i : TCell k), TMap a k i '' closedBall 0 1 := by
  have hmem : (a, a) ∈ c0 a '' closedBall 0 1 :=
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  exact mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion.2 ⟨(), hmem⟩⟩

theorem mapsTo_T (a : Circ) (k : ℕ) (i : TCell k) :
    MapsTo (TMap a k i) (sphere 0 1)
      (⋃ (l : ℕ) (_ : l < k) (j : TCell l), TMap a l j '' closedBall 0 1) :=
  match k, i with
  | 0, _ => by
    rw [sphere_zero_eq]
    exact mapsTo_empty _ _
  | 1, true => fun w hw ↦ by
    have hwa : cH a w = (a, a) :=
      mem_singleton_iff.1 ((cH_sphere a).subset (mem_image_of_mem _ hw))
    exact hwa ▸ mem_vertex a
  | 1, false => fun w hw ↦ by
    have hwa : cV a w = (a, a) :=
      mem_singleton_iff.1 ((cV_sphere a).subset (mem_image_of_mem _ hw))
    exact hwa ▸ mem_vertex a
  | 2, _ => fun w hw ↦ by
    obtain hx | hy := c2_sphere a (mem_image_of_mem _ hw)
    · refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨false, ?_⟩⟩
      change c2 a w ∈ cV a '' closedBall 0 1
      rw [cV_closedBall]
      exact hx
    · refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨true, ?_⟩⟩
      change c2 a w ∈ cH a '' closedBall 0 1
      rw [cH_closedBall]
      exact hy
  | _ + 3, i => Empty.elim i

/-- The CW structure `T` of the torus. It comes from the grid whose lines cross at `(0, 0)`. -/
instance cwT :
    CWComplex (univ : Set Tor) :=
  CWComplex.mkFinite univ
    TCell (TMap 0)
    (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]; exact inferInstanceAs (IsEmpty Empty)⟩)
    finite_T
    (source_T 0)
    (continuousOn_T 0)
    (continuousOn_symm_T 0)
    (pairwiseDisjoint_T 0 _)
    (mapsTo_T 0)
    (eq_univ_of_forall fun z ↦ by
      have hz : z ∈ c2 0 '' closedBall 0 1 := by
        rw [c2_closedBall]; exact mem_univ z
      exact mem_iUnion₂.2 ⟨2, (), hz⟩)

/-- The types indexing the cells of the graph `Γ`, which has one vertex and two loops. -/
def GCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | _ + 2 => Empty

/-- The characteristic maps of the cells of `Γ`. The edges are the two lines of the grid that
cross at `(a, a)`. -/
def GMap (a : Circ) :
    (k : ℕ) → GCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, _ => c0 a
  | 1, i => cond i (cH a) (cV a)
  | _ + 2, i => Empty.elim i

/-- The point of `ℝ/ℤ` represented by `1/2`. -/
def half : Circ :=
  (1 / 2 : ℝ)

/-- The set of points of `Γ` in the torus, made up of the two circles `y = 1/2` and `x = 1/2`. -/
def G : Set Tor :=
  {z | z.2 = half} ∪ {z | z.1 = half}

/-- The cell of the grid `T` corresponding to a cell of `Γ`. It lets us deduce disjointness for
`Γ` from disjointness for `T`. -/
def GtoT :
    (Σ k, GCell k) → Σ k, TCell k
  | ⟨0, ()⟩ => ⟨0, ()⟩
  | ⟨1, i⟩ => ⟨1, i⟩
  | ⟨_ + 2, i⟩ => Empty.elim i

theorem GtoT_injective :
    Function.Injective GtoT := by
  let back (s : Σ k, TCell k) : Σ k, GCell k :=
    match s with
    | ⟨0, _⟩ => ⟨0, ()⟩
    | ⟨1, i⟩ => ⟨1, i⟩
    | ⟨_ + 2, _⟩ => ⟨0, ()⟩
  have hback : Function.LeftInverse back GtoT := by
    rintro ⟨k, i⟩
    match k, i with
    | 0, () => rfl
    | 1, _ => rfl
    | _ + 2, i => exact Empty.elim i
  exact hback.injective

theorem GMap_eq (a : Circ) (s : Σ k, GCell k) :
    HEq (GMap a s.1 s.2) (TMap a (GtoT s).1 (GtoT s).2) :=
  match s with
  | ⟨0, ()⟩ => HEq.refl _
  | ⟨1, _⟩ => HEq.refl _
  | ⟨_ + 2, i⟩ => Empty.elim i

/-- The CW structure of `Γ`, which has a single vertex and two edges. -/
instance cwG :
    CWComplex G :=
  CWComplex.mkFinite G
    GCell (GMap half)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]; exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun | 0 => inferInstanceAs (Finite Unit)
         | 1 => inferInstanceAs (Finite Bool) | _ + 2 => inferInstanceAs (Finite Empty))
    (fun | 0, _ => rfl | 1, true => rfl | 1, false => rfl | _ + 2, i => i.elim)
    (fun | 0, _ => continuousOn_const | 1, true => (continuous_cH half).continuousOn
         | 1, false => (continuous_cV half).continuousOn | _ + 2, i => i.elim)
    (fun | 0, _ => continuousOn_const | 1, true => continuousOn_cH_symm half
         | 1, false => continuousOn_cV_symm half | _ + 2, i => i.elim)
    (by
      intro s _ t _ hst
      have hdisj := pairwiseDisjoint_T half univ (mem_univ (GtoT s))
        (mem_univ (GtoT t)) (fun e ↦ hst (GtoT_injective e))
      match s, t, hdisj with
      | ⟨0, ()⟩, ⟨0, ()⟩, hd => exact hd
      | ⟨0, ()⟩, ⟨1, _⟩, hd => exact hd
      | ⟨1, _⟩, ⟨0, ()⟩, hd => exact hd
      | ⟨1, _⟩, ⟨1, _⟩, hd => exact hd
      | ⟨_ + 2, i⟩, _, _ => exact i.elim
      | _, ⟨_ + 2, i⟩, _ => exact i.elim)
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]; exact mapsTo_empty _ _
      | 1, true => fun w hw ↦ by
        have hwv : cH half w ∈ cH half '' sphere 0 1 := mem_image_of_mem _ hw
        rw [cH_sphere, mem_singleton_iff] at hwv
        have h₀ : (half, half) ∈ c0 half '' closedBall 0 1 := by
          rw [c0_closedBall]; exact mem_singleton _
        exact hwv ▸ mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), h₀⟩⟩
      | 1, false => fun w hw ↦ by
        have hwv : cV half w ∈ cV half '' sphere 0 1 := mem_image_of_mem _ hw
        rw [cV_sphere, mem_singleton_iff] at hwv
        have h₀ : (half, half) ∈ c0 half '' closedBall 0 1 := by
          rw [c0_closedBall]; exact mem_singleton _
        exact hwv ▸ mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), h₀⟩⟩
      | _ + 2, i => i.elim)
    (by
      refine subset_antisymm
        (iUnion₂_subset fun k i ↦ ?_) (union_subset ?_ ?_)
      · match k, i with
        | 0, () =>
          change c0 half '' closedBall 0 1 ⊆ G; rw [c0_closedBall]
          exact singleton_subset_iff.mpr (Or.inl rfl)
        | 1, true =>
          change cH half '' closedBall 0 1 ⊆ G; rw [cH_closedBall]; exact subset_union_left
        | 1, false =>
          change cV half '' closedBall 0 1 ⊆ G; rw [cV_closedBall]; exact subset_union_right
        | _ + 2, i => exact i.elim
      · intro z hz
        have hH : z ∈ cH half '' closedBall 0 1 := by
          rw [cH_closedBall]; exact hz
        exact mem_iUnion₂.2 ⟨1, true, hH⟩
      · intro z hz
        have hV : z ∈ cV half '' closedBall 0 1 := by
          rw [cV_closedBall]; exact hz
        exact mem_iUnion₂.2 ⟨1, false, hV⟩)

/-- The unique real number in `[b, b + 1)` representing a given class in `ℝ/ℤ`. -/
def L (b : ℝ) (z : Circ) : ℝ :=
  (AddCircle.equivIco 1 b z : ℝ)

theorem L_mem (b : ℝ) (z : Circ) :
    L b z ∈ Ico b (b + 1) :=
  (AddCircle.equivIco 1 b z).2

theorem coe_L (b : ℝ) (z : Circ) :
    ((L b z : ℝ) : Circ) = z :=
  AddCircle.coe_equivIco

theorem L_coe {b t : ℝ} (ht : t ∈ Ico b (b + 1)) :
    L b t = t :=
  AddCircle.equivIco_coe_of_mem ht

theorem L_coe_eq (b t : ℝ) :
    L b t = toIcoMod one_pos b t := by
  unfold L
  simp [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe]

theorem L_ne {b : ℝ} {z : Circ} (hz : z ≠ b) :
    L b z ≠ b := by
  refine fun hb ↦ hz ?_
  calc z = ((L b z : ℝ) : Circ) := (coe_L b z).symm
    _ = (b : Circ) := by rw [hb]

theorem continuousAt_L {b : ℝ} {z : Circ} (hz : z ≠ b) :
    ContinuousAt (L b) z := by
  have hIco := AddCircle.continuousAt_equivIco 1 b hz
  exact continuous_subtype_val.continuousAt.comp hIco

/-- The vector in the Euclidean plane whose coordinates are `x` and `y`. -/
def vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem vec_zero (x y : ℝ) :
    vec x y 0 = x := rfl

@[simp]
theorem vec_one (x y : ℝ) :
    vec x y 1 = y := rfl

theorem vec_eta (e : EuclideanSpace ℝ (Fin 2)) :
    vec (e 0) (e 1) = e := by
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rfl

theorem vec_add (x y x' y' : ℝ) :
    vec x y + vec x' y' = vec (x + x') (y + y') := by
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rfl

theorem continuous_vec :
    Continuous fun p : ℝ × ℝ ↦ vec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact continuous_fst
  · exact continuous_snd

theorem coe_ne_of_mem {b t : ℝ} (ht : t ∈ Ioo b (b + 1)) :
    (t : Circ) ≠ b := by
  intro htb
  have hb : b ∈ Ico b (b + 1) := ⟨le_rfl, lt_add_one b⟩
  refine ht.1.ne' ?_
  calc t = L b t := (L_coe (Ioo_subset_Ico_self ht)).symm
    _ = L b b := by rw [htb]
    _ = b := L_coe hb

/-- A chart of the torus whose image is the square `(1, 2)²`, inside the open half-plane. The
inverse takes `(x, y)` to the class of `(x - 1 + u, y - 1 + v)` in `ℝ²/ℤ²`. -/
def tchart (u v : ℝ) :
    OpenPartialHomeomorph Tor (EuclideanHalfSpace 2) where
  toFun z := ⟨vec (L u z.1 + 1 - u) (L v z.2 + 1 - v), by
    have hu : u ≤ L u z.1 := (L_mem u z.1).1
    simp only [vec_zero]
    linarith⟩
  invFun w := (((w.1 0 - 1 + u : ℝ) : Circ), ((w.1 1 - 1 + v : ℝ) : Circ))
  source := {z | z.1 ≠ u ∧ z.2 ≠ v}
  target := {w | w.1 0 ∈ Ioo 1 2 ∧ w.1 1 ∈ Ioo 1 2}
  map_source' z hz := by
    have hu : u < L u z.1 := lt_of_le_of_ne (L_mem u z.1).1 (L_ne hz.1).symm
    have hv : v < L v z.2 := lt_of_le_of_ne (L_mem v z.2).1 (L_ne hz.2).symm
    have hu' : L u z.1 < u + 1 := (L_mem u z.1).2
    have hv' : L v z.2 < v + 1 := (L_mem v z.2).2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals
      simp only [vec_zero, vec_one]
      linarith
  map_target' w hw := by
    have h₀ : w.1 0 - 1 + u ∈ Ioo u (u + 1) :=
      ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have h₁ : w.1 1 - 1 + v ∈ Ioo v (v + 1) :=
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    exact ⟨coe_ne_of_mem h₀, coe_ne_of_mem h₁⟩
  left_inv' z _ := by
    have hu : L u z.1 + 1 - u - 1 + u = L u z.1 := by ring
    have hv : L v z.2 + 1 - v - 1 + v = L v z.2 := by ring
    calc (((L u z.1 + 1 - u - 1 + u : ℝ) : Circ), ((L v z.2 + 1 - v - 1 + v : ℝ) : Circ))
        = (((L u z.1 : ℝ) : Circ), ((L v z.2 : ℝ) : Circ)) := by rw [hu, hv]
      _ = z := Prod.ext (coe_L u z.1) (coe_L v z.2)
  right_inv' w hw := by
    have h₀ : w.1 0 - 1 + u ∈ Ico u (u + 1) :=
      ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have h₁ : w.1 1 - 1 + v ∈ Ico v (v + 1) :=
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hx : L u ((w.1 0 - 1 + u : ℝ) : Circ) + 1 - u = w.1 0 := by
      rw [L_coe h₀]
      ring
    have hy : L v ((w.1 1 - 1 + v : ℝ) : Circ) + 1 - v = w.1 1 := by
      rw [L_coe h₁]
      ring
    refine Subtype.ext ?_
    calc vec (L u ((w.1 0 - 1 + u : ℝ) : Circ) + 1 - u)
          (L v ((w.1 1 - 1 + v : ℝ) : Circ) + 1 - v)
        = vec (w.1 0) (w.1 1) := by rw [hx, hy]
      _ = w.1 := vec_eta w.1
  open_source := by
    have hx : IsOpen {z : Tor | z.1 ≠ (u : Circ)} :=
      isOpen_ne_fun continuous_fst continuous_const
    have hy : IsOpen {z : Tor | z.2 ≠ (v : Circ)} :=
      isOpen_ne_fun continuous_snd continuous_const
    exact hx.inter hy
  open_target := by
    have hcoord (j : Fin 2) : Continuous fun w : EuclideanHalfSpace 2 ↦ w.1 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    exact (isOpen_Ioo.preimage (hcoord 0)).inter (isOpen_Ioo.preimage (hcoord 1))
  continuousOn_toFun := by
    intro z hz
    have hu : ContinuousAt (fun p : Tor ↦ L u p.1) z :=
      (continuousAt_L hz.1).comp continuous_fst.continuousAt
    have hv : ContinuousAt (fun p : Tor ↦ L v p.2) z :=
      (continuousAt_L hz.2).comp continuous_snd.continuousAt
    have hx : ContinuousAt (fun p : Tor ↦ L u p.1 + 1 - u) z :=
      (hu.add continuousAt_const).sub continuousAt_const
    have hy : ContinuousAt (fun p : Tor ↦ L v p.2 + 1 - v) z :=
      (hv.add continuousAt_const).sub continuousAt_const
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.codRestrict (t := {e : EuclideanSpace ℝ (Fin 2) | 0 ≤ e 0}) _
      (continuous_vec.continuousAt.comp (hx.prodMk hy))
  continuousOn_invFun := by
    have hcoord (j : Fin 2) : Continuous fun w : EuclideanHalfSpace 2 ↦ w.1 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    have hx : Continuous fun w : EuclideanHalfSpace 2 ↦ ((w.1 0 - 1 + u : ℝ) : Circ) :=
      (AddCircle.continuous_mk' 1).comp
        (((hcoord 0).sub continuous_const).add continuous_const)
    have hy : Continuous fun w : EuclideanHalfSpace 2 ↦ ((w.1 1 - 1 + v : ℝ) : Circ) :=
      (AddCircle.continuous_mk' 1).comp
        (((hcoord 1).sub continuous_const).add continuous_const)
    exact (hx.prodMk hy).continuousOn

/-- A real number representing the point opposite to `z` on the circle `ℝ/ℤ`. The preferred chart
around `z` is cut there. -/
def base (z : Circ) : ℝ :=
  L 0 z + 1 / 2

theorem ne_base (z : Circ) :
    z ≠ ((base z : ℝ) : Circ) := by
  have hmem : L 0 z + 1 / 2 ∈ Ioo (L 0 z) (L 0 z + 1) :=
    ⟨by linarith, by linarith⟩
  have hne : ((base z : ℝ) : Circ) ≠ ((L 0 z : ℝ) : Circ) := coe_ne_of_mem hmem
  rw [coe_L 0 z] at hne
  exact hne.symm

instance torusCharted :
    ChartedSpace (EuclideanHalfSpace 2) Tor where
  atlas := range fun p : ℝ × ℝ ↦ tchart p.1 p.2
  chartAt z := tchart (base z.1) (base z.2)
  mem_chart_source z := ⟨ne_base z.1, ne_base z.2⟩
  chart_mem_atlas z := ⟨(base z.1, base z.2), rfl⟩

/-- The change of charts from `tchart u v` to `tchart u' v'`, written in coordinates. -/
def trans (u v u' v' : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (tchart u' v' ((tchart u v).symm ((𝓡∂ 2).symm e))).1

theorem symm_val {e : EuclideanSpace ℝ (Fin 2)} (he : 0 ≤ e 0) :
    ((𝓡∂ 2).symm e).1 = e := by
  have hrange : e ∈ range (𝓡∂ 2) := ⟨⟨e, he⟩, rfl⟩
  exact (𝓡∂ 2).right_inv hrange

theorem L_coe_eq' (b t : ℝ) :
    L b t = t - toIcoDiv one_pos b t := by
  calc L b t = toIcoMod one_pos b t := L_coe_eq b t
    _ = t - toIcoDiv one_pos b t • (1 : ℝ) := by rw [self_sub_toIcoDiv_zsmul]
    _ = t - toIcoDiv one_pos b t := by rw [zsmul_one]

/-- On the overlap of two charts of the torus, passing from one chart to the other is locally a
translation. -/
theorem trans_eventuallyEq (u v u' v' : ℝ) {e : EuclideanSpace ℝ (Fin 2)}
    (he : 0 < e 0) (hu : ((e 0 - 1 + u : ℝ) : Circ) ≠ u')
    (hv : ((e 1 - 1 + v : ℝ) : Circ) ≠ v') :
    ∃ d, trans u v u' v' =ᶠ[𝓝 e] fun w ↦ w + d := by
  have hcoord (j : Fin 2) : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ w j :=
    PiLp.continuous_apply 2 _ j
  have hx : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 - 1 + u) (𝓝 e)
      (𝓝 (e 0 - 1 + u)) :=
    (((hcoord 0).sub continuous_const).add continuous_const).tendsto e
  have hy : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 - 1 + v) (𝓝 e)
      (𝓝 (e 1 - 1 + v)) :=
    (((hcoord 1).sub continuous_const).add continuous_const).tendsto e
  have hdx := (eventuallyEq_toIcoDiv_nhds one_pos u'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hu)).comp_tendsto hx
  have hdy := (eventuallyEq_toIcoDiv_nhds one_pos v'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hv)).comp_tendsto hy
  have hpos : ∀ᶠ w : EuclideanSpace ℝ (Fin 2) in 𝓝 e, 0 < w 0 :=
    (hcoord 0).continuousAt.eventually (lt_mem_nhds he)
  refine ⟨vec (u - u' - toIcoDiv one_pos u' (e 0 - 1 + u))
    (v - v' - toIcoDiv one_pos v' (e 1 - 1 + v)), ?_⟩
  filter_upwards [hpos, hdx, hdy] with w hw hwx hwy
  simp only [Function.comp_apply] at hwx hwy
  have hadd (p q : ℝ) : w + vec p q = vec (w 0 + p) (w 1 + q) := by
    rw [← vec_add, vec_eta]
  have hsymm := symm_val hw.le
  change vec (L u' ((((𝓡∂ 2).symm w).1 0 - 1 + u : ℝ) : Circ) + 1 - u')
    (L v' ((((𝓡∂ 2).symm w).1 1 - 1 + v : ℝ) : Circ) + 1 - v') = w + vec _ _
  rw [hsymm, L_coe_eq', L_coe_eq', hwx, hwy, hadd]
  congr 1 <;> ring

theorem range_mem_nhds {e : EuclideanSpace ℝ (Fin 2)} (he : 0 < e 0) :
    range (𝓡∂ 2) ∈ 𝓝 e := by
  have hint : e ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact he
  exact mem_interior_iff_mem_nhds.1 hint

instance torusManifold :
    IsManifold (𝓡∂ 2) ∞ Tor := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨u, v⟩, rfl⟩ ⟨⟨u', v'⟩, rfl⟩ e ⟨he, hrange⟩
  rw [OpenPartialHomeomorph.trans_source, Set.mem_preimage] at he
  obtain ⟨hsrc, htgt⟩ := he
  have hsymm : ((𝓡∂ 2).symm e).1 = e := (𝓡∂ 2).right_inv hrange
  have hgt : 1 < e 0 := by
    rw [← hsymm]
    exact hsrc.1.1
  have hu : ((e 0 - 1 + u : ℝ) : Circ) ≠ u' := by
    rw [← hsymm]
    exact htgt.1
  have hv : ((e 1 - 1 + v : ℝ) : Circ) ≠ v' := by
    rw [← hsymm]
    exact htgt.2
  obtain ⟨d, hd⟩ := trans_eventuallyEq u v u' v' (zero_lt_one.trans hgt) hu hv
  have hsmooth : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w + d) e :=
    contDiffAt_id.add contDiffAt_const
  exact (hsmooth.congr_of_eventuallyEq hd).contDiffWithinAt

/-- The orientation of the torus for which every chart is positive. It is coherent, since charts
differ by translations. -/
def torusOrientation :
    HQFT.ManifoldOrientation (𝓡∂ 2) Tor where
  sign _ := 1
  eventually_coherent p := by
    apply Eventually.of_forall
    intro q
    have hback (z w : Circ) :
        ((L (base z) w + 1 - base z - 1 + base z : ℝ) : Circ) = w := by
      have hring : L (base z) w + 1 - base z - 1 + base z = L (base z) w := by ring
      rw [hring, coe_L]
    have hpos : 0 < (extChartAt (𝓡∂ 2) p q) 0 := by
      have hle : base p.1 ≤ L (base p.1) q.1 := (L_mem (base p.1) q.1).1
      change 0 < L (base p.1) q.1 + 1 - base p.1
      linarith
    have hq₀ : (((extChartAt (𝓡∂ 2) p q) 0 - 1 + base p.1 : ℝ) : Circ) = q.1 :=
      hback p.1 q.1
    have hq₁ : (((extChartAt (𝓡∂ 2) p q) 1 - 1 + base p.2 : ℝ) : Circ) = q.2 :=
      hback p.2 q.2
    obtain ⟨d, hd⟩ :=
      trans_eventuallyEq (base p.1) (base p.2) (base q.1) (base q.2) hpos
        (ne_of_eq_of_ne hq₀ (ne_base q.1)) (ne_of_eq_of_ne hq₁ (ne_base q.2))
    have hderiv : fderiv ℝ (trans (base p.1) (base p.2) (base q.1) (base q.2))
        (extChartAt (𝓡∂ 2) p q) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      calc fderiv ℝ (trans (base p.1) (base p.2) (base q.1) (base q.2))
            (extChartAt (𝓡∂ 2) p q)
          = fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w + d)
              (extChartAt (𝓡∂ 2) p q) := hd.fderiv_eq
        _ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
          rw [fderiv_add_const, fderiv_fun_id]
    have htan : tangentCoordChange (𝓡∂ 2) p q q =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [tangentCoordChange_def]
      rw [fderivWithin_of_mem_nhds (range_mem_nhds hpos)]
      exact hderiv
    rw [htan]
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

/-- The empty type as a space charted on the Euclidean line. -/
instance emptyCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Empty :=
  ChartedSpace.empty _ _

instance emptyManifoldSmooth :
    IsManifold (𝓡 1) ∞ Empty :=
  isManifold_of_contDiffOn _ _ _ fun _ _ hmem ↦
    (hmem : _ ∈ (∅ : Set _)).elim

/-- The empty closed `1`-manifold. It plays the role of the boundary of a closed surface. -/
def emptyManifold :
    HQFT.PointedClosedManifold.{0} 1 where
  M := Empty
  orientation :=
    { sign := fun x ↦ x.elim
      eventually_coherent := fun x ↦ x.elim }
  basepoints := ∅
  existsUnique_basepoint x := x.elim

theorem isClosedEmbedding_empty :
    IsClosedEmbedding (fun m : Empty ↦ (m.elim : Tor)) := by
  refine .of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (fun m ↦ m.elim) fun S _ ↦ ?_
  have hS : S = ∅ := Set.eq_empty_of_isEmpty S
  rw [hS, image_empty]
  exact isClosed_empty

theorem boundary_torus :
    (𝓡∂ 2).boundary Tor = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have hle : base z.1 ≤ L (base z.1) z.1 := (L_mem (base z.1) z.1).1
  have hpos : 0 < (extChartAt (𝓡∂ 2) z z) 0 := by
    change 0 < L (base z.1) z.1 + 1 - base z.1
    linarith
  have hint : (extChartAt (𝓡∂ 2) z z) ∈ interior (range (𝓡∂ 2)) :=
    mem_interior_iff_mem_nhds.2 (range_mem_nhds hpos)
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint z).1 hint hz

/-- The torus `ℝ²/ℤ²` with its orientation, seen as a cobordism from `∅` to `∅`. -/
def torus :
    HQFT.Cobordism.{0} 1 where
  W := Tor
  chartedSpace := torusCharted
  isManifold := torusManifold
  orientation := torusOrientation
  base₀ := emptyManifold
  base₁ := emptyManifold
  incl₀ x := (x : Empty).elim
  incl₁ x := (x : Empty).elim
  isClosedEmbedding₀ :=
    isClosedEmbedding_empty
  isClosedEmbedding₁ :=
    isClosedEmbedding_empty
  contMDiff₀ x := (x : Empty).elim
  contMDiff₁ x := (x : Empty).elim
  disjoint_range := by
    rw [Set.range_eq_empty_iff.2 (inferInstanceAs (IsEmpty Empty))]
    exact Set.empty_disjoint _
  range_union := by
    rw [Set.range_eq_empty_iff.2 (inferInstanceAs (IsEmpty Empty))]
    exact (union_empty _).trans boundary_torus.symm
  orientation₀ x := (x : Empty).elim
  orientation₁ x := (x : Empty).elim

theorem torus_boundary :
    torus.boundary = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rcases hz with ⟨x, -⟩ | ⟨x, -⟩
  · exact (x : Empty).elim
  · exact (x : Empty).elim

theorem torus_boundaryBasepoints :
    torus.boundaryBasepoints = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rcases hz with ⟨x, -, -⟩ | ⟨x, -, -⟩
  · exact (x : Empty).elim
  · exact (x : Empty).elim

theorem half_ne_zero :
    half ≠ 0 := by
  refine coe_ne_zero ⟨?_, ?_⟩ <;> norm_num

/-- The complement of `Γ` in the torus is the open square `(1/2, 3/2)²`. -/
theorem compl_G :
    Gᶜ = c2 half '' ball 0 1 := by
  rw [c2_ball]
  ext z
  constructor
  · intro hz
    have hzG : z ∉ G := hz
    exact ⟨fun h ↦ hzG (Or.inr h), fun h ↦ hzG (Or.inl h)⟩
  · rintro ⟨hx, hy⟩
    change z ∉ G
    rintro (h | h)
    · exact hy h
    · exact hx h

theorem isPreconnected_compl_G :
    IsPreconnected Gᶜ := by
  rw [compl_G]
  have hball : IsPreconnected (ball (0 : Fin 2 → ℝ) 1) :=
    (convex_ball _ _).isPreconnected
  exact hball.image _ (continuous_c2 half).continuousOn

theorem connectedComponentIn_G {z : Tor} (hz : z ∉ G) :
    connectedComponentIn Gᶜ z = Gᶜ :=
  isPreconnected_compl_G.connectedComponentIn hz

theorem zero_notMem_G :
    ((0 : Circ), (0 : Circ)) ∉ G := by
  rintro (h | h) <;> exact half_ne_zero (Eq.symm h)

/-- A partial equivalence, continuous on its source and with inverse continuous on its target,
gives a homeomorphism from the source to the target. -/
def homeomorphOf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : PartialEquiv X Y) (hφ : ContinuousOn φ φ.source)
    (hφ' : ContinuousOn φ.symm φ.target) :
    φ.source ≃ₜ φ.target where
  toFun x := ⟨φ x, φ.map_source x.2⟩
  invFun y := ⟨φ.symm y, φ.map_target y.2⟩
  left_inv x := Subtype.ext (φ.left_inv x.2)
  right_inv y := Subtype.ext (φ.right_inv y.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.1 hφ).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.1 hφ').subtype_mk _

/-- The open unit ball of `ℝ²` in the sup norm is homeomorphic to the one in the Euclidean
norm. -/
def ballHomeomorph :
    ball (0 : Fin 2 → ℝ) 1 ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.unitBall (E := Fin 2 → ℝ)).symm.trans <|
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm.trans <|
      Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin 2))

/-- A homeomorphism from the complement of `Γ` in the torus to the open disc. -/
def complHomeomorph :
    (Gᶜ : Set Tor) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.setCongr (show Gᶜ = (c2 half).target by
      exact compl_G.trans (c2 half).image_source_eq_target)).trans <|
    (homeomorphOf (c2 half)
        (continuous_c2 half).continuousOn (continuousOn_c2_symm half)).symm.trans
      ballHomeomorph

instance isGraph_G :
    IsGraph G where
  isEmpty_cell k hk := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    exact inferInstanceAs (IsEmpty Empty)

instance finite_G :
    RelCWComplex.Finite G where
  eventually_isEmpty_cell :=
    Filter.eventually_atTop.2 ⟨2, fun k hk ↦ isGraph_G.isEmpty_cell k hk⟩
  finite_cell | 0 =>
                inferInstanceAs (Finite Unit)
              | 1 =>
                inferInstanceAs (Finite Bool)
              | _ + 2 =>
                inferInstanceAs (Finite Empty)

theorem G_vertex (i : cell G 0) :
    map 0 i ![] = ((half, half) : Tor) := rfl

/-- The skeleton of the torus given by the graph `Γ = {x = 1/2} ∪ {y = 1/2}`. The graph consists
of two loops at one vertex of valency 4, and its complement is one open disc. -/
def skel :
    torus.Skeleton where
  carrier := G
  cwComplex := cwG
  isGraph := isGraph_G
  finite := finite_G
  valency_ne_zero i := by
    refine (ENat.card_ne_zero_iff_nonempty _).2
      ⟨⟨((true : cell G 1), true), ?_⟩⟩
    change ((arc half ((-1 : Fin 1 → ℝ) 0), half) : Tor) = (half, half)
    simp only [Pi.neg_apply, Pi.one_apply, arc_neg_one]
  component z hz := by
    refine Or.inl ⟨?_, ⟨?_⟩⟩
    · rw [torus_boundary]
      exact disjoint_empty _
    · exact (Homeomorph.setCongr (connectedComponentIn_G hz)).trans complHomeomorph
  boundary_vertex z _ hz := by
    rw [torus_boundary] at hz
    exact hz.elim
  disjoint_basepoints := by
    rw [torus_boundaryBasepoints]
    exact disjoint_empty _

/-- The grid decomposition `T` of the torus, which has the vertex `(0, 0)`, the two edges `y = 0`
and `x = 0`, and a single face. -/
instance cwTorus :
    CWComplex (univ : Set torus.W) :=
  cwT

/-- The permutation of the two edges that swaps them. -/
def notEquiv :
    Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

theorem half_mem_open2 :
    ((half, half) : Tor) ∈ c2 0 '' ball 0 1 := by
  rw [c2_ball]
  exact ⟨half_ne_zero, half_ne_zero⟩

theorem zero_mem_component {z : torus.W} (hz : z ∉ skel.carrier) :
    ((0 : Circ), (0 : Circ)) ∈
      connectedComponentIn (skel.carrierᶜ : Set torus.W) z := by
  have hmem : ((0 : Circ), (0 : Circ)) ∈ connectedComponentIn (Gᶜ : Set Tor) z := by
    rw [connectedComponentIn_G hz]
    exact zero_notMem_G
  exact hmem

theorem not_isFoot (i : cell skel.carrier 0) :
    ¬ skel.IsFoot i := by
  intro hi
  have hmem := hi.1
  rw [torus_boundary] at hmem
  exact hmem

/-- The skeleton `Γ` has `T` as a dual decomposition. The vertex `(0, 0)` of `T` is in the disc
`W \ Γ`, each edge of `T` crosses exactly one loop of `Γ`, at a single point, and the face of `T`
contains the vertex of `Γ`. -/
theorem isDualDecomposition_skel :
    HQFT.Cobordism.Skeleton.IsDualDecomposition skel where
  vertex_not_mem _ := zero_notMem_G
  existsUnique_vertex _ hz := ⟨(), zero_mem_component hz, fun _ _ ↦ rfl⟩
  vertex_mem_boundary _ z hz := by
    rw [torus_boundary] at hz
    exact hz.elim
  vertex_eq_basepoint _ z hz := by
    rw [torus_boundaryBasepoints] at hz
    exact hz.elim
  dualEdge := by
    refine ⟨notEquiv, fun i ↦ ?_⟩
    match i with
    | true =>
      refine ⟨((half, 0) : Tor), ?_, ?_, ?_⟩
      · change (cH 0 '' closedBall 0 1) ∩ G = _
        rw [cH_closedBall]
        ext ⟨s, t⟩
        constructor
        · rintro ⟨ht, hG⟩
          have ht₀ : t = 0 := ht
          rcases hG with h | h
          · have hth : t = half := h
            exact absurd (hth.symm.trans ht₀) half_ne_zero
          · have hsh : s = half := h
            have hpt : ((s, t) : Tor) = (half, 0) := Prod.ext hsh ht₀
            exact hpt
        · intro h
          have hpt : ((s, t) : Tor) = (half, 0) := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpt
          exact ⟨rfl, Or.inr rfl⟩
      · rintro ⟨j, hj, _⟩
        exact absurd hj (not_isFoot j)
      · intro _
        change ((half, 0) : Tor) ∈ cV half '' ball 0 1
        rw [cV_ball]
        exact ⟨rfl, fun h ↦ half_ne_zero (Eq.symm h)⟩
    | false =>
      refine ⟨((0, half) : Tor), ?_, ?_, ?_⟩
      · change (cV 0 '' closedBall 0 1) ∩ G = _
        rw [cV_closedBall]
        ext ⟨s, t⟩
        constructor
        · rintro ⟨hs, hG⟩
          have hs₀ : s = 0 := hs
          rcases hG with h | h
          · have hth : t = half := h
            have hpt : ((s, t) : Tor) = (0, half) := Prod.ext hs₀ hth
            exact hpt
          · have hsh : s = half := h
            exact absurd (hsh.symm.trans hs₀) half_ne_zero
        · intro h
          have hpt : ((s, t) : Tor) = (0, half) := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpt
          exact ⟨rfl, Or.inl rfl⟩
      · rintro ⟨j, hj, _⟩
        exact absurd hj (not_isFoot j)
      · intro _
        change ((0, half) : Tor) ∈ cH half '' ball 0 1
        rw [cH_ball]
        exact ⟨fun h ↦ half_ne_zero (Eq.symm h), rfl⟩
  existsUnique_face _ := by
    refine ⟨(), ?_, fun _ _ ↦ rfl⟩
    exact ⟨not_isFoot _, half_mem_open2⟩
  exists_face _ _ :=
    ⟨(), half_mem_open2⟩

/-- The chart of `ℝ/ℤ` which takes a point to its representative in `(b, b + 1)`. Its inverse
takes a real number to its class modulo `ℤ`. -/
def cchart (b : ℝ) :
    OpenPartialHomeomorph Circ (EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2 fun _ ↦ L b z
  invFun e := ((e 0 : ℝ) : Circ)
  source := {z | z ≠ b}
  target := {e | e 0 ∈ Ioo b (b + 1)}
  map_source' z hz := ⟨lt_of_le_of_ne (L_mem b z).1 (Ne.symm (L_ne hz)), (L_mem b z).2⟩
  map_target' e he := coe_ne_of_mem he
  left_inv' z _ := coe_L b z
  right_inv' e he := by
    ext j
    rw [Subsingleton.elim j 0]
    exact L_coe (Ioo_subset_Ico_self he)
  open_source :=
    isOpen_ne_fun continuous_id continuous_const
  open_target :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  continuousOn_toFun z hz :=
    ((PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun _ ↦
        continuousAt_L hz)).continuousWithinAt
  continuousOn_invFun := ((AddCircle.continuous_mk' 1).comp
    (PiLp.continuous_apply 2 _ 0)).continuousOn

instance circCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ where
  atlas := range cchart
  chartAt z := cchart (base z)
  mem_chart_source z := ne_base z
  chart_mem_atlas z := ⟨base z, rfl⟩

/-- In the circle atlas, each change of chart agrees near any point with a translation. -/
theorem ctrans_eventuallyEq (b b' : ℝ)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : ((v 0 : ℝ) : Circ) ≠ b') :
    ∃ d, (fun u ↦ cchart b' ((cchart b).symm u)) =ᶠ[𝓝 v]
      fun u ↦ u + d := by
  have hcoord : Tendsto (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (𝓝 v) (𝓝 (v 0)) := by
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
      PiLp.continuous_apply 2 _ 0
    exact hcont.tendsto v
  have hdiv := (eventuallyEq_toIcoDiv_nhds one_pos b'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hv)).comp_tendsto hcoord
  refine ⟨WithLp.toLp 2 (fun _ ↦ -(toIcoDiv one_pos b' (v 0) : ℝ)), ?_⟩
  filter_upwards [hdiv] with u hu
  have hu' : toIcoDiv one_pos b' (u 0) = toIcoDiv one_pos b' (v 0) := hu
  ext j
  rw [Subsingleton.elim j 0]
  show L b' ((u 0 : ℝ) : Circ) = u 0 + -(toIcoDiv one_pos b' (v 0) : ℝ)
  rw [L_coe_eq', hu']
  ring

instance circManifold :
    IsManifold (𝓡 1) ∞ Circ := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩ u ⟨hu, -⟩
  rw [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨d, hd⟩ := ctrans_eventuallyEq b b' (v := u) hu.2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hd).contDiffWithinAt

/-- The circle oriented by declaring all charts positive; this is coherent because chart changes
are translations. -/
def circOrientation :
    HQFT.ManifoldOrientation (𝓡 1) Circ where
  sign _ := 1
  eventually_coherent p := by
    refine Eventually.of_forall fun q ↦ ?_
    obtain ⟨d, hd⟩ := ctrans_eventuallyEq (base p) (base q)
      (v := extChartAt (𝓡 1) p q)
      (by show ((L (base p) q : ℝ) : Circ) ≠ _; rw [coe_L]; exact ne_base q)
    have hderiv : tangentCoordChange (𝓡 1) p q q = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def,
        fderivWithin_of_mem_nhds (by
          rw [ModelWithCorners.range_eq_univ]
          exact univ_mem)]
      change fderiv ℝ (fun u ↦ cchart (base q) ((cchart (base p)).symm u)) _ = _
      rw [hd.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rw [hderiv, ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

theorem isPreconnected_univ_circ :
    IsPreconnected (univ : Set Circ) := by
  have h : IsPreconnected (arc 0 '' Icc (-1 : ℝ) 1) :=
    isPreconnected_Icc.image _ (continuous_arc 0).continuousOn
  rwa [image_arc_Icc 0] at h

/-- The X-manifold over `(ℝ/ℤ, 0)` given by the circle `ℝ/ℤ` itself: its base point is `0` and its
characteristic map is the identity. -/
def circleX :
    HQFT.XManifold.{0} Circ 0 1 where
  M := Circ
  orientation := circOrientation
  basepoints := {0}
  existsUnique_basepoint p := ⟨0, ⟨rfl, isPreconnected_univ_circ.subset_connectedComponent
      (mem_univ p) (mem_univ 0)⟩, fun _ hq ↦ hq.1⟩
  charMap := ContinuousMap.id Circ
  charMap_basepoint _ hp := hp

/-- The vertex of the circle: the 0-cell at `0`. -/
def d0 :
    PartialEquiv (Fin 0 → ℝ) Circ where
  toFun _ := 0
  invFun _ := 0
  source := ball 0 1
  target := {0}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' u _ := Subsingleton.elim _ u
  right_inv' _ hx := hx.symm

/-- The edge of the circle: the 1-cell covering everything except `0`. -/
def d1 :
    PartialEquiv (Fin 1 → ℝ) Circ where
  toFun u := arc 0 (u 0)
  invFun p := fun _ ↦ (arc 0).symm p
  source := ball 0 1
  target := {0}ᶜ
  map_source' u hu := (arc 0).map_source (mem_ball_one.1 hu)
  map_target' p hp := mem_ball_one.2 ((arc 0).map_target hp)
  left_inv' u hu := by
    funext j
    rw [Subsingleton.elim j 0]
    exact (arc 0).left_inv (mem_ball_one.1 hu)
  right_inv' p hp := (arc 0).right_inv hp

/-- Index types for the cells of the circle: a single vertex and a single edge. -/
def CCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- The characteristic map attached to each cell of the circle. -/
def CMap :
    (k : ℕ) → CCell k → PartialEquiv (Fin k → ℝ) Circ
  | 0, _ => d0
  | 1, _ => d1
  | _ + 2, e => Empty.elim e

theorem d0_closedBall :
    d0 '' closedBall 0 1 = {0} := by
  ext p
  constructor
  · rintro ⟨_, -, rfl⟩
    exact rfl
  · rintro rfl
    exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩

theorem d1_sphere :
    d1 '' sphere 0 1 = {0} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    show arc 0 (u 0) = 0
    rcases mem_sphere_one.1 hu with h | h
    · rw [h]; exact arc_neg_one 0
    · rw [h]; exact arc_one 0
  · exact singleton_subset_iff.2
      ⟨fun _ ↦ -1, mem_sphere_one.2 (Or.inl rfl), arc_neg_one 0⟩

theorem d1_closedBall :
    d1 '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  have hp : p ∈ arc 0 '' Icc (-1 : ℝ) 1 := by
    rw [image_arc_Icc 0]
    exact mem_univ p
  obtain ⟨r, hr, hrp⟩ := hp
  exact ⟨fun _ ↦ r, mem_closedBall_one.2 hr, hrp⟩

/-- The circle as a CW complex with the vertex `0` and one edge. -/
instance cwC :
    CWComplex (univ : Set Circ) :=
  CWComplex.mkFinite univ CCell CMap
    (Filter.eventually_atTop.2 ⟨2, fun m hm ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hj : IsEmpty (CCell (j + 2)) := inferInstanceAs (IsEmpty Empty)
      rwa [add_comm]⟩)
    (fun k ↦ by
      match k with
      | 0 => exact inferInstanceAs (Finite Unit)
      | 1 => exact inferInstanceAs (Finite Unit)
      | _ + 2 => exact inferInstanceAs (Finite Empty))
    (fun
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, x => x.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, _ => by
        have hcoord : Continuous fun u : Fin 1 → ℝ ↦ arc 0 (u 0) :=
          (continuous_arc 0).comp (continuous_apply 0)
        exact hcoord.continuousOn
      | _ + 2, x => x.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine continuousOn_pi.2 fun _ ↦ ?_
        exact continuousOn_arc_symm 0
      | _ + 2, x => x.elim)
    (by
      have key : Disjoint (d0 '' d0.source) (d1 '' d1.source) := by
        rw [d0.image_source_eq_target, d1.image_source_eq_target]
        show Disjoint ({0} : Set Circ) {0}ᶜ
        exact disjoint_compl_right
      intro σ _ τ _ hne
      match σ, τ with
      | ⟨0, ()⟩, ⟨0, ()⟩ => exact False.elim (hne rfl)
      | ⟨1, ()⟩, ⟨1, ()⟩ => exact False.elim (hne rfl)
      | ⟨0, ()⟩, ⟨1, ()⟩ =>
        exact Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1 key hp hp'
      | ⟨1, ()⟩, ⟨0, ()⟩ =>
        exact Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1 key hp' hp
      | ⟨_ + 2, e⟩, _ => exact e.elim
      | _, ⟨_ + 2, e⟩ => exact e.elim)
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]
        exact mapsTo_empty _ _
      | 1, _ => fun u hu ↦ by
        have hz : d1 u ∈ ({0} : Set Circ) := d1_sphere.subset (mem_image_of_mem _ hu)
        have hz' : d1 u ∈ CMap 0 () '' closedBall 0 1 := d0_closedBall.symm.subset hz
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), hz'⟩⟩
      | _ + 2, x => x.elim)
    (eq_univ_of_forall fun q ↦ by
      have hq : q ∈ d1 '' closedBall 0 1 := d1_closedBall.symm.subset (mem_univ q)
      exact mem_iUnion₂.2 ⟨1, (), hq⟩)

instance cwCircleX :
    CWComplex (univ : Set circleX.M) :=
  cwC

theorem vertices_circleX :
    vertices (univ : Set circleX.M) = {(0 : Circ)} := by
  ext q
  simp only [vertices, mem_iUnion]
  constructor
  · rintro ⟨v, hv⟩
    have hq : q ∈ d0 '' closedBall 0 1 := hv
    exact d0_closedBall.subset hq
  · rintro rfl
    have h0 : (0 : Circ) ∈ d0 '' closedBall 0 1 :=
      d0_closedBall.symm.subset (mem_singleton _)
    exact ⟨(() : CCell 0), h0⟩

/-- Every vertex of the circle is mapped to the base point `0` by the identity. -/
theorem id_vertex (x : vertices (univ : Set circleX.M)) :
    circleX.charMap x = (0 : Circ) := by
  have h := vertices_circleX.subset x.2
  exact h

/-- For an oriented edge `o` of the circle, the holonomy `g_o` of the identity map along `o`. -/
def circHol (o : OrientedEdge (univ : Set circleX.M)) :
    (FundamentalGroup Circ 0)ᵐᵒᵖ :=
  MulOpposite.op <| FundamentalGroup.fromPath <| Path.Homotopic.Quotient.mk <|
    (o.path.map circleX.charMap.continuous).cast
      (id_vertex o.src).symm (id_vertex o.tgt).symm

theorem circHol_false (x : cell (univ : Set circleX.M) 1) :
    circHol (x, false) =
      (circHol (x, true))⁻¹ :=
  rfl

/-- The holonomies of the identity map assembled into a π-system; the circle has no faces, so the
face relation is vacuous. -/
def circSystem :
    PiSystem (univ : Set circleX.M) (FundamentalGroup Circ 0)ᵐᵒᵖ where
  toFun := circHol
  map_rev := by
    rintro ⟨x, (_ | _)⟩
    · have hinv : circHol (x, true) = (circHol (x, false))⁻¹ := by
        rw [circHol_false x]
        exact (inv_inv _).symm
      exact hinv
    · exact circHol_false x
  prod_boundary f := (f : Empty).elim

theorem circPath_apply (x : cell (univ : Set circleX.M) 1) (t : unitInterval) :
    ((OrientedEdge.path
        ((x, true) : OrientedEdge (univ : Set circleX.M))) t : Circ) = ((t : ℝ) : Circ) := by
  show arc 0 (2 * (t : ℝ) - 1) = _
  rw [arc_apply, add_zero, show (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ) by ring]

/-- A trivialization of the circle exists: take the vertex `0`, the single edge with the direction
of the circle, and the π-system of the identity map. -/
theorem inhabitant_Trivialization :
    Nonempty (XManifold.Trivialization circleX) :=
  ⟨{ isCWDecomposition :=
      { hasRegularFaces := fun f ↦ (f : Empty).elim
        basepoints_subset := fun q hq ↦ by
          rw [vertices_circleX]; exact hq }
     system := circSystem
     isCharacteristic :=
       ⟨circleX.charMap, ⟨id_vertex, fun _ ↦ rfl⟩, ContinuousMap.HomotopicRel.refl _⟩
     k := 1
     edge := ⟨fun _ ↦ (() : CCell 1), fun _ ↦ 0, fun j ↦ Subsingleton.elim _ _,
       fun _ ↦ rfl⟩
     positive := fun _ ↦ true
     isPositive := fun e t ht0 ht1 ↦ by
      have hmem : (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨ht0.le, by simpa using ht1⟩
      have hbase : base ((t : ℝ) : Circ) = t + 1 / 2 := by
        rw [base, L_coe hmem]
      have hlt : (t : ℝ) < t + 1 / 2 := by linarith
      have hopen : IsOpen {u : unitInterval | (u : ℝ) < t + 1 / 2} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hnear : ∀ᶠ u : unitInterval in 𝓝 t, (u : ℝ) < t + 1 / 2 :=
        hopen.mem_nhds hlt
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with u hu hu'
      have htu : (t : ℝ) < u := hu
      have hu₁ : (u : ℝ) + 1 ∈ Ico ((t : ℝ) + 1 / 2) ((t : ℝ) + 1 / 2 + 1) :=
        ⟨by linarith, by linarith⟩
      have ht₁ : (t : ℝ) + 1 ∈ Ico ((t : ℝ) + 1 / 2) ((t : ℝ) + 1 / 2 + 1) :=
        ⟨by linarith, by linarith⟩
      rw [circPath_apply _ u, circPath_apply _ t]
      change 0 < ((((1 : ℤˣ) : ℤ) : ℝ)) *
        (L (base ((t : ℝ) : Circ)) ((u : ℝ) : Circ)
          - L (base ((t : ℝ) : Circ)) ((t : ℝ) : Circ))
      rw [hbase, ← AddCircle.coe_add_period 1 (u : ℝ), ← AddCircle.coe_add_period 1 (t : ℝ),
        L_coe hu₁, L_coe ht₁]
      norm_num
      exact htu }⟩

/-- A piecewise linear reparametrisation of `[0, 1]` for a single turn, taking `1/2`, `3/4`, `7/8`
to `1/4`, `1/2`, `3/4` respectively. -/
def psi0 (x : ℝ) : ℝ :=
  max (max (x / 2) (x - 1 / 4)) (2 * x - 1)

/-- `psi0` extended to the whole line by the rule `ψ(x + 1) = ψ(x) + 1`. -/
def psi (x : ℝ) : ℝ :=
  x + (psi0 (Int.fract x) - Int.fract x)

/-- The angle `θ(x) = π/4 - 2π ψ(x)`; it decreases, so the loop is traversed clockwise. -/
def ang (x : ℝ) : ℝ :=
  Real.pi / 4 - 2 * Real.pi * psi x

/-- The distance from the origin to the square `∂[-1, 1]²` along the direction `θ`. -/
def rad (θ : ℝ) : ℝ :=
  (max |Real.cos θ| |Real.sin θ|)⁻¹

/-- The square `∂[-1, 1]²`, parametrised clockwise. -/
def sig (x : ℝ) : Fin 2 → ℝ :=
  ![rad (ang x) * Real.cos (ang x),
    rad (ang x) * Real.sin (ang x)]

/-- The loop along which the face of `T` is attached. -/
def loop (x : ℝ) : Tor :=
  c2 0 (sig x)

theorem mpos (θ : ℝ) :
    0 < max |Real.cos θ| |Real.sin θ| := by
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have hs : Real.sin θ ≠ 0 := by
      intro hs
      have hsum := Real.sin_sq_add_cos_sq θ
      rw [hs, hc] at hsum
      norm_num at hsum
    exact lt_max_of_lt_right (abs_pos.2 hs)
  · exact lt_max_of_lt_left (abs_pos.2 hc)

theorem psi0_a {s : ℝ} (hs : s ≤ 1 / 2) :
    psi0 s = s / 2 := by
  unfold psi0
  exact le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
    (le_trans (le_max_left _ _) (le_max_left _ _))

theorem psi0_b {s : ℝ} (hl : 1 / 2 ≤ s) (hr : s ≤ 3 / 4) :
    psi0 s = s - 1 / 4 := by
  unfold psi0
  exact le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
    (le_trans (le_max_right _ _) (le_max_left _ _))

theorem psi0_c {s : ℝ} (hs : 3 / 4 ≤ s) :
    psi0 s = 2 * s - 1 := by
  unfold psi0
  exact le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
    (le_max_right _ _)

theorem psi0_strictMono :
    StrictMono psi0 := by
  intro x y hxy
  unfold psi0
  exact max_lt_max (max_lt_max (by linarith) (by linarith)) (by linarith)

theorem psi0_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ psi0 s := by
  unfold psi0
  exact le_max_of_le_left (le_max_of_le_left (by linarith))

theorem psi0_lt_one {s : ℝ} (hs : s < 1) :
    psi0 s < 1 := by
  unfold psi0
  exact max_lt_iff.2 ⟨max_lt_iff.2 ⟨by linarith, by linarith⟩, by linarith⟩

theorem psi_eq (x : ℝ) :
    psi x = ⌊x⌋ + psi0 (Int.fract x) := by
  unfold psi
  linarith [Int.floor_add_fract x]

theorem psi_strictMono :
    StrictMono psi := by
  intro x y hxy
  rw [psi_eq, psi_eq]
  rcases (Int.floor_mono hxy.le).eq_or_lt with hfl | hfl
  · have hfr : Int.fract x < Int.fract y := by
      unfold Int.fract
      rw [hfl]
      linarith
    have hlt := psi0_strictMono hfr
    rw [hfl]
    linarith
  · have hstep : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hfl
    linarith [psi0_lt_one (Int.fract_lt_one x), psi0_nonneg (Int.fract_nonneg y)]

theorem psi_add_one (x : ℝ) :
    psi (x + 1) = psi x + 1 := by
  simp only [psi, Int.fract_add_one]
  ring

theorem psi_of_mem {t : ℝ} (hl : 0 ≤ t) (hr : t < 1) :
    psi t = psi0 t := by
  have hfr : Int.fract t = t := Int.fract_eq_self.2 ⟨hl, hr⟩
  unfold psi
  rw [hfr]
  ring

theorem continuous_psi :
    Continuous psi := by
  refine continuous_id.add (ContinuousOn.comp_fract'' (f := fun r ↦ psi0 r - r) ?_ ?_)
  · exact Continuous.continuousOn (by unfold psi0; fun_prop)
  · rw [psi0_a (s := 0) (by norm_num), psi0_c (s := 1) (by norm_num)]
    norm_num

theorem continuous_ang :
    Continuous ang := by
  have hmul : Continuous fun x ↦ 2 * Real.pi * psi x :=
    continuous_const.mul continuous_psi
  exact continuous_const.sub hmul

theorem ang_strictAnti :
    StrictAnti ang := by
  intro x y hxy
  have hpos := mul_pos Real.pi_pos (sub_pos.2 (psi_strictMono hxy))
  unfold ang
  nlinarith [hpos]

theorem continuous_sig :
    Continuous sig := by
  have hcos : Continuous fun t ↦ Real.cos (ang t) := Real.continuous_cos.comp continuous_ang
  have hsin : Continuous fun t ↦ Real.sin (ang t) := Real.continuous_sin.comp continuous_ang
  have hrad : Continuous fun t ↦ rad (ang t) :=
    (hcos.abs.max hsin.abs).inv₀ fun t ↦ (mpos _).ne'
  refine continuous_pi fun j ↦ ?_
  fin_cases j
  · exact hrad.mul hcos
  · exact hrad.mul hsin

theorem continuous_loop :
    Continuous loop :=
  (continuous_c2 0).comp continuous_sig

theorem sig_periodic :
    Function.Periodic sig 1 := by
  intro t
  have hturn : ang (t + 1) = ang t - 2 * Real.pi := by
    rw [ang, ang, psi_add_one]
    ring
  simp only [sig, rad, hturn, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem sig_mem_sphere (x : ℝ) :
    sig x ∈ sphere (0 : Fin 2 → ℝ) 1 := by
  have hM := mpos (ang x)
  have hr : 0 < rad (ang x) := inv_pos.2 hM
  have hmax : max |sig x 0| |sig x 1| = 1 := by
    calc max |sig x 0| |sig x 1|
        = max |rad (ang x) * Real.cos (ang x)| |rad (ang x) * Real.sin (ang x)| := rfl
      _ = rad (ang x) * max |Real.cos (ang x)| |Real.sin (ang x)| := by
          rw [abs_mul, abs_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le]
      _ = 1 := by
          rw [rad]
          exact inv_mul_cancel₀ hM.ne'
  obtain ⟨h0, h1⟩ := max_le_iff.1 hmax.le
  rw [mem_sphere_iff', mem_ball_two, mem_closedBall_two]
  refine ⟨⟨abs_le.1 h0, abs_le.1 h1⟩, fun ⟨i0, i1⟩ ↦ ?_⟩
  have hlt : max |sig x 0| |sig x 1| < 1 := max_lt (abs_lt.2 i0) (abs_lt.2 i1)
  exact hlt.ne hmax

theorem ang_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.pi / 4 - 2 * Real.pi < ang x ∧
      ang x ≤ Real.pi / 4 := by
  have hang : ang x = Real.pi / 4 - 2 * Real.pi * psi0 x := by
    rw [ang, psi_of_mem hx0 hx1]
  have hge : 0 ≤ 2 * Real.pi * psi0 x :=
    mul_nonneg Real.two_pi_pos.le (psi0_nonneg hx0)
  have hlt : 2 * Real.pi * psi0 x < 2 * Real.pi :=
    mul_lt_of_lt_one_right Real.two_pi_pos (psi0_lt_one hx1)
  rw [hang]
  exact ⟨by linarith, by linarith⟩

theorem sig_injOn :
    InjOn sig (Ico 0 1) := by
  intro x hx y hy hxy
  have hX : rad (ang x) * Real.cos (ang x) = rad (ang y) * Real.cos (ang y) :=
    congrFun hxy 0
  have hY : rad (ang x) * Real.sin (ang x) = rad (ang y) * Real.sin (ang y) :=
    congrFun hxy 1
  have hrx : 0 < rad (ang x) := inv_pos.2 (mpos (ang x))
  have hry : 0 < rad (ang y) := inv_pos.2 (mpos (ang y))
  -- the difference of the two directions has sine zero and positive cosine
  have hzero : rad (ang x) * Real.sin (ang x - ang y) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos (ang y) * hY - Real.sin (ang y) * hX
  have hsin : Real.sin (ang x - ang y) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left hrx.ne'
  have hprod : rad (ang x) * Real.cos (ang x - ang y) = rad (ang y) := by
    rw [Real.cos_sub]
    linear_combination Real.cos (ang y) * hX + Real.sin (ang y) * hY
      + rad (ang y) * Real.sin_sq_add_cos_sq (ang y)
  have hpos : 0 < Real.cos (ang x - ang y) :=
    (mul_pos_iff_of_pos_left hrx).1 (hry.trans_eq hprod.symm)
  have hfac : (Real.cos (ang x - ang y) - 1) * (Real.cos (ang x - ang y) + 1) = 0 := by
    linear_combination Real.sin_sq_add_cos_sq (ang x - ang y)
      - Real.sin (ang x - ang y) * hsin
  have hsucc : 0 < Real.cos (ang x - ang y) + 1 := by linarith
  have hone : Real.cos (ang x - ang y) = 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hsucc.ne')
  obtain ⟨hxl, hxu⟩ := ang_mem hx.1 hx.2
  obtain ⟨hyl, hyu⟩ := ang_mem hy.1 hy.2
  have hdiff : ang x - ang y = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hone
  refine ang_strictAnti.injective ?_
  linarith

theorem sig_range :
    range sig = sphere (0 : Fin 2 → ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact sig_mem_sphere x
  · intro p hp
    rw [mem_sphere_iff', mem_ball_two, mem_closedBall_two] at hp
    obtain ⟨⟨hp0, hp1⟩, hout⟩ := hp
    have hle : max |p 0| |p 1| ≤ 1 := max_le (abs_le.2 hp0) (abs_le.2 hp1)
    have hsup : max |p 0| |p 1| = 1 := by
      by_contra hne
      obtain ⟨l0, l1⟩ := max_lt_iff.1 (hle.lt_of_ne hne)
      exact hout ⟨abs_lt.1 l0, abs_lt.1 l1⟩
    -- polar coordinates of `p`, with the angle in the range of `ang` on `[0, 1]`
    obtain ⟨r, θ, hr, hθ, hc, hs⟩ : ∃ r θ : ℝ, 0 ≤ r ∧
        θ ∈ Icc (Real.pi / 4 - 2 * Real.pi) (Real.pi / 4) ∧
        r * Real.cos θ = p 0 ∧ r * Real.sin θ = p 1 := by
      let w : ℂ := ⟨p 0, p 1⟩
      have hre : ‖w‖ * Real.cos (Complex.arg w) = p 0 := Complex.norm_mul_cos_arg w
      have him : ‖w‖ * Real.sin (Complex.arg w) = p 1 := Complex.norm_mul_sin_arg w
      have hlo : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
      have hhi : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
      have hpi := Real.pi_pos
      rcases le_total (Complex.arg w) (Real.pi / 4) with h | h
      · exact ⟨‖w‖, Complex.arg w, norm_nonneg w, ⟨by linarith, h⟩, hre, him⟩
      · refine ⟨‖w‖, Complex.arg w - 2 * Real.pi, norm_nonneg w,
          ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [Real.cos_sub_two_pi]
          exact hre
        · rw [Real.sin_sub_two_pi]
          exact him
    have hmul : r * max |Real.cos θ| |Real.sin θ| = 1 := by
      calc r * max |Real.cos θ| |Real.sin θ|
          = max |r * Real.cos θ| |r * Real.sin θ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]
        _ = 1 := by rw [hc, hs, hsup]
    have hrad : rad θ = r := by
      unfold rad
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    have hpsi0 : psi 0 = 0 := by
      rw [psi_of_mem le_rfl one_pos, psi0_a (s := 0) (by norm_num)]
      norm_num
    have hpsi1 : psi 1 = 1 := by
      simpa [hpsi0] using psi_add_one 0
    have hstart : ang 0 = Real.pi / 4 := by
      simp [ang, hpsi0]
    have hend : ang 1 = Real.pi / 4 - 2 * Real.pi := by
      rw [ang, hpsi1, mul_one]
    have hθ' : θ ∈ Icc (ang 1) (ang 0) := by
      rw [hstart, hend]
      exact hθ
    obtain ⟨x, -, hx⟩ :=
      intermediate_value_Icc' zero_le_one continuous_ang.continuousOn hθ'
    have hfst : sig x 0 = p 0 := by
      change rad (ang x) * Real.cos (ang x) = _
      rw [hx, hrad, hc]
    have hsnd : sig x 1 = p 1 := by
      change rad (ang x) * Real.sin (ang x) = _
      rw [hx, hrad, hs]
    exact ⟨x, funext (Fin.forall_fin_two.2 ⟨hfst, hsnd⟩)⟩

/-- The position on an edge as one side of the square is run through, namely
`u(x) = tan (π/4 - π x/2)`; it goes down from `1` to `-1`. -/
def u (x : ℝ) : ℝ :=
  Real.tan (Real.pi / 4 - Real.pi / 2 * x)

theorem beta_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.pi / 4 - Real.pi / 2 * x ∈
      Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
  have hgt : 0 < Real.pi / 2 * x := mul_pos Real.pi_div_two_pos hx.1
  have hlt : Real.pi / 2 * x < Real.pi / 2 :=
    mul_lt_of_lt_one_right Real.pi_div_two_pos hx.2
  exact ⟨by linarith, by linarith⟩

theorem beta_mem' {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.pi / 4 - Real.pi / 2 * x ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi := Real.pi_pos
  exact Ioo_subset_Ioo (by linarith) (by linarith) (beta_mem hx)

theorem u_strictAntiOn :
    StrictAntiOn u (Ioo 0 1) := by
  intro x hx y hy hxy
  have hlt : Real.pi / 4 - Real.pi / 2 * y < Real.pi / 4 - Real.pi / 2 * x := by
    nlinarith [mul_pos Real.pi_div_two_pos (sub_pos.2 hxy)]
  exact Real.strictMonoOn_tan (beta_mem' hy) (beta_mem' hx) hlt

theorem tan_mem {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    Real.tan φ ∈ Ioo (-1 : ℝ) 1 := by
  have hpi := Real.pi_pos
  obtain ⟨hl, hr⟩ := hφ
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = Real.tan (-(Real.pi / 4)) := by
          rw [Real.tan_neg, Real.tan_pi_div_four]
      _ < Real.tan φ :=
          Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hl
  · calc Real.tan φ < Real.tan (Real.pi / 4) :=
          Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr
      _ = 1 := Real.tan_pi_div_four

theorem u_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    u x ∈ Ioo (-1 : ℝ) 1 :=
  tan_mem (beta_mem hx)

theorem u_surj {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, u x = v := by
  have hpi := Real.pi_pos
  have hup : Real.arctan v < Real.pi / 4 :=
    (Real.arctan_strictMono hv.2).trans_eq Real.arctan_one
  have hlow : -(Real.pi / 4) < Real.arctan v := by
    calc -(Real.pi / 4) = Real.arctan (-1) := by
          rw [Real.arctan_neg, Real.arctan_one]
      _ < Real.arctan v := Real.arctan_strictMono hv.1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Real.pi / 2 * x = Real.pi / 4 - Real.arctan v :=
    ⟨(Real.pi / 2)⁻¹ * (Real.pi / 4 - Real.arctan v),
      mul_inv_cancel_left₀ Real.pi_div_two_pos.ne' _⟩
  have hpos : 0 < Real.pi / 2 * x := by linarith
  have hlt : Real.pi / 2 * x < Real.pi / 2 * 1 := by linarith
  refine ⟨x, ⟨(mul_pos_iff_of_pos_left Real.pi_div_two_pos).1 hpos,
    lt_of_mul_lt_mul_left hlt Real.pi_div_two_pos.le⟩, ?_⟩
  rw [u, hx, sub_sub_cancel, Real.tan_arctan]

theorem cos_pos_of_mem {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    0 < Real.cos φ := by
  have hpi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo (Ioo_subset_Ioo (by linarith) (by linarith) hφ)

theorem abs_sin_le {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    |Real.sin φ| ≤ Real.cos φ := by
  have hpos := cos_pos_of_mem hφ
  have htan := tan_mem hφ
  calc |Real.sin φ| = |Real.tan φ| * Real.cos φ := by
        rw [← Real.tan_mul_cos hpos.ne', abs_mul, abs_of_pos hpos]
    _ ≤ 1 * Real.cos φ :=
        mul_le_mul_of_nonneg_right (abs_le.2 ⟨htan.1.le, htan.2.le⟩) hpos.le
    _ = Real.cos φ := one_mul _

theorem tan_eq' {φ : ℝ} (_hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    (Real.cos φ)⁻¹ * Real.sin φ = Real.tan φ :=
  (inv_mul_eq_div _ _).trans (Real.tan_eq_sin_div_cos φ).symm

/-- The value of `rad` on any side of the square, in terms of the angle `φ` measured from the
middle of that side. -/
theorem sig_rot {φ θ k x : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4))
    (_hk : Real.cos θ = k * Real.cos φ ∨ Real.cos θ = k * Real.sin φ)
    (hθ : (|Real.cos θ| = Real.cos φ ∧ |Real.sin θ| = |Real.sin φ|) ∨
      (|Real.cos θ| = |Real.sin φ| ∧ |Real.sin θ| = Real.cos φ)) :
    rad θ = (Real.cos φ)⁻¹ := by
  have hmax : max |Real.cos θ| |Real.sin θ| = Real.cos φ := by
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hθ
    · rw [h₁, h₂]
      exact max_eq_left (abs_sin_le hφ)
    · rw [h₁, h₂]
      exact max_eq_right (abs_sin_le hφ)
  rw [rad, hmax]

theorem loop_eq (x : ℝ) :
    loop x = (arc 0 (sig x 0), arc 0 (sig x 1)) :=
  rfl

theorem side1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    loop (0 + (1 / 2 - 0) * x) =
      ((0 : Circ), arc 0 (u x)) := by
  obtain ⟨φ, hdef⟩ : ∃ φ : ℝ, φ = Real.pi / 4 - Real.pi / 2 * x := ⟨_, rfl⟩
  have hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    rw [hdef]
    exact beta_mem hx
  have hpos := cos_pos_of_mem hφ
  have hu : u x = Real.tan φ := by rw [u, hdef]
  have hang : ang (0 + (1 / 2 - 0) * x) = φ := by
    rw [hdef, ang, psi_of_mem (by nlinarith [hx.1]) (by nlinarith [hx.2]),
      psi0_a (by nlinarith [hx.2])]
    ring
  have hr : rad φ = (Real.cos φ)⁻¹ := by
    rw [rad, abs_of_pos hpos, max_eq_left (abs_sin_le hφ)]
  have h0 : rad φ * Real.cos φ = 1 := by
    rw [hr, inv_mul_cancel₀ hpos.ne']
  have h1 : rad φ * Real.sin φ = u x := by
    rw [hr, tan_eq' hφ, hu]
  have hloop : loop (0 + (1 / 2 - 0) * x) =
      (arc 0 (rad φ * Real.cos φ), arc 0 (rad φ * Real.sin φ)) := by
    rw [loop_eq, ← hang]
    rfl
  rw [hloop, h0, h1, arc_one]

theorem side2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    loop (1 / 2 + (3 / 4 - 1 / 2) * x) =
      (arc 0 (u x), (0 : Circ)) := by
  obtain ⟨φ, hdef⟩ : ∃ φ : ℝ, φ = Real.pi / 4 - Real.pi / 2 * x := ⟨_, rfl⟩
  have hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    rw [hdef]
    exact beta_mem hx
  have hpos := cos_pos_of_mem hφ
  have hu : u x = Real.tan φ := by rw [u, hdef]
  have hang : ang (1 / 2 + (3 / 4 - 1 / 2) * x) = φ - Real.pi / 2 := by
    rw [hdef, ang, psi_of_mem (by nlinarith [hx.1]) (by nlinarith [hx.2]),
      psi0_b (by nlinarith [hx.1]) (by nlinarith [hx.2])]
    ring
  have hr : rad (φ - Real.pi / 2) = (Real.cos φ)⁻¹ := by
    rw [rad, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, abs_neg, abs_of_pos hpos,
      max_eq_right (abs_sin_le hφ)]
  have h0 : rad (φ - Real.pi / 2) * Real.cos (φ - Real.pi / 2) = u x := by
    rw [hr, Real.cos_sub_pi_div_two, tan_eq' hφ, hu]
  have h1 : rad (φ - Real.pi / 2) * Real.sin (φ - Real.pi / 2) = -1 := by
    rw [hr, Real.sin_sub_pi_div_two, mul_neg, inv_mul_cancel₀ hpos.ne']
  have hloop : loop (1 / 2 + (3 / 4 - 1 / 2) * x) =
      (arc 0 (rad (φ - Real.pi / 2) * Real.cos (φ - Real.pi / 2)),
        arc 0 (rad (φ - Real.pi / 2) * Real.sin (φ - Real.pi / 2))) := by
    rw [loop_eq, ← hang]
    rfl
  rw [hloop, h0, h1, arc_neg_one]

theorem side3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    loop (3 / 4 + (7 / 8 - 3 / 4) * x) =
      ((0 : Circ), arc 0 (-u x)) := by
  obtain ⟨φ, hdef⟩ : ∃ φ : ℝ, φ = Real.pi / 4 - Real.pi / 2 * x := ⟨_, rfl⟩
  have hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    rw [hdef]
    exact beta_mem hx
  have hpos := cos_pos_of_mem hφ
  have hu : u x = Real.tan φ := by rw [u, hdef]
  have hang : ang (3 / 4 + (7 / 8 - 3 / 4) * x) = φ - Real.pi := by
    rw [hdef, ang, psi_of_mem (by nlinarith [hx.1]) (by nlinarith [hx.2]),
      psi0_c (by nlinarith [hx.1])]
    ring
  have hr : rad (φ - Real.pi) = (Real.cos φ)⁻¹ := by
    rw [rad, Real.sin_sub_pi, Real.cos_sub_pi, abs_neg, abs_neg, abs_of_pos hpos,
      max_eq_left (abs_sin_le hφ)]
  have h0 : rad (φ - Real.pi) * Real.cos (φ - Real.pi) = -1 := by
    rw [hr, Real.cos_sub_pi, mul_neg, inv_mul_cancel₀ hpos.ne']
  have h1 : rad (φ - Real.pi) * Real.sin (φ - Real.pi) = -u x := by
    rw [hr, Real.sin_sub_pi, mul_neg, tan_eq' hφ, hu]
  have hloop : loop (3 / 4 + (7 / 8 - 3 / 4) * x) =
      (arc 0 (rad (φ - Real.pi) * Real.cos (φ - Real.pi)),
        arc 0 (rad (φ - Real.pi) * Real.sin (φ - Real.pi))) := by
    rw [loop_eq, ← hang]
    rfl
  rw [hloop, h0, h1, arc_neg_one]

theorem side4 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    loop (7 / 8 + (1 - 7 / 8) * x) =
      (arc 0 (-u x), (0 : Circ)) := by
  obtain ⟨φ, hdef⟩ : ∃ φ : ℝ, φ = Real.pi / 4 - Real.pi / 2 * x := ⟨_, rfl⟩
  have hφ : φ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    rw [hdef]
    exact beta_mem hx
  have hpos := cos_pos_of_mem hφ
  have hu : u x = Real.tan φ := by rw [u, hdef]
  have hang : ang (7 / 8 + (1 - 7 / 8) * x) = φ - Real.pi - Real.pi / 2 := by
    rw [hdef, ang, psi_of_mem (by nlinarith [hx.1]) (by nlinarith [hx.2]),
      psi0_c (by nlinarith [hx.1])]
    ring
  have hcos : Real.cos (φ - Real.pi - Real.pi / 2) = -Real.sin φ := by
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi]
  have hsin : Real.sin (φ - Real.pi - Real.pi / 2) = Real.cos φ := by
    rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi, neg_neg]
  have hr : rad (φ - Real.pi - Real.pi / 2) = (Real.cos φ)⁻¹ := by
    rw [rad, hcos, hsin, abs_neg, abs_of_pos hpos, max_eq_right (abs_sin_le hφ)]
  have h0 : rad (φ - Real.pi - Real.pi / 2) *
      Real.cos (φ - Real.pi - Real.pi / 2) = -u x := by
    rw [hr, hcos, mul_neg, tan_eq' hφ, hu]
  have h1 : rad (φ - Real.pi - Real.pi / 2) *
      Real.sin (φ - Real.pi - Real.pi / 2) = 1 := by
    rw [hr, hsin, inv_mul_cancel₀ hpos.ne']
  have hloop : loop (7 / 8 + (1 - 7 / 8) * x) =
      (arc 0 (rad (φ - Real.pi - Real.pi / 2) * Real.cos (φ - Real.pi - Real.pi / 2)),
        arc 0 (rad (φ - Real.pi - Real.pi / 2) *
          Real.sin (φ - Real.pi - Real.pi / 2))) := by
    rw [loop_eq, ← hang]
    rfl
  rw [hloop, h0, h1, arc_one]

/-- The piece of the attaching loop between the parameters `p` and `q`, as a path whose parameter
is rescaled affinely to `[0, 1]`. -/
def seg (p q : ℝ) :
    Path (loop p) (loop q) where
  toFun x := loop (p + (q - p) * x)
  continuous_toFun := by
    have haff : Continuous fun x : unitInterval ↦ p + (q - p) * (x : ℝ) := by fun_prop
    exact continuous_loop.comp haff
  source' := by simp
  target' := by simp

theorem trans_seg {a b c : ℝ} (hmid : 2 * b = a + c)
    {y : Tor} (δ : Path (loop b) y)
    (hδ : ∀ w, δ w = loop (b + (c - b) * w)) (x : unitInterval) :
    ((seg a b).trans δ) x =
      loop (a + (c - a) * x) := by
  rw [Path.trans_apply]
  split_ifs
  · have hpt : a + (b - a) * (2 * (x : ℝ)) = a + (c - a) * (x : ℝ) := by
      linear_combination (x : ℝ) * hmid
    change loop (a + (b - a) * (2 * (x : ℝ))) = _
    exact congrArg loop hpt
  · refine (hδ _).trans (congrArg loop ?_)
    change b + (c - b) * (2 * (x : ℝ) - 1) = _
    linear_combination (1 - (x : ℝ)) * hmid

theorem traverses {x₀ x₁ : Tor} (δ : Path x₀ x₁) (e : TCell 1) (asc : Bool)
    (w : ℝ → ℝ)
    (hδ : ∀ r : unitInterval, (r : ℝ) ∈ Ioo 0 1 → δ r = TMap 0 1 e (fun _ ↦ w r))
    (hmaps : ∀ r ∈ Ioo (0 : ℝ) 1, w r ∈ Ioo (-1 : ℝ) 1)
    (hsurj : ∀ c ∈ Ioo (-1 : ℝ) 1, ∃ r ∈ Ioo (0 : ℝ) 1, w r = c)
    (hdir : if asc then StrictMonoOn w (Ioo 0 1)
      else StrictAntiOn w (Ioo 0 1)) :
    TraversesEdge (C := (univ : Set Tor)) δ
      (show cell (univ : Set Tor) 1 from e) asc := by
  have hreal : ∀ r : unitInterval, r ∈ Ioo (0 : unitInterval) 1 → (r : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    fun _ hr ↦ ⟨hr.1, hr.2⟩
  -- the coordinate of `δ r` in the open edge is `w r`
  have hcoord : ∀ r : unitInterval, r ∈ Ioo (0 : unitInterval) 1 →
      (map 1 (show cell (univ : Set Tor) 1 from e)).symm (δ r) 0 = w r := by
    intro r hr
    have hsource : (fun _ : Fin 1 ↦ w r) ∈ (TMap 0 1 e).source := by
      rw [source_T 0 1 e]
      exact mem_ball_one.2 (hmaps _ (hreal r hr))
    show (TMap 0 1 e).symm (δ r) 0 = w r
    rw [hδ r (hreal r hr)]
    exact congrFun ((TMap 0 1 e).left_inv hsource) 0
  refine ⟨?_, ?_⟩
  · ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨fun _ ↦ w r, mem_ball_one.2 (hmaps _ (hreal r hr)), (hδ r (hreal r hr)).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, hwr⟩ := hsurj _ (mem_ball_one.1 hv)
      refine ⟨⟨r, hr.1.le, hr.2.le⟩, ⟨hr.1, hr.2⟩, ?_⟩
      rw [hδ _ hr]
      congr 1
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hwr
  · cases asc
    · have hanti : StrictAntiOn w (Ioo 0 1) := hdir
      intro a ha b hb hab
      dsimp only
      rw [hcoord a ha, hcoord b hb]
      exact hanti (hreal a ha) (hreal b hb) hab
    · have hinc : StrictMonoOn w (Ioo 0 1) := hdir
      intro a ha b hb hab
      dsimp only
      rw [hcoord a ha, hcoord b hb]
      exact hinc (hreal a ha) (hreal b hb) hab

theorem sig_zero :
    sig 0 = ![1, 1] := by
  have hang : ang 0 = Real.pi / 4 := by
    rw [ang, psi_of_mem le_rfl one_pos,
      psi0_a (by norm_num)]
    ring
  have hpos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsc : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hone : rad (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 := by
    rw [rad, hsc, max_self, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  funext i
  fin_cases i
  · change rad (ang 0) * Real.cos (ang 0) = (1 : ℝ)
    rw [hang, hone]
  · change rad (ang 0) * Real.sin (ang 0) = (1 : ℝ)
    rw [hang, hsc, hone]

theorem loop_zero :
    loop 0 = ((0 : Circ), (0 : Circ)) := by
  rw [loop_eq, sig_zero]
  refine Prod.ext ?_ ?_
  · exact arc_one 0
  · exact arc_one 0

theorem loop_one :
    loop 0 = loop 1 := by
  have hper := sig_periodic 0
  rw [zero_add] at hper
  rw [loop_eq 0, loop_eq 1, hper]

theorem neg_u_strictMonoOn :
    StrictMonoOn (fun s ↦ -u s) (Ioo 0 1) := by
  intro a ha b hb hab
  have hlt := u_strictAntiOn ha hb hab
  exact neg_lt_neg hlt

theorem neg_u_surj {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, -u r = c := by
  obtain ⟨hlo, hhi⟩ := hc
  obtain ⟨r, hr, hur⟩ := u_surj (v := -c) ⟨by linarith, by linarith⟩
  exact ⟨r, hr, by linarith⟩

theorem neg_u_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    -u s ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := u_mem hs
  constructor <;> linarith

/-- The last of the four pieces of the loop, with its endpoint `loop 1` rewritten as `loop 0`. -/
def seg4 :
    Path (loop (7 / 8)) (loop 0) :=
  (seg (7 / 8) 1).cast rfl loop_one

theorem vertex_loop :
    loop 0 ∈ ⋃ c : cell (univ : Set Tor) 0, closedCell 0 c := by
  rw [loop_zero, mem_iUnion]
  refine ⟨(() : TCell 0), ?_⟩
  change ((0 : Circ), (0 : Circ)) ∈ c0 0 '' closedBall 0 1
  rw [c0_closedBall]
  rfl

/-- The edgepath given by the attaching loop of the face. Read clockwise, it spells
`V⁻¹ H⁻¹ V H`. -/
def facePath :
    Edgepath (univ : Set Tor) (loop 0) (loop 0) :=
  .cons (seg 0 (1 / 2)) false false (traverses _ false false u
    (fun r hr ↦ by
      rw [show (seg 0 (1 / 2)) r = loop (0 + (1 / 2 - 0) * r) from rfl, side1 hr]
      rfl)
    (fun _ ↦ u_mem) (fun _ ↦ u_surj)
    u_strictAntiOn) <|
  .cons (seg (1 / 2) (3 / 4)) true false (traverses _ true false u
    (fun r hr ↦ by
      rw [show (seg (1 / 2) (3 / 4)) r = loop (1 / 2 + (3 / 4 - 1 / 2) * r) from rfl,
        side2 hr]
      rfl)
    (fun _ ↦ u_mem) (fun _ ↦ u_surj)
    u_strictAntiOn) <|
  .cons (seg (3 / 4) (7 / 8)) false true (traverses _ false true (fun r ↦ -u r)
    (fun r hr ↦ by
      rw [show (seg (3 / 4) (7 / 8)) r = loop (3 / 4 + (7 / 8 - 3 / 4) * r) from rfl,
        side3 hr]
      rfl)
    (fun _ ↦ neg_u_mem) (fun _ ↦ neg_u_surj)
    neg_u_strictMonoOn) <|
  .cons seg4 true true (traverses _ true true (fun r ↦ -u r)
    (fun r hr ↦ by
      rw [show seg4 r = loop (7 / 8 + (1 - 7 / 8) * r) from rfl, side4 hr]
      rfl)
    (fun _ ↦ neg_u_mem) (fun _ ↦ neg_u_surj)
    neg_u_strictMonoOn) <|
  .nil (loop 0) vertex_loop

theorem facePath_apply (x : unitInterval) :
    facePath.toPath x = loop x := by
  have hlast : ∀ r, seg4 r = loop (7 / 8 + (1 - 7 / 8) * r) := fun _ ↦ rfl
  have htwo := trans_seg (a := 3 / 4) (b := 7 / 8) (c := 1) (by norm_num) seg4 hlast
  have hthree := trans_seg (a := 1 / 2) (b := 3 / 4) (c := 1) (by norm_num) _ htwo
  have hall := trans_seg (a := 0) (b := 1 / 2) (c := 1) (by norm_num) _ hthree
  have hpath : facePath.toPath = (seg 0 (1 / 2)).trans ((seg (1 / 2) (3 / 4)).trans
    ((seg (3 / 4) (7 / 8)).trans seg4)) := rfl
  rw [hpath, hall]
  congr 1
  ring

/-- The boundary word `V⁻¹ H⁻¹ V H` of the face, where `false` stands for `V` and `true`
for `H`. -/
def faceWord :
    List (OrientedEdge (univ : Set Tor)) :=
  [((false : TCell 1), false), ((true : TCell 1), false),
    ((false : TCell 1), true), ((true : TCell 1), true)]

/-- Half the identity: in a chart, this is the derivative of the face's characteristic map. -/
def Dface :
    (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
  (1 / 2 : ℝ) •
    (EuclideanSpace.equiv (Fin (1 + 1)) ℝ).symm.toContinuousLinearMap

theorem hasFDerivAt_face (F : cell (univ : Set torus.W) 2) :
    HasFDerivAt (extChartAt (𝓡∂ (1 + 1)) (map 2 F 0) ∘ map 2 F) Dface 0 := by
  have hbase : base (arc 0 0) = 1 := by
    rw [base, arc_apply, add_zero,
      L_coe ⟨by norm_num, by norm_num⟩]
    norm_num
  -- the lift of the arc to `[1, 2)`
  have hL : ∀ r ∈ Ioo (-1 : ℝ) 1, L 1 (arc 0 r) = (r + 1) / 2 + 1 := by
    intro r hr
    rw [arc_apply, add_zero, ← AddCircle.coe_add_period 1 ((r + 1) / 2),
      L_coe ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  have haff : HasFDerivAt (fun v ↦ vec (3 / 2) (3 / 2) + Dface v) Dface 0 :=
    Dface.hasFDerivAt.const_add _
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) one_pos] with v hv
  obtain ⟨hv0, hv1⟩ := mem_ball_two.1 hv
  show vec (L (base (arc 0 0)) (arc 0 (v 0)) + 1 - base (arc 0 0))
    (L (base (arc 0 0)) (arc 0 (v 1)) + 1 - base (arc 0 0)) = _
  rw [hbase, hL _ hv0, hL _ hv1]
  ext i
  fin_cases i
  all_goals simp [Dface, vec] <;> ring

/-- The face of `T` has oriented boundary word `V⁻¹ H⁻¹ V H`. The word is read clockwise, since
the characteristic map `c2 0` preserves the orientation of the torus. -/
theorem torus_word (F : cell (univ : Set torus.W) 2)
    (l : List (OrientedEdge (univ : Set torus.W))) (hl : l = faceWord) :
    torus.IsOrientedBoundaryWord F l := by
  subst hl
  have hface := hasFDerivAt_face F
  refine LatticeSanity.isOrientedBoundaryWord_of_strictAnti sig (fun r ↦ rad (ang r)) ang
    (loop 0) facePath continuous_sig sig_periodic sig_injOn sig_range
    facePath_apply rfl (fun r ↦ ⟨inv_pos.2 (mpos _), rfl⟩) ang_strictAnti 0 _
    (mem_ball_self one_pos) hface ?_
  simp [Dface, torus, torusOrientation]

/-- The closed X-surface over `X = ℝ²/ℤ²` whose surface is the torus and whose characteristic
map is the identity. -/
def torusX :
    XSurface.{0} Tor ((0 : Circ), (0 : Circ)) where
  toCobordism := torus
  charMap := ContinuousMap.id Tor
  charMap_basepoint₀ q := (show Empty from q).elim
  charMap_basepoint₁ q := (show Empty from q).elim

instance cwTorusX :
    CWComplex (univ : Set torusX.W) :=
  cwT

/-- The slots met by the sides of the face, in order: `(0, 1)`, `(1, 0)`, `(0, 0)`, `(1, 1)`. -/
def fl :
    Fin 4 → Fin 2 × Fin 2 :=
  ![(0, 1), (1, 0), (0, 0), (1, 1)]

/-- The four flags of the single face, matched with the slots of the two interior edges. -/
def flagEquiv :
    (Σ _ : Unit, Fin 4) ≃ Fin 0 ⊕ (Fin 2 × Fin 2) ⊕ Fin 0 :=
  Equiv.ofBijective (fun f ↦ .inr (.inl (fl f.2))) (by decide)

/-- Flag data consisting of a single four-sided cell. -/
def faceData :
    FlagData 0 2 0 where
  Cell := Unit
  sides _ := 4
  flag := flagEquiv

/-- The oriented edge of `T` in each slot; `V` is edge `0` and `H` is edge `1`. -/
def edgeT :
    Fin 0 ⊕ (Fin 2 × Fin 2) ⊕ Fin 0 → OrientedEdge (univ : Set torusX.W)
  | .inl k => k.elim0
  | .inr (.inl (i, s)) =>
    ((decide (i = 1) : TCell 1), xor (decide (s = 0)) (decide (i = 1)))
  | .inr (.inr k) => k.elim0

/-- The subcomplex of `T` without any cells. -/
def emptySub :
    RelCWComplex.Subcomplex (univ : Set torusX.W) where
  carrier := ∅
  I _ := ∅
  closed' := isClosed_empty
  union' := by simp

/-- A flag presentation of a closed X-surface: the grid `T` of the torus, which has one vertex,
the edges `V` and `H`, and one square face, read clockwise as `V⁻¹ H⁻¹ V H`. -/
theorem inhabitant_XSurfaceFlagPresentation :
    Nonempty (XSurface.FlagPresentation torusX 0 2 0) :=
  ⟨{ faceData with
    isCWDecomposition :=
      { hasRegularFaces := fun F ↦
          ⟨faceWord, by simp [faceWord],
            LatticeSanity.isBoundaryWord_of_isOriented (torus_word F _ rfl)⟩
        boundary_subcomplex :=
          ⟨emptySub, by
            change (∅ : Set Tor) = range torus.incl₀ ∪ range torus.incl₁
            rw [range_eq_empty_iff.2
              (inferInstanceAs (IsEmpty Empty)), empty_union]
            exact (range_eq_empty_iff.2
              (inferInstanceAs (IsEmpty Empty))).symm⟩
        basepoints_subset := by
          rintro _ (⟨q, -, -⟩ | ⟨q, -, -⟩) <;> exact (show Empty from q).elim }
    edge := edgeT
    rev_edge := by
      intro k
      fin_cases k <;> rfl
    bijective := by
      refine ⟨?_, fun c ↦ ?_⟩
      · rintro (k | a | k) (l | b | l) hab
        all_goals first | exact k.elim0 | exact l.elim0 | skip
        fin_cases a <;> fin_cases b <;>
          first
          | rfl
          | exact absurd hab Bool.false_ne_true
          | exact absurd hab.symm Bool.false_ne_true
      · change Bool at c
        cases c
        · exact ⟨.inr (.inl 0), rfl⟩
        · exact ⟨.inr (.inl 1), rfl⟩
    cellEquiv :=
      ⟨fun _ ↦ (() : TCell 2), fun _ ↦ (),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    isOrientedBoundaryWord _ := torus_word _ _ rfl
    incoming := fun k ↦ k.elim0
    outgoing := fun k ↦ k.elim0 }⟩

theorem arc_val (θ r x : ℝ) (hx : (r + 1) / 2 + θ = x) :
    arc (θ : Circ) r = (x : Circ) := by
  subst hx
  rw [arc_apply, ← AddCircle.coe_add]

theorem coe_shift (x : ℝ) :
    (x : Circ) = ((x + 1 : ℝ) : Circ) :=
  Eq.symm (AddCircle.coe_add_period 1 x)

theorem base_zero :
    base 0 = 1 / 2 := by
  rw [base, ← AddCircle.coe_zero, L_coe ⟨le_rfl, by norm_num⟩]
  norm_num

theorem base_half :
    base half = 1 := by
  rw [base, half, L_coe ⟨by norm_num, by norm_num⟩]
  norm_num

theorem coe_one' :
    ((1 : ℝ) : Circ) = 0 :=
  AddCircle.coe_period 1

theorem arc_val0 (r x : ℝ) (hx : (r + 1) / 2 = x) :
    arc 0 r = (x : Circ) := by
  subst hx
  rw [arc_apply, add_zero]

/-- The point `(1/2, 0)`, where the loop `x = 1/2` meets the edge `y = 0`. -/
def pV :
    torus.W :=
  (half, (0 : Circ))

/-- The point `(0, 1/2)`, where the loop `y = 1/2` meets the edge `x = 0`. -/
def pH :
    torus.W :=
  ((0 : Circ), half)

theorem deriv_affine (f : ℝ → EuclideanSpace ℝ (Fin (1 + 1)))
    (α β γ δ : ℝ)
    (hf : ∀ r ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      f r = vec (α * r + β) (γ * r + δ)) :
    HasDerivWithinAt f (vec α γ)
      (Icc 0 1) (1 / 2) := by
  have hline : HasDerivAt (fun r : ℝ ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vec α γ)) r + vec β δ) (vec α γ) (1 / 2) := by
    have hlin := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vec α γ)).hasFDerivAt
      (x := (1 / 2 : ℝ))
    have hd := hlin.hasDerivAt.add_const (vec β δ)
    simpa using hd
  have hnhds : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine (hline.congr_of_eventuallyEq ?_).hasDerivWithinAt
  filter_upwards [hnhds] with r hr
  rw [hf r hr]
  ext i
  fin_cases i
  all_goals simp [vec] <;> ring

/-- The chart at the crossing `(0, 1/2)`, computed on nearby points. -/
theorem chartH {x y : ℝ}
    (hx : x ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1))
    (hy : y ∈ Ico (1 : ℝ) (1 + 1)) :
    extChartAt (𝓡∂ (1 + 1)) pH
        (show torus.W from ((x : Circ), (y : Circ))) =
      vec (x + 1 / 2) y := by
  have ex : x + 1 - 1 / 2 = x + 1 / 2 := by ring
  have ey : y + 1 - 1 = y := by ring
  change vec (L (base 0) x + 1 - base 0) (L (base half) y + 1 - base half) = _
  rw [base_zero, base_half, L_coe hx, L_coe hy, ex, ey]

/-- The chart at the crossing `(1/2, 0)`, computed on nearby points. -/
theorem chartV {x y : ℝ}
    (hx : x ∈ Ico (1 : ℝ) (1 + 1))
    (hy : y ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1)) :
    extChartAt (𝓡∂ (1 + 1)) pV
        (show torus.W from ((x : Circ), (y : Circ))) =
      vec x (y + 1 / 2) := by
  have ex : x + 1 - 1 = x := by ring
  have ey : y + 1 - 1 / 2 = y + 1 / 2 := by ring
  change vec (L (base half) x + 1 - base half) (L (base 0) y + 1 - base 0) = _
  rw [base_zero, base_half, L_coe hx, L_coe hy, ex, ey]

/-- The dual edge `e*` of an edge `e` of the skeleton: the loop `y = 1/2` goes to the edge
`x = 0`, and the loop `x = 1/2` goes to the edge `y = 0` with its direction reversed. -/
def dualEquiv :
    OrientedEdge skel.carrier ≃ OrientedEdge (univ : Set torus.W) where
  toFun a := ((!(a.1 : Bool) : TCell 1), cond (a.1 : Bool) a.2 (!a.2))
  invFun a := ((!(a.1 : Bool) : GCell 1), cond (a.1 : Bool) (!a.2) a.2)
  left_inv a := by
    obtain ⟨c, d⟩ := a
    change Bool at c
    cases c <;> cases d <;> rfl
  right_inv a := by
    obtain ⟨c, d⟩ := a
    change Bool at c
    cases c <;> cases d <;> rfl

theorem interV :
    closedCell 1
        (show cell (univ : Set torus.W) 1 from (false : TCell 1)) ∩
      skel.carrier = {pH} := by
  change cV 0 '' closedBall 0 1 ∩ G = _
  rw [cV_closedBall]
  ext ⟨a, b⟩
  simp only [mem_inter_iff, G, mem_ofPred_eq, mem_union]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨rfl, hb | h0⟩
    · rw [hb]; rfl
    · exact absurd h0.symm half_ne_zero
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    exact ⟨rfl, Or.inl rfl⟩

theorem interH :
    closedCell 1
        (show cell (univ : Set torus.W) 1 from (true : TCell 1)) ∩
      skel.carrier = {pV} := by
  change cH 0 '' closedBall 0 1 ∩ G = _
  rw [cH_closedBall]
  ext ⟨a, b⟩
  simp only [mem_inter_iff, G, mem_ofPred_eq, mem_union]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨rfl, h0 | ha⟩
    · exact absurd h0.symm half_ne_zero
    · rw [ha]; rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    exact ⟨rfl, Or.inr rfl⟩

/-- The midpoint `1/2` of the unit interval. -/
def mid :
    unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

theorem mem_I {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := ht
  constructor <;> linarith

theorem isOrientedDual_skel :
    skel.IsOrientedDual dualEquiv := by
  -- each arc is at its midpoint when the parameter is `1/2`
  have edgeMid : ∀ u : ℝ, u = 1 / 2 → arc 0 (2 * u - 1) = half := by
    rintro u rfl
    exact arc_val0 _ (1 / 2) (by norm_num)
  have loopMid : ∀ u : ℝ, u = 1 / 2 → arc half (2 * u - 1) = 0 := by
    rintro u rfl
    rw [half, arc_val _ _ 1 (by norm_num), coe_one']
  -- so the edges and the loops pass through the two crossings
  have onEdgeV : ∀ u : ℝ, u = 1 / 2 →
      ((arc 0 (2 * u - 1), (0 : Circ)) : Tor) = (half, (0 : Circ)) :=
    fun u hu ↦ by rw [edgeMid u hu]
  have onLoopV : ∀ u : ℝ, u = 1 / 2 →
      ((half, arc half (2 * u - 1)) : Tor) = (half, (0 : Circ)) :=
    fun u hu ↦ by rw [loopMid u hu]
  have onEdgeH : ∀ u : ℝ, u = 1 / 2 →
      (((0 : Circ), arc 0 (2 * u - 1)) : Tor) = ((0 : Circ), half) :=
    fun u hu ↦ by rw [edgeMid u hu]
  have onLoopH : ∀ u : ℝ, u = 1 / 2 →
      ((arc half (2 * u - 1), half) : Tor) = ((0 : Circ), half) :=
    fun u hu ↦ by rw [loopMid u hu]
  -- a reversed path still has its parameter near the middle
  have hrev : ∀ r ∈ Ioo (1 / 4 : ℝ) (3 / 4), 1 - r ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
    fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  -- coordinates of the loops and the edges in the charts at the crossings
  have loopV : ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ {x y : ℝ}, 3 / 2 = x → s + 1 = y →
      extChartAt (𝓡∂ (1 + 1)) pV
        (show torus.W from (half, arc half (2 * s - 1))) = vec x y := by
    rintro s hs x y rfl rfl
    rw [half, arc_val _ _ (s + 1 / 2) (by ring), coe_shift (1 / 2),
      chartV ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact congrArg₂ vec (by norm_num) (by ring)
  have edgeV : ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ {x y : ℝ}, s + 1 = x → 3 / 2 = y →
      extChartAt (𝓡∂ (1 + 1)) pV
        (show torus.W from (arc 0 (2 * s - 1), (0 : Circ))) = vec x y := by
    rintro s hs x y rfl rfl
    rw [arc_val0 _ s (by ring), coe_shift s, ← coe_one',
      chartV ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩]
    exact congrArg₂ vec rfl (by norm_num)
  have loopH : ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ {x y : ℝ}, s + 1 = x → 3 / 2 = y →
      extChartAt (𝓡∂ (1 + 1)) pH
        (show torus.W from (arc half (2 * s - 1), half)) = vec x y := by
    rintro s hs x y rfl rfl
    rw [half, arc_val _ _ (s + 1 / 2) (by ring), coe_shift (1 / 2),
      chartH ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩]
    exact congrArg₂ vec (by ring) (by norm_num)
  have edgeH : ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ {x y : ℝ}, 3 / 2 = x → s + 1 = y →
      extChartAt (𝓡∂ (1 + 1)) pH
        (show torus.W from ((0 : Circ), arc 0 (2 * s - 1))) = vec x y := by
    rintro s hs x y rfl rfl
    rw [arc_val0 _ s (by ring), coe_shift s, ← coe_one',
      chartH ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact congrArg₂ vec (by norm_num) rfl
  rintro ⟨c, d⟩
  change Bool at c
  refine ⟨by cases c <;> cases d <;> rfl, ?_⟩
  cases c
  · -- the crossing `pV` of the loop `x = 1/2` and the edge `y = 0`
    refine ⟨pV, ?_, fun _ ↦ ?_,
      fun ⟨w, hw, _⟩ ↦ False.elim (not_isFoot w hw), mid, mid, ?_⟩
    · cases d <;> exact interH
    · change ((half, 0) : Tor) ∈ cV half '' ball 0 1
      rw [cV_ball]
      exact ⟨rfl, fun h ↦ half_ne_zero h.symm⟩
    cases d
    · refine ⟨vec 0 (-1), vec 1 0, onEdgeV (1 / 2) rfl,
        onLoopV (1 - 1 / 2) (by norm_num), ?_, ?_, ?_⟩
      · exact deriv_affine _ 0 (3 / 2) (-1) 2 fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact loopV (1 - r) (hrev r hr) (by ring) (by ring)
      · exact deriv_affine _ 1 1 0 (3 / 2) fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact edgeV r hr (by ring) (by ring)
      · simp [vec, torusOrientation, torus]
    · refine ⟨vec 0 1, vec (-1) 0, onEdgeV (1 - 1 / 2) (by norm_num),
        onLoopV (1 / 2) rfl, ?_, ?_, ?_⟩
      · exact deriv_affine _ 0 (3 / 2) 1 1 fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact loopV r hr (by ring) (by ring)
      · exact deriv_affine _ (-1) 2 0 (3 / 2) fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact edgeV (1 - r) (hrev r hr) (by ring) (by ring)
      · simp [vec, torusOrientation, torus]
  · -- the crossing `pH` of the loop `y = 1/2` and the edge `x = 0`
    refine ⟨pH, ?_, fun _ ↦ ?_,
      fun ⟨w, hw, _⟩ ↦ False.elim (not_isFoot w hw), mid, mid, ?_⟩
    · cases d <;> exact interV
    · change ((0, half) : Tor) ∈ cH half '' ball 0 1
      rw [cH_ball]
      exact ⟨fun h ↦ half_ne_zero h.symm, rfl⟩
    cases d
    · refine ⟨vec (-1) 0, vec 0 (-1), onEdgeH (1 - 1 / 2) (by norm_num),
        onLoopH (1 - 1 / 2) (by norm_num), ?_, ?_, ?_⟩
      · exact deriv_affine _ (-1) 2 0 (3 / 2) fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact loopH (1 - r) (hrev r hr) (by ring) (by ring)
      · exact deriv_affine _ 0 (3 / 2) (-1) 2 fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact edgeH (1 - r) (hrev r hr) (by ring) (by ring)
      · simp [vec, torusOrientation, torus]
    · refine ⟨vec 1 0, vec 0 1, onEdgeH (1 / 2) rfl,
        onLoopH (1 / 2) rfl, ?_, ?_, ?_⟩
      · exact deriv_affine _ 1 1 0 (3 / 2) fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact loopH r hr (by ring) (by ring)
      · exact deriv_affine _ 0 (3 / 2) 1 1 fun r hr ↦ by
          rw [Function.comp_apply, Path.extend_apply _ (mem_I hr)]
          exact edgeH r hr (by ring) (by ring)
      · simp [vec, torusOrientation, torus]

theorem tgt_G (a : OrientedEdge skel.carrier) :
    (a.tgt : torus.W) = ((half, half) : Tor) := by
  have hstart : arc half ((-1 : Fin 1 → ℝ) 0) = half := by
    rw [Pi.neg_apply, Pi.one_apply]
    exact arc_neg_one half
  have hend : arc half ((1 : Fin 1 → ℝ) 0) = half := by
    rw [Pi.one_apply]
    exact arc_one half
  obtain ⟨c, d⟩ := a
  change Bool at c
  cases c <;> cases d
  · change (half, arc half ((-1 : Fin 1 → ℝ) 0)) = ((half, half) : Tor)
    rw [hstart]
  · change (half, arc half ((1 : Fin 1 → ℝ) 0)) = ((half, half) : Tor)
    rw [hend]
  · change (arc half ((-1 : Fin 1 → ℝ) 0), half) = ((half, half) : Tor)
    rw [hstart]
  · change (arc half ((1 : Fin 1 → ℝ) 0), half) = ((half, half) : Tor)
    rw [hend]

open HQFT.Cobordism.Skeleton in
/-- A flag presentation of the skeleton `Γ = {y = 1/2} ∪ {x = 1/2}` of the torus. Four oriented
loops come in at its only vertex; taken against the orientation, they are dual to the letters of
the clockwise word `V⁻¹ H⁻¹ V H` around the face of `T = T_Γ`. -/
theorem inhabitant_FlagPresentation :
    Nonempty (FlagPresentation skel 2) :=
  ⟨{ faceData with
    edge := ⟨fun i ↦ (decide (i = 0) : GCell 1), fun e ↦ cond (e : Bool) 0 1,
      fun i ↦ by fin_cases i <;> rfl, fun e ↦ by change Bool at e; cases e <;> rfl⟩
    vertex :=
      ⟨fun _ ↦ (() : GCell 0), fun _ ↦ (),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    incoming := fun _ k ↦ ⟨fl k, rfl, tgt_G _⟩
    isDualDecomposition :=
      isDualDecomposition_skel
    dual := dualEquiv, isOrientedDual := isOrientedDual_skel
    face :=
      ⟨fun _ ↦ (() : TCell 2), fun _ ↦ (),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    vertex_mem_face _ := half_mem_open2
    isOrientedBoundaryWord := fun x ↦ torus_word _ _ (by fin_cases x; rfl) }⟩

open scoped TensorProduct DirectSum

/-- `ℚ` as an algebra graded by the trivial group, with `ℚ` itself as the single piece. -/
def triv :
    Unit → Submodule ℚ ℚ :=
  fun _ ↦ ⊤

/-- The number `1`, as an element of a piece of `ℚ`. -/
def one (i : Unit) :
    triv i :=
  ⟨1, Submodule.mem_top⟩

theorem isGroupGraded_triv :
    IsGroupGradedAlgebra triv where
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ ↦ Submodule.mem_top
  independent :=
    iSupIndep_subsingleton _
  iSup_eq_top := iSup_const
  finite _ := inferInstance
  projective _ := inferInstance

/-- Left multiplication by `q` has trace `q` on each piece of `ℚ`. -/
theorem pieceTrace_mulLeftOn (i : Unit) (q : triv 1) :
    isGroupGraded_triv.pieceTrace i (isGroupGraded_triv.mulLeftOn i q) = q := by
  have hrank : Module.finrank ℚ (triv i) = 1 :=
    (finrank_top ℚ ℚ).trans (Module.finrank_self ℚ)
  have htrace : LinearMap.projectiveTrace ℚ (triv i) = LinearMap.trace ℚ (triv i) := by
    rw [LinearMap.trace_eq_contract']
    rfl
  have hid : LinearMap.projectiveTrace ℚ (triv i) LinearMap.id = (1 : ℚ) := by
    rw [htrace, LinearMap.trace_id, hrank, Nat.cast_one]
  have hscalar : isGroupGraded_triv.mulLeftOn i q = (q : ℚ) • LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext (by
      simp [smul_eq_mul, IsGroupGradedAlgebra.mulLeftOn])
  rw [hscalar, map_smul]
  change (q : ℚ) • LinearMap.projectiveTrace ℚ (triv i) LinearMap.id = q
  rw [hid, smul_eq_mul, mul_one]

theorem traceForm_triv (i : Unit) (x : triv i) (y : triv i⁻¹) :
    isGroupGraded_triv.traceForm i x y = (x : ℚ) * y := by
  rw [IsGroupGradedAlgebra.traceForm_apply]
  exact pieceTrace_mulLeftOn i _

/-- The trivially graded algebra `ℚ` is biangular, its form being the product
`η (a, b) = a b`. -/
theorem bi :
    IsBiangularAlgebra triv where
  toIsGroupGradedAlgebra :=
    isGroupGraded_triv
  trace_eq q i :=
    (pieceTrace_mulLeftOn i q).trans (pieceTrace_mulLeftOn 1 q).symm
  isPerfPair i := by
    refine LinearMap.IsPerfPair.of_injective (fun x y hxy ↦ ?_) (fun x y hxy ↦ ?_)
    · have h := LinearMap.congr_fun hxy (one _)
      rw [traceForm_triv, traceForm_triv] at h
      refine Subtype.ext ?_
      simpa [one] using h
    · have h := LinearMap.congr_fun hxy (one _)
      rw [LinearMap.flip_apply, LinearMap.flip_apply, traceForm_triv, traceForm_triv] at h
      refine Subtype.ext ?_
      simpa [one] using h

/-- A tensor of two pieces of `ℚ` is the multiple of `1 ⊗ 1` by its value under `η`. -/
theorem tensor_eq_smul (i : Unit) (z : triv i ⊗[ℚ] triv i⁻¹) :
    z = TensorProduct.lift (isGroupGraded_triv.traceForm i) z • (one i ⊗ₜ[ℚ] one i⁻¹) := by
  induction z using TensorProduct.induction_on with
  | tmul u v =>
    rw [TensorProduct.lift.tmul, traceForm_triv,
      ← TensorProduct.smul_tmul_smul]
    congr 1
    all_goals exact Subtype.ext (by simp [one])
  | add u v hu hv => rw [map_add, add_smul, ← hu, ← hv]
  | zero => rw [map_zero, zero_smul]

/-- For `ℚ`, the canonical element equals `1 ⊗ 1`. -/
theorem canonicalElement_triv (i : Unit) :
    bi.canonicalElement i = one i ⊗ₜ[ℚ] one i⁻¹ := by
  have hη : TensorProduct.lift (isGroupGraded_triv.traceForm i)
      (bi.canonicalElement i) = 1 := by
    rw [LatticeSanity.lift_traceForm_canonicalElement,
      ← LatticeSanity.mulLeftOn_one bi.toIsGroupGradedAlgebra i]
    exact pieceTrace_mulLeftOn i (one 1)
  rw [tensor_eq_smul i (bi.canonicalElement i), hη, one_smul]

/-- Each face form of `ℚ` sends `1 ⊗ ⋯ ⊗ 1` to `1`. -/
theorem cyclicForm_one (k : ℕ) :
    bi.toIsGroupGradedAlgebra.cyclicForm k (fun _ ↦ 1) = 1 := by
  have hproj : bi.toIsGroupGradedAlgebra.proj 1 (1 : ℚ) = one 1 :=
    LatticeSanity.proj_of_mem isGroupGraded_triv 1 (one 1)
  rw [IsGroupGradedAlgebra.cyclicForm,
    LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  simp only [List.ofFn_const, List.prod_replicate, one_pow, LinearMap.comp_apply, hproj]
  exact (pieceTrace_mulLeftOn 1 (one 1)).trans rfl

/-- The tensor `1 ⊗ ⋯ ⊗ 1` with `k` factors, inside the graded ring `⨁ j, ⨂ʲ ℚ`. -/
def eT (k : ℕ) :
    ⨁ j, ⨂[ℚ]^j ℚ :=
  DirectSum.of (fun j ↦ ⨂[ℚ]^j ℚ) k
    (PiTensorProduct.tprod ℚ fun _ ↦ (1 : ℚ))

theorem append_one (p q : ℕ) :
    Fin.append (fun _ : Fin p ↦ (1 : ℚ)) (fun _ : Fin q ↦ (1 : ℚ)) = fun _ ↦ 1 := by
  funext k
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) k
  · exact Fin.append_left _ _ a
  · exact Fin.append_right _ _ a

theorem eT_mul (p q : ℕ) :
    eT p * eT q = eT (p + q) := by
  rw [eT, eT, DirectSum.of_mul_of,
    TensorPower.tprod_mul_tprod, append_one]
  rfl

theorem prod_eT (r : ℕ) :
    (List.ofFn fun _ : Fin r ↦ eT 2).prod = eT (r * 2) := by
  induction r with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, zero_mul,
      eT, ← DirectSum.of_zero_one]
    exact congrArg _
      (TensorPower.gOne_def.trans (congrArg _ (Subsingleton.elim _ _)))
  | succ k hk =>
    rw [List.ofFn_succ, List.prod_cons, hk, eT_mul]
    exact congrArg eT (by omega)

theorem component_eT (k : ℕ) :
    DirectSum.component ℚ ℕ (fun j ↦ ⨂[ℚ]^j ℚ) k (eT k) =
      PiTensorProduct.tprod ℚ fun _ ↦ 1 := by
  rw [eT, ← DirectSum.lof_eq_of ℚ,
    DirectSum.component.lof_self]

/-- Whatever the flag data, the amplitude carries `1 ⊗ ⋯ ⊗ 1` to `1 ⊗ ⋯ ⊗ 1`. -/
theorem amplitude_one {k₀ m k₁ : ℕ}
    (D : FlagData k₀ m k₁) (u : Fin m → Unit) (v : Fin k₁ → Unit) :
    bi.amplitude D u v (PiTensorProduct.tprod ℚ fun _ ↦ (1 : ℚ))
      = PiTensorProduct.tprod ℚ fun _ ↦ 1 := by
  have hfold : ∀ n,
      DirectSum.of (fun n ↦ ⨂[ℚ]^n ℚ) n (PiTensorProduct.tprod ℚ fun _ ↦ (1 : ℚ)) = eT n :=
    fun _ ↦ rfl
  simp only [IsBiangularAlgebra.amplitude, LinearMap.comp_apply,
    canonicalElement_triv, TensorProduct.map_tmul, Submodule.coe_subtype,
    LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_symm_apply',
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, append_one, one, hfold,
    prod_eT, LinearMap.mulRight_apply, DirectSum.lof_eq_of, eT_mul, component_eT,
    PiTensorProduct.lift.tprod, LinearMap.compMultilinearMap_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    TensorProduct.lid_tmul]
  rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_eq_one, one_smul]
  intro x _
  change bi.toIsGroupGradedAlgebra.cyclicForm (D.sides x) (fun _ ↦ 1) = 1
  exact cyclicForm_one (D.sides x)

/-- For a family of pieces of `ℚ`, the tensor all of whose factors are `1`. -/
def oneT (ι : Type*) (f : ι → Unit) :
    ⨂[ℚ] j, triv (f j) :=
  PiTensorProduct.tprod ℚ fun j ↦ one (f j)

theorem exists_smul_oneT {ι : Type*} [Fintype ι]
    (f : ι → Unit) (t : ⨂[ℚ] j, triv (f j)) :
    ∃ c : ℚ, c • oneT ι f = t := by
  induction t using PiTensorProduct.induction_on with
  | add u v hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, add_smul a b _⟩
  | smul_tprod q a =>
    have ha : a = fun j ↦ (a j : ℚ) • one (f j) := by
      funext j
      exact Subtype.ext (by simp [one])
    rw [ha, MultilinearMap.map_smul_univ, smul_smul]
    exact ⟨_, rfl⟩

theorem oneT_ne_zero {ι : Type*} [Fintype ι]
    (f : ι → Unit) :
    oneT ι f ≠ 0 := by
  intro hzero
  have hprod := congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ ι ℚ).compLinearMap fun j ↦ (triv (f j)).subtype)) hzero
  simp [oneT, one] at hprod

/-- On `1 ⊗ ⋯ ⊗ 1` the lattice amplitude of every presentation takes the value `1 ⊗ ⋯ ⊗ 1`. -/
theorem latticeAmplitude_oneT
    {S : XSurface.{0} PUnit.{1} PUnit.unit}
    [CWComplex (univ : Set S.W)] [CWComplex (univ : Set S.xBase₀.M)]
    [CWComplex (univ : Set S.xBase₁.M)]
    (a : S.xBase₀.Trivialization) (b : S.xBase₁.Trivialization)
    {n : ℕ} (F : S.FlagPresentation a.k n b.k)
    (ψ : (FundamentalGroup PUnit.{1} PUnit.unit)ᵐᵒᵖ →* Unit)
    (c : PiSystem (univ : Set S.W)
      (FundamentalGroup PUnit.{1} PUnit.unit)ᵐᵒᵖ) :
    XSurface.latticeAmplitude bi a b F ψ c (oneT _ _) = oneT _ _ := by
  have hone : ∀ i : Unit, bi.toIsGroupGradedAlgebra.proj i (1 : ℚ) = one i := fun i ↦
    LatticeSanity.proj_of_mem bi.toIsGroupGradedAlgebra i (one i)
  simp only [XSurface.latticeAmplitude, oneT, one, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.coe_subtype, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
  rw [amplitude_one,
    PiTensorProduct.reindex_tprod,
    PiTensorProduct.map_tprod]
  exact congrArg _ (funext fun _ ↦ hone _)

/-- The trivial HQFT over a point: every `A_M` is `ℚ`, and every `f_#` and every `τ(W)` is the
identity map. -/
def trivHQFT :
    HQFT.{0} PUnit.{1} PUnit.unit 1 ℚ where
  space _ := ModuleCat.of ℚ ℚ
  act _ := LinearEquiv.refl ℚ ℚ
  τ _ := LinearMap.id
  projective := fun _ ↦ inferInstanceAs (Module.Projective ℚ ℚ)
  finite := fun _ ↦ inferInstanceAs (Module.Finite ℚ ℚ)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso := fun _ ↦ (TensorProduct.lid ℚ ℚ).symm
  tensorIso_natural := fun _ _ _ _ _ _ _ ↦ by
    ext
    simp only [LinearMap.comp_id, LinearMap.id_comp, LinearEquiv.refl_toLinearMap,
      LinearEquiv.coe_coe, TensorProduct.map_id, TensorProduct.lid_symm_apply]
  tensorIso_swap _ _ _ _ := by
    ext
    simp
  tensorIso_assoc _ _ _ _ _ _ _ := by
    ext
    simp
  unitIso := fun _ _ ↦ LinearEquiv.refl ℚ ℚ
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearEquiv.coe_coe,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, TensorProduct.map_id,
      TensorProduct.lid_symm_apply, TensorProduct.rid_tmul, one_smul]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearEquiv.coe_coe,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, TensorProduct.map_id,
      TensorProduct.lid_symm_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [LinearMap.comp_id, LinearMap.id_comp, LinearEquiv.coe_coe,
      TensorProduct.map_id, TensorProduct.lid_symm_apply]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy := fun _ _ _ _ _ _ _ _ _ ↦ rfl

/-- A one-point space is an Eilenberg–MacLane space `K(1, 1)` of the trivial group. -/
theorem isEilenbergMacLaneOne_point :
    IsEilenbergMacLaneOne Unit PUnit.{1} where
  pathConnectedSpace := by infer_instance
  nonempty_mulEquiv _ :=
    ⟨{ toFun := fun _ ↦ ()
       invFun := fun _ ↦ 1
       left_inv := fun _ ↦ Subsingleton.elim _ _
       right_inv := fun _ ↦ rfl
       map_mul' := fun _ _ ↦ rfl }⟩
  exists_contractible_cover :=
    ⟨PUnit.{1}, inferInstance, id,
      IsCoveringMap.of_discreteTopology id, inferInstance⟩

/-- The isomorphism of `π₁(pt)ᵐᵒᵖ` with the trivial group. -/
def fundamentalGroupEquiv_point :
    (FundamentalGroup PUnit.{1} PUnit.unit)ᵐᵒᵖ ≃* Unit :=
  ⟨⟨fun _ ↦ (), fun _ ↦ 1,
      fun _ ↦ MulOpposite.unop_injective (Subsingleton.elim _ _), fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩

/-- The lattice HQFT (Turaev §7.4) with target the point `K(1, 1)` that belongs to `ℚ`, a
biangular algebra graded by the trivial group. The module `Â(M) = ℚ` sits in
`A(M, t) = ⨂_e ℚ` as the line spanned by `1 ⊗ ⋯ ⊗ 1`; each cylinder amplitude `p(t₀, t₁)` fixes
that tensor, and `τ̂(W)` is the identity. -/
def latticeHQFT_rat :
    LatticeHQFT.{0} bi PUnit.{1} PUnit.unit where
  toHQFT := trivHQFT
  isEilenbergMacLaneOne :=
    isEilenbergMacLaneOne_point
  fundamentalGroupEquiv :=
    fundamentalGroupEquiv_point
  stateMap := fun _ _ _ ↦ LinearMap.toSpanSingleton ℚ _ (oneT _ _)
  stateMap_injective N _ s := by
    let _ : Fintype (cell (univ : Set N.M) 1) :=
      Fintype.ofEquiv _ s.edge
    intro p q hpq
    exact smul_left_injective ℚ (oneT_ne_zero _) hpq
  range_stateMap S _ _ _ a b n F c _ _ := by
    let _ : Fintype (cell (univ : Set S.xBase₁.M) 1) :=
      Fintype.ofEquiv _ b.edge
    refine Submodule.ext fun z ↦ ⟨fun hz ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := LinearMap.mem_range.1 hz
      refine LinearMap.mem_range.2 ⟨(show ℚ from q) • oneT _ _, ?_⟩
      change XSurface.latticeAmplitude bi a b F _ c ((show ℚ from q) • oneT _ _) =
        (show ℚ from q) • oneT _ _
      rw [map_smul]
      rw [latticeAmplitude_oneT]
    · obtain ⟨q, hq⟩ := exists_smul_oneT _ z
      exact LinearMap.mem_range.2 ⟨q, hq⟩
  stateMap_τ S _ _ _ a b n F c _ := by
    refine LinearMap.ext fun q ↦ ?_
    change (show ℚ from q) • oneT _ _ =
      XSurface.latticeAmplitude bi a b F _ c ((show ℚ from q) • oneT _ _)
    rw [map_smul]
    rw [latticeAmplitude_oneT]
  stateMap_empty N _ s hN q := by
    change (show ℚ from q) • oneT _ _ = (show ℚ from q) • _
    refine congrArg _ (congrArg (PiTensorProduct.tprod ℚ) (funext fun e ↦ ?_))
    exact hN.elim (map 1 e 0)

end QT.Witnesses.AlgebraicTopology.HQFT.Lattice

