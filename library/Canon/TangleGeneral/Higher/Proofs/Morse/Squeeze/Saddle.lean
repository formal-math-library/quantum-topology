import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Margins of a family of saddle functions about its centres

Let `F` be a continuous family of functions of rows `p` and other coordinates `q`, strictly convex
along `q` and least there at the centre, and, through the centre, concave along `p` and greatest
there only at the centre.  For a small factor `α` of the rows and then a small factor `β` of the
window, two things hold.  Over the rows zoomed by `α`, the points below the window zoomed by `β`
lie in a cylinder inside a given open set; and the points least along `q` above the lower end of
the zoomed window have their rows nearer to the centre than `α` times a given gap.  These
conditions are open in the parameter and the factors, and the row condition allows with a factor
the smaller ones.

## Main definitions

* `TangleGeneral.Higher.IsSaddleFamily F c`: the family.
* `TangleGeneral.Higher.IsRowMargin`, `IsWindowMargin`: the conditions on `α` and on `β`.

## Main results

* `IsSaddleFamily.isOpen_setOf_isRowMargin`, `IsSaddleFamily.exists_isRowMargin`,
  `IsSaddleFamily.isOpen_setOf_isWindowMargin`.
* `TangleGeneral.Higher.IsSaddleFamily.mem_of_le`: the points below the window.
* `TangleGeneral.Higher.IsSaddleFamily.dist_lt_of_isMin`: the rows of the least points.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace TangleGeneral.Higher

variable {P : Type*} [TopologicalSpace P] {j : ℕ} {Y : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous family of saddle functions of rows and other coordinates with moving centres. -/
structure IsSaddleFamily (F : P × (Fin j → ℝ) × Y → ℝ) (c : P → (Fin j → ℝ) × Y) : Prop where
  /-- It is continuous. -/
  continuous : Continuous F
  /-- The centre moves continuously. -/
  continuous_centre : Continuous c
  /-- It is strictly convex along the other coordinates. -/
  strictConvex : ∀ s p, StrictConvexOn ℝ univ fun q ↦ F (s, p, q)
  /-- Through the centre it is concave along the rows. -/
  concave : ∀ s, ConcaveOn ℝ univ fun p ↦ F (s, p, (c s).2)
  /-- The centre is least along the other coordinates. -/
  centre_min : ∀ s q, F (s, c s) ≤ F (s, (c s).1, q)
  /-- The centre alone is greatest along the rows. -/
  lt_centre : ∀ s p, p ≠ (c s).1 → F (s, p, (c s).2) < F (s, c s)

section Conditions

variable (F : P × (Fin j → ℝ) × Y → ℝ) (c : P → (Fin j → ℝ) × Y)
  (V : Set (P × (Fin j → ℝ) × Y)) (R g a b : P → ℝ)

/-- Over the rows zoomed by `α` there is a cylinder in `V` beyond whose side the function is above
the upper end of the window zoomed by `β`. -/
def IsConfined (s : P) (α β : ℝ) : Prop :=
  ∃ ρ > 0, (∀ p ∈ closedBall (c s).1 (α * R s), ∀ q ∈ closedBall (c s).2 ρ, (s, p, q) ∈ V) ∧
    ∀ p ∈ closedBall (c s).1 (α * R s), ∀ q ∈ sphere (c s).2 ρ,
      F (s, c s) + β * (b s - F (s, c s)) < F (s, p, q) ∧ F (s, p, (c s).2) < F (s, p, q)

/-- A factor of the rows: positive, less than one and confined at the height of the centre. -/
def IsRowMargin (s : P) (α : ℝ) : Prop :=
  α ∈ Ioo (0 : ℝ) 1 ∧ IsConfined F c V R b s α 0

/-- A factor of the window after `α`: confined, and at `α` times the gap from the centre the rows
through it are below the lower end of the zoomed window. -/
def IsWindowMargin (s : P) (α β : ℝ) : Prop :=
  β ∈ Ioo (0 : ℝ) 1 ∧ IsConfined F c V R b s α β ∧
    ∀ p ∈ sphere (c s).1 (α * g s), F (s, p, (c s).2) < F (s, c s) + β * (a s - F (s, c s))

end Conditions

section Balls

variable {Z E : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of a closed ball is a translated multiple of one of the unit ball. -/
theorem exists_unit_of_mem_closedBall {x p : E} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ closedBall x r) : ∃ w ∈ closedBall (0 : E) 1, x + r • w = p := by
  refine ⟨r⁻¹ • (p - x), ?_, by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm]
  exact hp

/-- A point of a sphere is a translated multiple of one of the unit sphere. -/
theorem exists_unit_of_mem_sphere {x p : E} {r : ℝ} (hr : 0 < r) (hp : p ∈ sphere x r) :
    ∃ w ∈ sphere (0 : E) 1, x + r • w = p := by
  refine ⟨r⁻¹ • (p - x), ?_, by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm,
    mem_sphere.1 hp, inv_mul_cancel₀ hr.ne']

variable [ProperSpace E] {U : Set (Z × E)} (hU : IsOpen U) {x : Z → E} (hx : Continuous x)
  {r : Z → ℝ} (hr : Continuous r)
include hU hx hr

/-- The parameters whose ball lies in an open set form an open set. -/
theorem eventually_forall_closedBall {z₀ : Z} (h0 : 0 < r z₀)
    (h : ∀ p ∈ closedBall (x z₀) (r z₀), (z₀, p) ∈ U) :
    ∀ᶠ z in 𝓝 z₀, ∀ p ∈ closedBall (x z) (r z), (z, p) ∈ U := by
  have hev := (isCompact_closedBall (0 : E) 1).eventually_forall_of_forall_eventually
    (x₀ := z₀) (P := fun z w ↦ (z, x z + r z • w) ∈ U) fun w hw ↦
      ContinuousAt.preimage_mem_nhds (by fun_prop) (hU.mem_nhds <| h _ <| by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg h0.le]
        exact mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 hw))
  filter_upwards [hev, hr.continuousAt.eventually (lt_mem_nhds h0)] with z hz h0z p hp
  obtain ⟨w, hw, rfl⟩ := exists_unit_of_mem_closedBall h0z hp
  exact hz w hw

/-- The parameters whose sphere lies in an open set form an open set. -/
theorem eventually_forall_sphere {z₀ : Z} (h0 : 0 < r z₀)
    (h : ∀ p ∈ sphere (x z₀) (r z₀), (z₀, p) ∈ U) :
    ∀ᶠ z in 𝓝 z₀, ∀ p ∈ sphere (x z) (r z), (z, p) ∈ U := by
  have hev := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (x₀ := z₀) (P := fun z w ↦ (z, x z + r z • w) ∈ U) fun w hw ↦
      ContinuousAt.preimage_mem_nhds (by fun_prop) (hU.mem_nhds <| h _ <| by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0.le,
          mem_sphere_zero_iff_norm.1 hw, mul_one])
  filter_upwards [hev, hr.continuousAt.eventually (lt_mem_nhds h0)] with z hz h0z p hp
  obtain ⟨w, hw, rfl⟩ := exists_unit_of_mem_sphere h0z hp
  exact hz w hw

end Balls

variable {F : P × (Fin j → ℝ) × Y → ℝ} {c : P → (Fin j → ℝ) × Y}
  {V : Set (P × (Fin j → ℝ) × Y)} {R g a b : P → ℝ} (h : IsSaddleFamily F c)
include h

/-- **Below the window the points over the zoomed rows are in the cylinder.** -/
theorem IsSaddleFamily.mem_of_le {s : P} {α β : ℝ} (hM : IsConfined F c V R b s α β)
    {p : Fin j → ℝ} {q : Y} (hp : p ∈ closedBall (c s).1 (α * R s))
    (hq : F (s, p, q) ≤ F (s, c s) + β * (b s - F (s, c s))) : (s, p, q) ∈ V := by
  obtain ⟨ρ, hρ, hV, hside⟩ := hM
  refine hV p hp q (mem_closedBall.2 (not_lt.1 fun hlt ↦ ?_))
  set d := dist q (c s).2 with hd
  have hd0 : 0 < d := hρ.trans hlt
  set q' := AffineMap.lineMap (c s).2 q (ρ / d)
  have hseg : q' ∈ segment ℝ (c s).2 q := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ⟨(div_pos hρ hd0).le, (div_le_one hd0).2 hlt.le⟩
  have hsph : q' ∈ sphere (c s).2 ρ := by
    rw [mem_sphere, dist_lineMap_left, Real.norm_of_nonneg (div_pos hρ hd0).le, dist_comm, ← hd,
      div_mul_cancel₀ _ hd0.ne']
  obtain ⟨h₁, h₂⟩ := hside p hp q' hsph
  have h₃ : F (s, p, q') ≤ max (F (s, p, (c s).2)) (F (s, p, q)) :=
    (h.strictConvex s p).convexOn.le_max_of_mem_segment trivial trivial hseg
  exact (max_lt h₂ (hq.trans_lt h₁)).not_ge h₃

/-- **Above the lower end of the window the least points have their rows near the centre.** -/
theorem IsSaddleFamily.dist_lt_of_isMin {s : P} {α β : ℝ}
    (hM : IsWindowMargin F c V R g a b s α β) (hα : 0 < α * g s) (ha : a s ≤ F (s, c s))
    {p : Fin j → ℝ} {q : Y} (hmin : F (s, p, q) ≤ F (s, p, (c s).2))
    (hq : F (s, c s) + β * (a s - F (s, c s)) ≤ F (s, p, q)) :
    dist p (c s).1 < α * g s := by
  refine not_le.1 fun hle ↦ ?_
  set d := dist p (c s).1 with hd
  have hd0 : 0 < d := hα.trans_le hle
  set p' := AffineMap.lineMap (c s).1 p (α * g s / d)
  have hseg : p' ∈ segment ℝ (c s).1 p := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ⟨(div_pos hα hd0).le, (div_le_one hd0).2 hle⟩
  have hsph : p' ∈ sphere (c s).1 (α * g s) := by
    rw [mem_sphere, dist_lineMap_left, Real.norm_of_nonneg (div_pos hα hd0).le, dist_comm, ← hd,
      div_mul_cancel₀ _ hd0.ne']
  have h₁ : F (s, c s) + β * (a s - F (s, c s)) ≤ F (s, c s) :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hM.1.1.le (sub_nonpos.2 ha))
  exact ((le_min h₁ (hq.trans hmin)).trans
    ((h.concave s).min_le_of_mem_segment trivial trivial hseg)).not_gt (hM.2.2 p' hsph)

omit [TopologicalSpace P] [NormedSpace ℝ Y] h in
/-- With a factor of the rows the smaller ones are allowed. -/
theorem IsConfined.mono {s : P} {α α' β β' : ℝ} (hM : IsConfined F c V R b s α β)
    (hα : α' ≤ α) (hR : 0 ≤ R s) (hβ : β' ≤ β) (hb : F (s, c s) ≤ b s) :
    IsConfined F c V R b s α' β' := by
  obtain ⟨ρ, hρ, hV, hside⟩ := hM
  have hsub : closedBall (c s).1 (α' * R s) ⊆ closedBall (c s).1 (α * R s) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hα hR)
  exact ⟨ρ, hρ, fun p hp ↦ hV p (hsub hp), fun p hp q hq ↦
    ⟨((add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_right hβ (sub_nonneg.2 hb))).trans_lt
      (hside p (hsub hp) q hq).1, (hside p (hsub hp) q hq).2⟩⟩

variable [ProperSpace Y] (hV : IsOpen V) (hR : Continuous R) (hR0 : ∀ s, 0 < R s)

include hV hR hR0 in
/-- Confinement is open in the parameter and the factors. -/
theorem IsSaddleFamily.eventually_isConfined (hb : Continuous b) {z₀ : P × ℝ × ℝ}
    (hα : 0 < z₀.2.1) (hM : IsConfined F c V R b z₀.1 z₀.2.1 z₀.2.2) :
    ∀ᶠ z in 𝓝 z₀, IsConfined F c V R b z.1 z.2.1 z.2.2 := by
  obtain ⟨ρ, hρ, hVρ, hside⟩ := hM
  have hF := h.continuous
  have hc := h.continuous_centre
  have hr : 0 < z₀.2.1 * R z₀.1 := mul_pos hα (hR0 _)
  have hrc : Continuous fun z : P × ℝ × ℝ ↦ z.2.1 * R z.1 := by fun_prop
  have hcyl := eventually_forall_closedBall
    (U := {w : ((P × ℝ × ℝ) × (Fin j → ℝ)) | ∀ q ∈ closedBall (c w.1.1).2 ρ, (w.1.1, w.2, q) ∈ V})
    (isOpen_iff_mem_nhds.2 fun w hw ↦ eventually_forall_closedBall
      (hV.preimage (f := fun y : ((P × ℝ × ℝ) × (Fin j → ℝ)) × Y ↦ (y.1.1.1, y.1.2, y.2))
        (by fun_prop)) (x := fun w ↦ (c w.1.1).2) (by fun_prop) continuous_const hρ hw)
    (x := fun z ↦ (c z.1).1) (by fun_prop) hrc hr hVρ
  have hedge := eventually_forall_closedBall
    (U := {w : ((P × ℝ × ℝ) × (Fin j → ℝ)) | ∀ q ∈ sphere (c w.1.1).2 ρ,
      F (w.1.1, c w.1.1) + w.1.2.2 * (b w.1.1 - F (w.1.1, c w.1.1)) < F (w.1.1, w.2, q) ∧
        F (w.1.1, w.2, (c w.1.1).2) < F (w.1.1, w.2, q)})
    (isOpen_iff_mem_nhds.2 fun w hw ↦ eventually_forall_sphere
      (U := {y : ((P × ℝ × ℝ) × (Fin j → ℝ)) × Y |
        F (y.1.1.1, c y.1.1.1) + y.1.1.2.2 * (b y.1.1.1 - F (y.1.1.1, c y.1.1.1)) <
            F (y.1.1.1, y.1.2, y.2) ∧
          F (y.1.1.1, y.1.2, (c y.1.1.1).2) < F (y.1.1.1, y.1.2, y.2)})
      (by
        rw [ofPred_and]
        exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
      (x := fun w ↦ (c w.1.1).2) (by fun_prop) continuous_const hρ hw)
    (x := fun z ↦ (c z.1).1) (by fun_prop) hrc hr hside
  filter_upwards [hcyl, hedge] with z hz hz'
  exact ⟨ρ, hρ, hz, hz'⟩

include hV hR hR0 in
/-- **The row margins form an open set.** -/
theorem IsSaddleFamily.isOpen_setOf_isRowMargin (hb : Continuous b) :
    IsOpen {z : P × ℝ | IsRowMargin F c V R b z.1 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hz.1),
    (Continuous.continuousAt (f := fun z : P × ℝ ↦ (z.1, z.2, (0 : ℝ))) (by fun_prop)).eventually
      (h.eventually_isConfined hV hR hR0 hb (z₀ := (z.1, z.2, 0)) hz.1.1 hz.2)] with w hw hw'
  exact ⟨hw, hw'⟩

include hV hR hR0 in
/-- **The window margins form an open set.** -/
theorem IsSaddleFamily.isOpen_setOf_isWindowMargin (hg : Continuous g) (hg0 : ∀ s, 0 < g s)
    (ha : Continuous a) (hb : Continuous b) :
    IsOpen {z : P × ℝ × ℝ | 0 < z.2.1 ∧ IsWindowMargin F c V R g a b z.1 z.2.1 z.2.2} := by
  have hF := h.continuous
  have hc := h.continuous_centre
  refine isOpen_iff_mem_nhds.2 fun z ⟨hα, hβ, hM, hM'⟩ ↦ ?_
  have hrows := eventually_forall_sphere
    (U := {w : (P × ℝ × ℝ) × (Fin j → ℝ) |
      F (w.1.1, w.2, (c w.1.1).2) < F (w.1.1, c w.1.1) + w.1.2.2 * (a w.1.1 - F (w.1.1, c w.1.1))})
    (isOpen_lt (by fun_prop) (by fun_prop)) (x := fun z ↦ (c z.1).1) (by fun_prop)
    (r := fun z ↦ z.2.1 * g z.1) (by fun_prop) (mul_pos hα (hg0 _)) hM'
  filter_upwards [hrows, h.eventually_isConfined hV hR hR0 hb hα hM,
    continuousAt_snd.fst.eventually (lt_mem_nhds hα),
    continuousAt_snd.snd.eventually (isOpen_Ioo.mem_nhds hβ)] with w h₁ h₂ h₃ h₄
  exact ⟨h₃, h₄, h₂, h₁⟩

include hV in
/-- **Each parameter has a row margin.** -/
theorem IsSaddleFamily.exists_isRowMargin (hR0 : ∀ s, 0 < R s)
    (hcV : ∀ s, (s, c s) ∈ V) (s : P) : ∃ α, IsRowMargin F c V R b s α := by
  have hF := h.continuous
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.1
    ((hV.preimage (f := fun u : (Fin j → ℝ) × Y ↦ (s, u)) (by fun_prop)).mem_nhds (hcV s))
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 hU₂
  have hside : ∀ᶠ p in 𝓝 (c s).1, ∀ q ∈ sphere (c s).2 ρ,
      F (s, c s) < F (s, p, q) ∧ F (s, p, (c s).2) < F (s, p, q) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hlt : F (s, c s) < F (s, (c s).1, q) :=
      (h.centre_min s q).lt_of_ne fun e ↦ hρ.ne (by
        have := (h.strictConvex s (c s).1).eq_of_isMinOn (x := q) (y := (c s).2)
          (isMinOn_iff.2 fun z _ ↦ e ▸ h.centre_min s z)
          (isMinOn_iff.2 fun z _ ↦ h.centre_min s z) trivial trivial
        simpa [this] using hq)
    refine ((Continuous.continuousAt (by fun_prop)).eventually_lt
      (Continuous.continuousAt (by fun_prop)) hlt).and ?_
    exact (Continuous.continuousAt (by fun_prop)).eventually_lt
      (Continuous.continuousAt (by fun_prop)) hlt
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hU₁ hside)
  refine ⟨min (δ / R s) (1 / 2), ⟨lt_min (div_pos hδ (hR0 s)) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one⟩, ρ, hρ, fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_⟩
  all_goals
    have hp' : p ∈ closedBall (c s).1 δ := closedBall_subset_closedBall
      ((le_div_iff₀ (hR0 s)).1 (min_le_left _ _)) hp
  · exact hsub (mk_mem_prod (hδU hp').1 (hρU hq))
  · simpa using (hδU hp').2 q hq

include hV hR hR0 in
/-- **Each row margin has a window margin.** -/
theorem IsSaddleFamily.exists_isWindowMargin (hb : Continuous b) (hg0 : ∀ s, 0 < g s) {s : P}
    {α : ℝ} (hα : IsRowMargin F c V R b s α) :
    ∃ β, IsWindowMargin F c V R g a b s α β := by
  have hF := h.continuous
  have hr : 0 < α * g s := mul_pos hα.1.1 (hg0 s)
  have h₁ : ∀ᶠ β : ℝ in 𝓝 0, IsConfined F c V R b s α β :=
    (Continuous.continuousAt (f := fun β : ℝ ↦ (s, α, β)) (by fun_prop)).eventually
      (h.eventually_isConfined hV hR hR0 hb (z₀ := (s, α, 0)) hα.1.1 hα.2)
  have h₂ : ∀ᶠ β : ℝ in 𝓝 0, ∀ p ∈ sphere (c s).1 (α * g s),
      F (s, p, (c s).2) < F (s, c s) + β * (a s - F (s, c s)) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun p hp ↦ ?_
    refine (Continuous.continuousAt (by fun_prop)).eventually_lt
      (Continuous.continuousAt (by fun_prop)) ?_
    simpa using h.lt_centre s p fun e ↦ hr.ne (by simpa [e] using hp)
  obtain ⟨β, ⟨h₁, h₂⟩, hβ⟩ := (((h₁.and h₂).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨β, hβ, h₁, h₂⟩

end TangleGeneral.Higher
