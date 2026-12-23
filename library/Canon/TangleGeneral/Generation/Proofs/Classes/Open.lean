import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.TangleGeneral.Generation.Proofs.Chart
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Generation.Proofs.Classes.Isolated
import Canon.TangleGeneral.Generation.Proofs.TimeDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The allowed horizontal points form open classes

Near a minimum of a marked family of curves the horizontal points are minima, and near a point
which is not horizontal there are none.  The points between the first and the last intervals
over a compact set of parameters form a compact set, which holds the horizontal points.

## Main definitions

* `TangleGeneral.Generation.IsOpenCondition`: open conditions.

## Main results

* `TangleGeneral.Generation.isOpenCondition_noPoint`, `isOpenCondition_minimumPoint`: open
  conditions.
* `TangleGeneral.Generation.IsChart.isCurveAt`: charts give parameters, and their time
  derivatives the derivatives of the height.
-/

open Set Filter HigherBord HigherTangle Metric
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- The iterated time derivatives of a smooth function are smooth. -/
theorem contDiffOn_iterate_timeDeriv {F : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {U : Set (ℝ × (Fin (l + 1) → ℝ))} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (j : ℕ) :
    ContDiffOn ℝ ∞ (timeDeriv^[j] F) U := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_timeDeriv hU ih

/-- The iterated derivatives along the time are the iterated time derivatives. -/
theorem iteratedDeriv_eq_iterate_timeDeriv {F : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {U : Set (ℝ × (Fin (l + 1) → ℝ))} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (j : ℕ)
    {b : ℝ × (Fin (l + 1) → ℝ)} (hb : b ∈ U) :
    iteratedDeriv j (fun t ↦ F (t, b.2)) b.1 = (timeDeriv^[j] F) b := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have hcont : ContinuousAt (fun t : ℝ ↦ (t, b.2)) b.1 :=
      continuousAt_id.prodMk continuousAt_const
    have he : iteratedDeriv j (fun t ↦ F (t, b.2)) =ᶠ[𝓝 b.1]
        fun t ↦ (timeDeriv^[j] F) (t, b.2) :=
      (hcont.eventually (hU.mem_nhds hb)).mono fun t ht ↦ ih (b := (t, b.2)) ht
    have hd := (((contDiffOn_iterate_timeDeriv hU hF j).contDiffAt
      (hU.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b.1
        ((hasDerivAt_id b.1).prodMk (hasDerivAt_const b.1 b.2))
    rw [iteratedDeriv_succ, he.deriv_eq, Function.iterate_succ_apply']
    exact hd.deriv

variable {σ : PBordSimplex 0 1 (k + 1) kk l} {x : Total 0 (k + 1) l} {g : Graph k l} {δ ε : ℝ}

/-- The derivatives of the height along the curve of a chart through a point of its domain. -/
theorem Graph.heightDeriv_curve (g : Graph k l) {b : ℝ × (Fin (l + 1) → ℝ)} (hb : b ∈ g.dom)
    (j : ℕ) : heightDeriv (fun t ↦ g.curve (b.1 + t, b.2)) j = (timeDeriv^[j] g.height) b := by
  rw [heightDeriv, ← iteratedDeriv_eq_iterate_timeDeriv g.isOpen_dom g.contDiffOn_height j hb]
  simpa [Graph.height] using congrFun
    (iteratedDeriv_comp_const_add j (fun t ↦ g.curve (t, b.2) (Fin.last k)) b.1) 0

/-- The velocity of the curve of a chart through a point of its domain. -/
theorem Graph.deriv_curve (g : Graph k l) {b : ℝ × (Fin (l + 1) → ℝ)} (hb : b ∈ g.dom) :
    deriv (fun t ↦ g.curve (b.1 + t, b.2)) 0 = g.velocity b := by
  have h := HasDerivAt.comp_const_add b.1 0 (by simpa using g.hasDerivAt_curve hb)
  exact h.deriv

/-- The curve of a chart through a point of the family is a parameter there. -/
theorem IsChart.isCurveAt (h : IsChart σ.M x g δ ε) {y : Total 0 (k + 1) l}
    (hb : g.param (y.2.1, y.2.2.1) ∈ g.dom) (hy : y.2.1 = g.curve (g.param (y.2.1, y.2.2.1))) :
    IsCurveAt σ.M y
      (fun t ↦ g.curve ((g.param (y.2.1, y.2.2.1)).1 + t, (g.param (y.2.1, y.2.2.1)).2)) := by
  set b := g.param (y.2.1, y.2.2.1) with hbdef
  have hj : ContDiff ℝ ∞ fun t : ℝ ↦ ((b.1 + t, b.2) : ℝ × (Fin (l + 1) → ℝ)) :=
    (contDiff_const.add contDiff_id).prodMk contDiff_const
  have hb0 : ((b.1 + 0, b.2) : ℝ × (Fin (l + 1) → ℝ)) = b := by rw [add_zero]
  refine ⟨(g.smooth_curve.contDiffAt (g.isOpen_dom.mem_nhds ?_)).comp (0 : ℝ) hj.contDiffAt,
    ?_, ?_, ?_⟩
  · rw [hb0]
    exact hb
  · rw [hb0]
    exact hy.symm
  · intro h0
    have h1 := g.pairing_velocity hb
    rw [← g.deriv_curve hb, h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  · refine (hj.continuous.continuousAt.eventually (g.isOpen_dom.mem_nhds ?_)).mono fun t ht ↦ ?_
    · simp only [hb0]
      exact hb
    · rw [Subsingleton.elim y.1 0]
      exact h.curve_mem ht

/-- Near a point of a family a horizontal point has vanishing time derivative of the height. -/
theorem IsChart.velocity_last_eq_zero (h : IsChart σ.M x g δ ε) {y : Total 0 (k + 1) l}
    (hb : g.param (y.2.1, y.2.2.1) ∈ g.dom) (hy : y.2.1 = g.curve (g.param (y.2.1, y.2.2.1)))
    (hh : IsHorizontal σ.M y) : g.velocity (g.param (y.2.1, y.2.2.1)) (Fin.last k) = 0 := by
  have hd := hh.deriv_height (h.isCurveAt hb hy)
  rw [← g.deriv_curve hb]
  refine Eq.trans ?_ hd
  exact ((hasDerivAt_pi.1 ((h.isCurveAt hb hy).contDiffAt.differentiableAt
    (by simp)).hasDerivAt) (Fin.last k)).deriv.symm

/-- Near a point of a family of curves every point is on a chart at it, at a time and parameter
near those of the point, and the marks are near its mark. -/
theorem exists_chartAt (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M) :
    ∃ (δ ε : ℝ) (g : Graph k l), IsChart σ.M x g δ ε ∧
      (∀ᶠ y : σ.M in 𝓝 (⟨x, hx⟩ : σ.M), g.param (y.1.2.1, y.1.2.2.1) ∈ g.dom ∧
        y.1.2.1 = g.curve (g.param (y.1.2.1, y.1.2.2.1))) ∧
      ContinuousAt (fun y : σ.M ↦ g.param (y.1.2.1, y.1.2.2.1)) ⟨x, hx⟩ ∧
      ContinuousAt (fun y : σ.M ↦ σ.markAt y.2 ⬝ᵥ g.velocity (g.param (y.1.2.1, y.1.2.2.1)))
        ⟨x, hx⟩ := by
  obtain ⟨c, hc, -⟩ := exists_isCurveAt_factor σ.toPBordSimplex hx
  obtain ⟨δ, ε, g, hg, -⟩ := exists_isChart σ.toPBordSimplex hx (u := deriv c 0)
    hc.mem_verticalSpace fun h0 ↦ hc.deriv_ne_zero (dotProduct_self_eq_zero.1 h0)
  have hpos : Continuous fun y : σ.M ↦ ((y.1.2.1, y.1.2.2.1) :
      (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hpar : Continuous fun y : σ.M ↦ g.param (y.1.2.1, y.1.2.2.1) :=
    g.contDiff_param.continuous.comp hpos
  have hdist : ∀ᶠ y : σ.M in 𝓝 (⟨x, hx⟩ : σ.M), dist y.1.2.1 x.2.1 < δ :=
    (continuous_fst.comp hpos).continuousAt.eventually
      (Metric.ball_mem_nhds _ (hg.pos.trans_le hg.le))
  refine ⟨δ, ε, g, hg, ?_, hpar.continuousAt, ?_⟩
  · filter_upwards [hpar.continuousAt.eventually (g.isOpen_dom.mem_nhds hg.param_mem),
      hdist] with y hy hd
    exact ⟨hy, (((hg.mem_iff y.1 hy hd).1 y.2).2 : _)⟩
  · have hvel : ContinuousAt (fun y : σ.M ↦ g.velocity (g.param (y.1.2.1, y.1.2.2.1))) ⟨x, hx⟩ :=
      ContinuousAt.comp (f := fun y : σ.M ↦ g.param (y.1.2.1, y.1.2.2.1)) (x := ⟨x, hx⟩)
        (g.continuousOn_velocity.continuousAt (g.isOpen_dom.mem_nhds hg.param_mem))
        hpar.continuousAt
    exact (continuous_fst.dotProduct continuous_snd).continuousAt.comp
      (σ.continuous_markAt.continuousAt.prodMk hvel)

/-- A condition on horizontal points which, at every point, passes to the points near it. -/
def IsOpenCondition (P : PointCondition k) : Prop :=
  ∀ {l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l) (x : Total 0 (k + 1) l) (hx : x ∈ σ.M),
    (IsHorizontal σ.M x → P σ.M x (σ.markAt hx)) →
      ∀ᶠ y : σ.M in 𝓝 (⟨x, hx⟩ : σ.M), IsHorizontal σ.M y.1 → P σ.M y.1 (σ.markAt y.2)

section Classes

variable {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)

/-- Near a point that is not horizontal every condition on the horizontal points holds. -/
theorem eventually_of_not_isHorizontal (h : ¬ IsHorizontal σ.M x) {Q : σ.M → Prop} :
    ∀ᶠ y : σ.M in 𝓝 (⟨x, hx⟩ : σ.M), IsHorizontal σ.M y.1 → Q y := by
  have e : ∀ᶠ y in 𝓝 x, y ∈ σ.M → ¬ IsHorizontal σ.M y :=
    eventually_not_isHorizontal (σ := σ.toPBordSimplex) hx h
  have ht : Tendsto (Subtype.val : σ.M → Total 0 (k + 1) l) (𝓝 ⟨x, hx⟩) (𝓝 x) :=
    continuous_subtype_val.tendsto _
  filter_upwards [ht.eventually e] with y hy hh using absurd hh (hy y.2)

/-- Near a minimum every horizontal point is a minimum. -/
theorem IsMinimum.eventually (h : IsMinimum σ.M x) :
    ∀ᶠ y : σ.M in 𝓝 (⟨x, hx⟩ : σ.M), IsHorizontal σ.M y.1 → IsMinimum σ.M y.1 := by
  obtain ⟨δ, ε, g, hg, hev, hpar, -⟩ := exists_chartAt σ hx
  have h0 := h.pos σ.toPBordSimplex hx (hg.isCurveAt hg.param_mem hg.curve_param.symm)
  rw [g.heightDeriv_curve hg.param_mem] at h0
  have hc := ((contDiffOn_iterate_timeDeriv g.isOpen_dom g.contDiffOn_height 2).continuousOn
    |>.continuousAt (g.isOpen_dom.mem_nhds hg.param_mem)).comp (x := (⟨x, hx⟩ : σ.M)) hpar
  filter_upwards [hev, hc.eventually (lt_mem_nhds h0)] with y hy h2 hh
  exact ⟨hh, _, hg.isCurveAt hy.1 hy.2, (g.heightDeriv_curve hy.1 2).symm ▸ h2⟩

/-- The absence of horizontal points is open. -/
theorem isOpenCondition_noPoint : IsOpenCondition (noPoint (k := k)) := fun σ _ hx h ↦
  eventually_of_not_isHorizontal σ hx h

/-- The condition of the minima is open. -/
theorem isOpenCondition_minimumPoint : IsOpenCondition (minimumPoint (k := k)) := fun σ x hx h ↦ by
  by_cases hh : IsHorizontal σ.M x
  · exact (h hh).eventually σ hx
  · exact eventually_of_not_isHorizontal σ hx hh

end Classes

/-- A horizontal point lies strictly between the first and the last interval in every
direction. -/
theorem mem_Ioo_of_isHorizontal (σ : PBordSimplex 0 1 (k + 1) kk l) {x : Total 0 (k + 1) l}
    (hx : x ∈ σ.M) (hh : IsHorizontal σ.M x) (i : Fin (k + 1)) :
    x.2.1 i ∈ Ioo ((σ.I i).b 0 x.2.2) ((σ.I i).a (Fin.last (kk i)) x.2.2) := by
  have hbox := σ.subset_box x hx i
  have hnot : ∀ j, ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) := by
    induction i using Fin.lastCases with
    | last => exact not_mem_interval_last σ hx hh
    | cast i => exact not_mem_interval_castSucc σ hx i
  exact ⟨not_le.1 fun h ↦ hnot 0 ⟨hbox.1.le, h⟩, not_le.1 fun h ↦ hnot _ ⟨h, hbox.2.le⟩⟩

/-- The points of a family between the first and the last intervals over a compact set of
parameters form a compact set. -/
theorem isCompact_middle (σ : PBordSimplex 0 1 (k + 1) kk l) {S : Set (ExtSimplex l)}
    (hS : IsCompact S) :
    IsCompact (σ.M ∩ Prod.snd ⁻¹' {p | p.2 ∈ S ∧ ∀ i,
      p.1 i ∈ Icc ((σ.I i).b 0 p.2) ((σ.I i).a (Fin.last (kk i)) p.2)}) := by
  refine σ.proper _ (fun p hp i ↦ ⟨((σ.I i).lt 0 p.2).trans_le (hp.2 i).1,
    (hp.2 i).2.trans_lt ((σ.I i).lt _ p.2)⟩) ?_
  have hlo (i) : ∃ c, ∀ s ∈ S, c ≤ (σ.I i).b 0 s :=
    (hS.bddBelow_image ((σ.I i).continuous_b 0).continuousOn).imp fun c hc s hs ↦
      hc ⟨s, hs, rfl⟩
  have hhi (i) : ∃ c, ∀ s ∈ S, (σ.I i).a (Fin.last (kk i)) s ≤ c :=
    (hS.bddAbove_image ((σ.I i).continuous_a _).continuousOn).imp fun c hc s hs ↦
      hc ⟨s, hs, rfl⟩
  choose lo hlo using hlo
  choose hi hhi using hhi
  have hsub : {p : (Fin (k + 1) → ℝ) × ExtSimplex l | p.2 ∈ S ∧ ∀ i,
      p.1 i ∈ Icc ((σ.I i).b 0 p.2) ((σ.I i).a (Fin.last (kk i)) p.2)} =
      (Icc lo hi ×ˢ S) ∩ ⋂ i, {p | (σ.I i).b 0 p.2 ≤ p.1 i} ∩
        {p | p.1 i ≤ (σ.I i).a (Fin.last (kk i)) p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨⟨fun i ↦ (hlo i _ h.1).trans (h.2 i).1,
      fun i ↦ (h.2 i).2.trans (hhi i _ h.1)⟩, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  rw [hsub]
  refine (isCompact_Icc.prod hS).inter_right (isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_)
  · exact isClosed_le (((σ.I i).continuous_b 0).comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)
  · exact isClosed_le ((continuous_apply i).comp continuous_fst)
      (((σ.I i).continuous_a _).comp continuous_snd)

end TangleGeneral.Generation
