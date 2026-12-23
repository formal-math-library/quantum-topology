import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.TangleGeneral.VerticalGraph
import Canon.TangleGeneral.Generation.Proofs.Box.Graph

/-!
# Charts of families of curves

In a product window around each of its points a family of curves in `ℝ^(k+1)` consists of the
graphs over a line on which a chosen covector does not vanish.  The velocities of the graphs span
the vertical lines, so that the points with horizontal line are the critical times of the last
coordinate; such points avoid the intervals.

## Main definitions

* `TangleGeneral.Generation.IsChart M x g δ ε`: the graphs are the family in the window.

## Main results

* `TangleGeneral.Generation.exists_isChart`: charts exist at every point.
* `TangleGeneral.Generation.IsChart.horizontal_iff`: horizontal lines are critical times.
* `TangleGeneral.Generation.not_mem_interval_castSucc`, `not_mem_interval_last`: the intervals.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {K : Fin (k + 1) → ℕ}

/-- A vertical tangent vector that is not zero spans the vertical line of a family of curves. -/
theorem verticalSpace_eq_span {r : ℕ} (σ : PBordSimplex r 1 (k + 1) K l) {x : Total r (k + 1) l}
    (hx : x ∈ σ.M) {v : (Fin r → ℝ) × (Fin (k + 1) → ℝ)} (hv : v ∈ verticalSpace σ.M x)
    (hv0 : v ≠ 0) : verticalSpace σ.M x = ℝ ∙ v :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    (by rw [finrank_span_singleton hv0, σ.finrank_verticalSpace hx])).symm

/-- The graphs `g` are, in the window of radius `δ` in the position and `ε` in the time and the
parameter about the point `x`, the members of the family `M`; their values stay within half of
the radius. -/
structure IsChart (M : Set (Total 0 (k + 1) l)) (x : Total 0 (k + 1) l) (g : Graph k l)
    (δ ε : ℝ) : Prop where
  /-- The radius in the time and the parameter is positive. -/
  pos : 0 < ε
  /-- It is at most the radius in the position. -/
  le : ε ≤ δ
  /-- The line does not move. -/
  u_const : ∀ t, g.u t = g.u x.2.2.1
  /-- The graphs are given in the ball about the time and the parameter of the point. -/
  dom_eq : g.dom = ball (g.param (x.2.1, x.2.2.1)) ε
  /-- The point is on the graph. -/
  curve_param : g.curve (g.param (x.2.1, x.2.2.1)) = x.2.1
  /-- The values stay within half of the radius. -/
  dist_curve : ∀ b ∈ g.dom, dist (g.curve b) x.2.1 < δ / 2
  /-- In the window the members are the graphs. -/
  mem_iff : ∀ y : Total 0 (k + 1) l, g.param (y.2.1, y.2.2.1) ∈ g.dom → dist y.2.1 x.2.1 < δ →
    (y ∈ M ↔ (y.2.1, y.2.2.1) ∈ g.carrier)

/-- **Charts exist**: at a point of a family of curves, for every covector which does not vanish
on a vertical tangent vector. -/
theorem exists_isChart (σ : PBordSimplex 0 1 (k + 1) K l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)
    {w u : Fin (k + 1) → ℝ} (hw : ((0 : Fin 0 → ℝ), w) ∈ verticalSpace σ.M x)
    (huw : dotProduct u w ≠ 0) :
    ∃ (δ ε : ℝ) (g : Graph k l), IsChart σ.M x g δ ε ∧ g.u = fun _ => u := by
  let q : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => dotProduct u v.2
      map_add' := fun v v' => dotProduct_add u v.2 v'.2
      map_smul' := fun c v => dotProduct_smul c u v.2 }
  have hspan := verticalSpace_eq_span σ hx hw fun h => huw <| by
    rw [show w = 0 from congrArg Prod.snd h, dotProduct_zero]
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
      fun a => ⟨⟨(a / dotProduct u w) • ((0 : Fin 0 → ℝ), w), Submodule.smul_mem _ _ hw⟩, ?_⟩⟩
    · have hmem : v.1 ∈ ℝ ∙ ((0 : Fin 0 → ℝ), w) := by
        rw [← hspan]
        exact v.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      have hv' : q v.1 = 0 := hv
      rw [← hc, map_smul, smul_eq_mul, mul_eq_zero] at hv'
      refine Subtype.ext ?_
      rw [← hc, hv'.resolve_right huw, zero_smul]
      rfl
    · change q ((a / dotProduct u w) • ((0 : Fin 0 → ℝ), w)) = a
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ a huw
  obtain ⟨δ, ε, g, hε, hεδ, hg, hgx, hdist, hM, hiff⟩ := exists_verticalGraph σ hx q hq
  let G : Graph k l :=
    { u := fun _ => u
      curve := fun b => (g b).2
      dom := ball (q (x.1, x.2.1), x.2.2.1) ε
      smooth_u := contDiff_const
      isOpen_dom := isOpen_ball
      smooth_curve := contDiff_snd.comp_contDiffOn hg
      pairing := fun b hb => (hdist b hb).2 }
  refine ⟨δ, ε, G, ⟨hε, hεδ, fun _ => rfl, rfl, congrArg Prod.snd hgx,
    fun b hb => lt_of_le_of_lt (le_max_right _ _) ((Prod.dist_eq (α := Fin 0 → ℝ)).symm.trans_lt
      (hdist b hb).1), fun y hy hyd => ?_⟩, rfl⟩
  rw [hiff y hy (by rwa [Prod.dist_eq, Subsingleton.elim y.1 x.1, dist_self,
    max_eq_right dist_nonneg])]
  exact ⟨fun h => ⟨hy, congrArg Prod.snd h⟩, fun h => Prod.ext (Subsingleton.elim _ _) h.2⟩

/-- The velocity of a graph is smooth. -/
theorem Graph.contDiffOn_velocity (g : Graph k l) : ContDiffOn ℝ ∞ g.velocity g.dom :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen g.isOpen_dom).1 g.smooth_curve).2.clm_apply
    contDiffOn_const

/-- The velocity is the derivative of the curve in the time. -/
theorem Graph.hasDerivAt_curve (g : Graph k l) {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    HasDerivAt (fun a => g.curve (a, q.2)) (g.velocity q) q.1 :=
  (g.differentiableAt_curve hq).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))

section IsChart

variable {σ : PBordSimplex 0 1 (k + 1) K l} {x : Total 0 (k + 1) l} {g : Graph k l} {δ ε : ℝ}
  (h : IsChart σ.M x g δ ε)
include h

/-- A chart is given at the point. -/
theorem IsChart.param_mem : g.param (x.2.1, x.2.2.1) ∈ g.dom := by
  rw [h.dom_eq]
  exact mem_ball_self h.pos

/-- The values of a chart are points of the family. -/
theorem IsChart.curve_mem {a : ℝ} {s : ExtSimplex l} (ha : (a, s.1) ∈ g.dom) :
    ((0 : Fin 0 → ℝ), g.curve (a, s.1), s) ∈ σ.M :=
  (h.mem_iff (0, g.curve (a, s.1), s) (by rwa [g.param_curve ha])
    ((h.dist_curve _ ha).trans (half_lt_self (h.pos.trans_le h.le)))).2 (g.curve_mem_carrier ha)

/-- The velocities of a chart are vertical tangent vectors. -/
theorem IsChart.velocity_mem {a : ℝ} {s : ExtSimplex l} (ha : (a, s.1) ∈ g.dom) :
    ((0 : Fin 0 → ℝ), g.velocity (a, s.1)) ∈
      verticalSpace σ.M ((0 : Fin 0 → ℝ), g.curve (a, s.1), s) := by
  have hd : HasDerivAt (fun t => g.curve (a + t, s.1)) (g.velocity (a, s.1)) 0 :=
    HasDerivAt.comp_const_add a 0 (by simpa using g.hasDerivAt_curve ha)
  change ((0, g.velocity (a, s.1), 0) : Ambient 0 (k + 1) l) ∈ tangentSpace _ _
  refine mem_tangentSpace_of_hasDerivAt
    (γ := fun t => ((0 : Fin 0 → ℝ), g.curve (a + t, s.1), s.1))
    ((hasDerivAt_const 0 _).prodMk (hd.prodMk (hasDerivAt_const 0 _)))
    (by simp [Total.toAmbient]) ?_
  have hc : Continuous fun t : ℝ => (a + t, s.1) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (g.isOpen_dom.mem_nhds (by simpa using ha : (a + 0, s.1) ∈ g.dom))] with t ht
  exact ⟨_, h.curve_mem ht, rfl⟩

/-- The vertical lines along a chart are spanned by the velocities. -/
theorem IsChart.verticalSpace_curve {a : ℝ} {s : ExtSimplex l} (ha : (a, s.1) ∈ g.dom) :
    verticalSpace σ.M ((0 : Fin 0 → ℝ), g.curve (a, s.1), s) =
      ℝ ∙ ((0 : Fin 0 → ℝ), g.velocity (a, s.1)) :=
  verticalSpace_eq_span σ (h.curve_mem ha) (h.velocity_mem ha) fun e => by
    have h1 := g.pairing_velocity ha
    rw [show g.velocity (a, s.1) = 0 from congrArg Prod.snd e, dotProduct_zero] at h1
    exact zero_ne_one h1

/-- **Horizontal lines are critical times**: along a chart the vertical line is horizontal exactly
where the time derivative of the last coordinate vanishes. -/
theorem IsChart.horizontal_iff {a : ℝ} {s : ExtSimplex l} (ha : (a, s.1) ∈ g.dom) :
    (∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), g.curve (a, s.1), s), v.2 (Fin.last k) = 0) ↔
      g.velocity (a, s.1) (Fin.last k) = 0 := by
  rw [h.verticalSpace_curve ha]
  refine ⟨fun hv => hv _ (Submodule.mem_span_singleton_self _), fun h0 v hv => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp [h0]

end IsChart

/-- A family of curves has no points over the intervals of the directions before the last. -/
theorem not_mem_interval_castSucc {r : ℕ} (σ : PBordSimplex r 1 (k + 1) K l)
    {x : Total r (k + 1) l} (hx : x ∈ σ.M) (i : Fin k) (j : Fin (K i.castSucc + 1)) :
    ¬ ((σ.I i.castSucc).a j x.2.2 ≤ x.2.1 i.castSucc ∧
      x.2.1 i.castSucc ≤ (σ.I i.castSucc).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hxS, c, F, -, hF, -, honto⟩ := σ.cut_submersive i.castSucc j x hx h1 h2
  have hvert : ∀ f : {j // i.castSucc ≤ j} → ℝ,
      ∃ v ∈ verticalSpace σ.M x, ∀ j : {j // i.castSucc ≤ j}, v.2 j.1 = f j := fun f => by
    obtain ⟨e, he, hpe⟩ := honto (f, 0) ⟨trivial, Submodule.zero_mem _⟩
    obtain ⟨hp₁, hp₂⟩ := Prod.ext_iff.1 hpe
    refine ⟨(e.1, e.2.1), ?_, congrFun hp₁⟩
    change ((e.1, e.2.1, 0) : Ambient r (k + 1) l) ∈ tangentSpace _ _
    rw [tangentSpace_eq_ker hF hxS, show ((e.1, e.2.1, 0) : Ambient r (k + 1) l) = e from
      Prod.ext rfl (Prod.ext rfl hp₂.symm)]
    exact he
  let jlast : {j // i.castSucc ≤ j} := ⟨Fin.last k, Fin.le_last _⟩
  let jfst : {j // i.castSucc ≤ j} := ⟨i.castSucc, le_rfl⟩
  have hne : jlast ≠ jfst := fun e => (Fin.castSucc_lt_last i).ne' (congrArg Subtype.val e)
  obtain ⟨v, hv, hvj⟩ := hvert (Pi.single jlast 1)
  obtain ⟨w, hw, hwj⟩ := hvert (Pi.single jfst 1)
  have hv0 : v ≠ 0 := fun e => by simpa [e] using hvj jlast
  rw [verticalSpace_eq_span σ hx hv hv0] at hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simpa [hvj jfst, hne.symm] using hwj jfst

/-- A point of a family of curves with horizontal line avoids the intervals of the last
direction. -/
theorem not_mem_interval_last {r : ℕ} (σ : PBordSimplex r 1 (k + 1) K l)
    {x : Total r (k + 1) l} (hx : x ∈ σ.M)
    (hh : ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last k) = 0) (j : Fin (K (Fin.last k) + 1)) :
    ¬ ((σ.I (Fin.last k)).a j x.2.2 ≤ x.2.1 (Fin.last k) ∧
      x.2.1 (Fin.last k) ≤ (σ.I (Fin.last k)).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hxS, c, F, -, hF, -, honto⟩ := σ.cut_submersive (Fin.last k) j x hx h1 h2
  obtain ⟨e, he, hpe⟩ := honto (fun _ => 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  obtain ⟨hp₁, hp₂⟩ := Prod.ext_iff.1 hpe
  refine one_ne_zero ((congrFun hp₁ ⟨Fin.last k, le_rfl⟩).symm.trans (hh (e.1, e.2.1) ?_))
  change ((e.1, e.2.1, 0) : Ambient r (k + 1) l) ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker hF hxS, show ((e.1, e.2.1, 0) : Ambient r (k + 1) l) = e from
    Prod.ext rfl (Prod.ext rfl hp₂.symm)]
  exact he

end TangleGeneral.Generation
