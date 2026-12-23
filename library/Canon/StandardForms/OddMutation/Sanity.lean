/-
Tests of Conway mutation of plane diagrams.
-/
import Canon.Lemmas.StandardForms.OddMutation.EightModel
import Canon.StandardForms.OddMutation
import Canon.Diagram.PlaneConnected
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests of mutation of plane diagrams

* The three maps of the plane and the four points.
* General laws: a diagram meets the circle in exactly four points and none of them is a crossing;
  the turned diagram is determined as a set; there is no mutation of the empty diagram.
* Examples: the figure eight with a small circle beside its crossing.  The turns about the first
  and the third axis move the circle to the other side of the crossing, that about the second
  axis only reverses it.
* The coordinates are local diffeomorphisms; a ring that crosses the figure eight outside the
  disc is kept, over or under as it was, and that diagram is connected.
* Non-examples: the circle left in place, or with the wrong direction, the mirror image of the
  figure eight, its reverse, a switched crossing outside the disc, a component that appears in
  the disc or outside it, and the round circle in coordinates where it misses the unit circle.
-/

noncomputable section

open scoped ContDiff
open Metric Diagram Diagram.Example StandardForms.OddMutation.EightModel

namespace StandardForms.OddMutation.Sanity

/-! ### The maps and the four points -/

/-- The turn about the first axis changes the sign of the second coordinate. -/
theorem planeTurn_zero (x y : ℝ) : planeTurn 0 !₂[x, y] = !₂[x, -y] := by
  ext k; fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]

/-- The turn about the second axis changes the sign of the first coordinate. -/
theorem planeTurn_one (x y : ℝ) : planeTurn 1 !₂[x, y] = !₂[-x, y] := by
  ext k; fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]

/-- The turn about the vertical axis is the central symmetry. -/
theorem planeTurn_two (x y : ℝ) : planeTurn 2 !₂[x, y] = !₂[-x, -y] := by
  ext k; fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]

/-- The maps are the vertical projections of the half turns of space. -/
theorem vertProj_halfTurn (a : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    vertProj (Knot.halfTurn a p) = planeTurn a (vertProj p) := by
  ext k; fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]

theorem planeTurn_planeTurn (a : Fin 3) (x : E2) : planeTurn a (planeTurn a x) = x := by
  ext k; fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]

theorem norm_planeTurn (a : Fin 3) (x : E2) : ‖planeTurn a x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  fin_cases a <;> simp [planeTurn, vertProj, Knot.halfTurn]

/-- The four points. -/
theorem mem_discPoints_iff {x : E2} :
    x ∈ discPoints ↔ |x 0| = (Real.sqrt 2)⁻¹ ∧ |x 1| = (Real.sqrt 2)⁻¹ := by
  constructor
  · rintro ⟨p, ⟨h0, h1, -⟩, rfl⟩
    exact ⟨by simpa [vertProj] using h0, by simpa [vertProj] using h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨!₂[x 0, x 1, 0], ⟨by simpa using h0, by simpa using h1, by simp⟩, ?_⟩
    ext k; fin_cases k <;> simp [vertProj]

/-- A turn permutes the four points. -/
theorem planeTurn_mem_discPoints (a : Fin 3) {x : E2} (h : x ∈ discPoints) :
    planeTurn a x ∈ discPoints := by
  rw [mem_discPoints_iff] at h ⊢
  fin_cases a <;> simpa [planeTurn, vertProj, Knot.halfTurn] using h

theorem norm_of_mem_discPoints {p : E2} (h : p ∈ discPoints) : ‖p‖ = 1 := by
  obtain ⟨h0, h1⟩ := mem_discPoints_iff.1 h
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, h0, h1]
  simp [inv_pow]
  norm_num

theorem firstPoint_mem :
    (!₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] : E2) ∈ discPoints := by
  rw [mem_discPoints_iff]; simp

/-! ### General laws -/

variable {n n' : ℕ} {D : PlaneDiagram n} {D' D'' : PlaneDiagram n'} {φ : E2 → E2} {a : Fin 3}

/-- The diagram meets the circle in exactly the four points. -/
theorem image_inter_circle (h : IsMutationAlong D D' φ a) :
    (⋃ i, Set.range (D i)) ∩ φ '' sphere 0 1 = φ '' discPoints := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  ext q
  constructor
  · rintro ⟨hq, x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    obtain ⟨p, hp, hxp⟩ := (hrad x (by simp [hx, hδ])).1 hq
    exact ⟨p, hp, by rw [hxp, hx, one_smul]⟩
  · rintro ⟨p, hp, rfl⟩
    have hn := norm_of_mem_discPoints hp
    exact ⟨(hrad p (by simp [hn, hδ])).2 ⟨p, hp, by simp [hn]⟩,
      p, mem_sphere_zero_iff_norm.2 hn, rfl⟩

/-- The four points lie on both diagrams. -/
theorem mem_both (h : IsMutationAlong D D' φ a) {p : E2} (hp : p ∈ discPoints) :
    φ p ∈ (⋃ i, Set.range (D i)) ∧ φ p ∈ ⋃ j, Set.range (D' j) := by
  have h1 : φ p ∈ (⋃ i, Set.range (D i)) ∩ φ '' sphere 0 1 := by
    rw [image_inter_circle h]; exact ⟨p, hp, rfl⟩
  refine ⟨h1.1, (h.image_outside _ ?_).2 h1.1⟩
  rintro ⟨x, hx, e⟩
  rw [h.injective e, mem_ball_zero_iff, norm_of_mem_discPoints hp] at hx
  exact lt_irrefl _ hx

/-- The empty diagram has no mutation. -/
theorem not_isMutationAlong_empty (D : PlaneDiagram 0) (D' : PlaneDiagram n')
    (φ : E2 → E2) (a : Fin 3) : ¬ IsMutationAlong D D' φ a := by
  intro h
  have h1 : φ !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] ∈
      (⋃ i, Set.range (D i)) ∩ φ '' sphere 0 1 := by
    rw [image_inter_circle h]; exact ⟨_, firstPoint_mem, rfl⟩
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 h1.1
  exact i.elim0

/-- The turned diagram is determined as a set. -/
theorem image_eq (h : IsMutationAlong D D' φ a) (h' : IsMutationAlong D D'' φ a) :
    (⋃ i, Set.range (D' i)) = ⋃ i, Set.range (D'' i) := by
  ext q
  by_cases hq : q ∈ φ '' ball 0 1
  · obtain ⟨x, hx, rfl⟩ := hq
    have hx' : planeTurn a x ∈ closedBall (0 : E2) 1 := by
      rw [mem_closedBall_zero_iff, norm_planeTurn]
      exact (mem_ball_zero_iff.1 hx).le
    have e := h.image_inside _ hx'
    have e' := h'.image_inside _ hx'
    rw [planeTurn_planeTurn] at e e'
    exact e.trans e'.symm
  · exact (h.image_outside q hq).trans (h'.image_outside q hq).symm

/-- The four points are no crossings: two branches along one segment would be tangent. -/
theorem not_mem_crossings (h : IsMutationAlong D D' φ a) {p : E2} (hp : p ∈ discPoints) :
    φ p ∉ D.crossings := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  have hn := norm_of_mem_discPoints hp
  have hd : HasFDerivAt φ (fderiv ℝ φ p) p :=
    (h.contDiff.differentiable (by simp) p).hasFDerivAt
  let A : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ p).toLinearMap
      (h.fderiv_injective p)).toContinuousLinearEquiv
  have hA : (A : E2 →L[ℝ] E2) = fderiv ℝ φ p := by ext1 v; rfl
  have hs : HasStrictFDerivAt φ (A : E2 →L[ℝ] E2) p := by
    rw [hA]
    exact h.contDiff.contDiffAt.hasStrictFDerivAt' hd (by simp)
  -- the velocity of a branch through the point is carried from the direction of `p`
  have key : ∀ i t, D i t = φ p → ∃ r : ℝ, deriv (D i) t = r • A p := by
    intro i t hit
    have hg : HasDerivAt (fun u => hs.localInverse φ A p (D i u))
        ((A.symm : E2 →L[ℝ] E2) (deriv (D i) t)) t := by
      refine HasFDerivAt.comp_hasDerivAt t ?_
        ((D.contDiff i).differentiable (by simp) t).hasDerivAt
      rw [hit]; exact hs.to_localInverse.hasFDerivAt
    set g := fun u => hs.localInverse φ A p (D i u) with hgdef
    have hgt : g t = p := by simp only [hgdef, hit]; exact hs.localInverse_apply_image
    have hcts := hg.continuousAt
    have hmem : ∀ᶠ u in nhds t, φ (g u) = D i u := by
      have := ((D.contDiff i).continuous.continuousAt (x := t))
      rw [ContinuousAt, hit] at this
      exact this.eventually hs.eventually_right_inverse
    have hclose : ∀ᶠ u in nhds t, |‖g u‖ - 1| < δ ∧ ‖g u - p‖ < 1 / 2 := by
      have h1 : Filter.Tendsto (fun u => ‖g u‖) (nhds t) (nhds 1) := by
        rw [← hn, ← hgt]; exact hcts.norm
      have h2 : Filter.Tendsto (fun u => ‖g u - p‖) (nhds t) (nhds 0) := by
        simpa [ContinuousAt, hgt] using (hcts.sub (continuousAt_const (y := p))).norm
      filter_upwards [(h1.sub_const 1).abs.eventually (gt_mem_nhds (by simpa using hδ)),
        h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u a b
      exact ⟨a, b⟩
    have hline : ∀ᶠ u in nhds t, g u = ‖g u‖ • p := by
      filter_upwards [hmem, hclose] with u hu hc
      have hin : φ (g u) ∈ ⋃ i, Set.range (D i) := by
        rw [hu]; exact Set.mem_iUnion.2 ⟨i, u, rfl⟩
      obtain ⟨q, hq, hgq⟩ := (hrad _ hc.1).1 hin
      suffices q = p by rw [this] at hgq; exact hgq
      obtain ⟨hq0, hq1⟩ := mem_discPoints_iff.1 hq
      obtain ⟨hp0, hp1⟩ := mem_discPoints_iff.1 hp
      have hs2 : (7 / 10 : ℝ) < (Real.sqrt 2)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (by positivity)]
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have coord : ∀ k, |q k| = |p k| → (7 / 10 : ℝ) < |p k| → q k = p k := by
        intro k hk hk'
        rcases abs_eq_abs.1 hk with e | e
        · exact e
        have h1 := (PiLp.norm_apply_le (g u - p) k).trans_lt hc.2
        rw [hgq] at h1
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, Real.norm_eq_abs] at h1
        have h3 : ‖g u‖ * -p k - p k = -((‖g u‖ + 1) * p k) := by ring
        rw [h3, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ‖g u‖ + 1)] at h1
        nlinarith [norm_nonneg (g u)]
      ext k
      fin_cases k
      · exact coord 0 (hq0.trans hp0.symm) (hp0.symm ▸ hs2)
      · exact coord 1 (hq1.trans hp1.symm) (hp1.symm ▸ hs2)
    -- so the velocity is a multiple of the direction of `p`
    obtain ⟨hp0, hp1⟩ := mem_discPoints_iff.1 hp
    have hp0' : p 0 ≠ 0 := by
      intro e
      rw [e, abs_zero] at hp0
      exact (inv_pos.2 (Real.sqrt_pos.2 two_pos)).ne hp0
    set v := (A.symm : E2 →L[ℝ] E2) (deriv (D i) t) with hv
    have hc : HasDerivAt (fun u => g u 1 * p 0 - g u 0 * p 1) (v 1 * p 0 - v 0 * p 1) t :=
      ((Knot.hasDerivAt_euclidean_iff.1 hg 1).mul_const _).sub
        ((Knot.hasDerivAt_euclidean_iff.1 hg 0).mul_const _)
    have hz : v 1 * p 0 - v 0 * p 1 = 0 := by
      refine hc.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hline] with u hu
      rw [hu]; simp; ring
    refine ⟨v 0 / p 0, ?_⟩
    have hvp : v = (v 0 / p 0) • p := by
      ext k
      fin_cases k
      · simp [div_mul_cancel₀ _ hp0']
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
        field_simp; linarith
    rw [← map_smul, ← hvp, hv]
    simp
  rintro ⟨i, j, s, t, hi, hj, hne⟩
  obtain ⟨r, hr⟩ := key i s hi
  obtain ⟨r', hr'⟩ := key j t hj
  refine D.planeDet_deriv_ne_zero (hi.trans hj.symm) hne ?_
  rw [hr, hr']
  simp [planeDet]; ring

/-- The coordinates are local diffeomorphisms: near every point they have a differentiable left
inverse. -/
theorem exists_leftInverse_nhds (h : IsMutationAlong D D' φ a) (x : E2) :
    ∃ g : E2 → E2, DifferentiableAt ℝ g (φ x) ∧ ∀ᶠ y in nhds x, g (φ y) = y := by
  let A : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ x).toLinearMap
      (h.fderiv_injective x)).toContinuousLinearEquiv
  have hA : (A : E2 →L[ℝ] E2) = fderiv ℝ φ x := by ext1 v; rfl
  have hs : HasStrictFDerivAt φ (A : E2 →L[ℝ] E2) x := by
    rw [hA]
    exact h.contDiff.contDiffAt.hasStrictFDerivAt'
      (h.contDiff.differentiable (by simp) x).hasFDerivAt (by simp)
  exact ⟨hs.localInverse φ A x, hs.to_localInverse.hasFDerivAt.differentiableAt,
    hs.eventually_left_inverse⟩

/-! ### A figure eight with a circle beside its crossing -/

theorem stripCoord_planeTurn (a : Fin 3) (x : E2) :
    stripCoord (planeTurn a x) = planeTurn a (stripCoord x) :=
  stripCoord_turn a x

theorem fderiv_stripCoord_planeTurn (a : Fin 3) (x w : E2) :
    fderiv ℝ stripCoord (planeTurn a x) (planeTurn a w) =
      planeTurn a (fderiv ℝ stripCoord x w) :=
  fderiv_stripCoord_turn a x w

theorem kinkCurve_planeTurn (a : Fin 3) (t : ℝ) :
    kinkCurve (kinkShift a t) = planeTurn a (kinkCurve t) ∧
      deriv kinkCurve (kinkShift a t) =
        ((kinkSign a : ℤ) : ℝ) • planeTurn a (deriv kinkCurve t) :=
  kinkCurve_shift a t

theorem smallCircle_planeTurn (a : Fin 3) (u σ : Bool) (t : ℝ) :
    smallCircle (newPlace a u) (newDirection a σ) (circleShift a t) =
        planeTurn a (smallCircle u σ t) ∧
      deriv (smallCircle (newPlace a u) (newDirection a σ)) (circleShift a t) =
        ((kinkSign a : ℤ) : ℝ) • planeTurn a (deriv (smallCircle u σ) t) :=
  smallCircle_shift a u σ t

/-- **The three mutations of the figure eight with a circle.**  The turns about the first and the
third axis move the circle to the other side of the crossing; that about the second axis keeps its
place and reverses it. -/
theorem isMutationAlong_eightCircle (a : Fin 3) (u σ : Bool) :
    IsMutationAlong (eightCircle u σ) (eightCircle (newPlace a u) (newDirection a σ))
      stripCoord a where
  contDiff := contDiff_stripCoord
  injective := stripCoord_injective
  fderiv_injective := fderiv_stripCoord_injective
  radial := eightCircle_radial u σ
  image_outside q hq := by
    have : ∀ u σ, q ∉ Set.range (smallCircle u σ) := fun u σ ⟨t, ht⟩ =>
      hq (ht ▸ smallCircle_mem_image_ball u σ t)
    simp only [mem_eightCircle_iff, this, or_false]
  image_inside x _ := by
    rw [stripCoord_planeTurn, mem_eightCircle_iff, mem_eightCircle_iff]
    constructor
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · refine Or.inl ⟨kinkShift a t, ?_⟩
        rw [(kinkCurve_planeTurn a t).1, ht, planeTurn_planeTurn]
      · refine Or.inr ⟨circleShift a t, ?_⟩
        have e := (smallCircle_planeTurn a (newPlace a u) (newDirection a σ) t).1
        have hu : newPlace a (newPlace a u) = u := by fin_cases a <;> simp [newPlace]
        have hσ : newDirection a (newDirection a σ) = σ := by
          fin_cases a <;> simp [newDirection]
        rw [hu, hσ, ht, planeTurn_planeTurn] at e
        exact e
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact Or.inl ⟨kinkShift a t, by rw [(kinkCurve_planeTurn a t).1, ht]⟩
      · exact Or.inr ⟨circleShift a t, by rw [(smallCircle_planeTurn a u σ t).1, ht]⟩
  branch_outside i t h := by
    obtain rfl : i = 0 := by
      by_contra hi
      obtain rfl : i = 1 := by omega
      exact h (smallCircle_mem_image_ball u σ t)
    exact ⟨0, t, 1, one_pos, rfl, (one_smul ℝ _).symm, Iff.rfl⟩
  branch_inside := ⟨kinkSign a, fun x _ i t w hx hw => by
    fin_cases i
    · refine ⟨0, kinkShift a t, 1, one_pos, ?_, ?_, ?_⟩
      · rw [stripCoord_planeTurn, ← hx]; exact (kinkCurve_planeTurn a t).1
      · rw [fderiv_stripCoord_planeTurn, hw, mul_one]; exact (kinkCurve_planeTurn a t).2
      · rw [eightCircle_crossings, Set.mem_singleton_iff]
        show _ ∧ Real.cos (kinkShift a t) = 1 ↔
          kinkCurve t = 0 ∧ ((_ ∧ Real.cos t = 1) ↔ a = 2)
        rw [kinkCurve_eq_zero_iff]
        simpa using isOver_shift a t
    · refine ⟨1, circleShift a t, 1, one_pos, ?_, ?_, ?_⟩
      · rw [stripCoord_planeTurn, ← hx]; exact (smallCircle_planeTurn a u σ t).1
      · rw [fderiv_stripCoord_planeTurn, hw, mul_one]; exact (smallCircle_planeTurn a u σ t).2
      · have hne : smallCircle u σ t ≠ 0 := by
          intro e
          exact kinkCurve_ne_smallCircle u σ 0 t
            (((kinkCurve_eq_zero_iff 0).2 Real.sin_zero).trans e.symm)
        rw [eightCircle_crossings, Set.mem_singleton_iff]
        show ((1 : Fin 2) = 0 ∧ _) ↔ smallCircle u σ t = 0 ∧ _
        simp [hne]⟩

/-- The part outside the disc is not touched: a ring that crosses the figure eight there keeps
passing over it, or under it, whatever the axis. -/
theorem isMutationAlong_eightRing (a : Fin 3) (b : Bool) :
    IsMutationAlong (eightRing b) (eightRing b) stripCoord a where
  contDiff := contDiff_stripCoord
  injective := stripCoord_injective
  fderiv_injective := fderiv_stripCoord_injective
  radial := eightRing_radial b
  image_outside _ _ := Iff.rfl
  image_inside x hx := by
    have hn := mem_closedBall_zero_iff.1 hx
    rw [mem_eightRing_iff, mem_eightRing_iff,
      or_iff_left (stripCoord_not_mem_ring (by rw [norm_planeTurn]; linarith)),
      or_iff_left (stripCoord_not_mem_ring (by linarith)), stripCoord_planeTurn]
    constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨kinkShift a t, ?_⟩
    · rw [(kinkCurve_planeTurn a t).1, ht, planeTurn_planeTurn]
    · rw [(kinkCurve_planeTurn a t).1, ht]
  branch_outside i t _ := ⟨i, t, 1, one_pos, rfl, (one_smul ℝ _).symm, Iff.rfl⟩
  branch_inside := ⟨kinkSign a, fun x hx i t w he hw => by
    have hn := mem_closedBall_zero_iff.1 hx
    fin_cases i
    · change kinkCurve t = stripCoord x at he
      refine ⟨0, kinkShift a t, 1, one_pos, ?_, ?_, ?_⟩
      · rw [stripCoord_planeTurn, ← he]; exact (kinkCurve_planeTurn a t).1
      · rw [fderiv_stripCoord_planeTurn, hw, mul_one]; exact (kinkCurve_planeTurn a t).2
      · have h0 : ∀ y, ‖y‖ ≤ 5 / 4 → ∀ s, kinkCurve s = stripCoord y →
            ¬ ∃ u, ringCurve u = kinkCurve s :=
          fun y hy s hs ⟨u, hu⟩ => stripCoord_not_mem_ring hy ⟨u, hu.trans hs⟩
        have h1 := h0 x (by linarith) t he
        have h2 := h0 (planeTurn a x) (by rw [norm_planeTurn]; linarith) (kinkShift a t)
          (by rw [stripCoord_planeTurn, ← he]; exact (kinkCurve_planeTurn a t).1)
        show ((_ ∧ (Real.cos (kinkShift a t) = 1 ∨ _)) ∨ _) ↔
          kinkCurve t ∈ (eightRing b).crossings ∧ (((_ ∧ (Real.cos t = 1 ∨ _)) ∨ _) ↔ a = 2)
        rw [he, mem_crossings_eightRing b (by linarith), ← he, kinkCurve_eq_zero_iff]
        simpa [h1, h2] using isOver_shift a t
    · exact absurd ⟨t, he⟩ (stripCoord_not_mem_ring (by linarith))⟩

/-- That pair of diagrams is connected: the ring meets the figure eight. -/
theorem isConnected_eightRing (b : Bool) : (eightRing b).IsConnected := by
  have e : (⋃ i, Set.range (eightRing b i)) = Set.range kinkCurve ∪ Set.range ringCurve :=
    Set.ext (mem_eightRing_iff b)
  show _root_.IsConnected _
  rw [e]
  obtain ⟨s, t, hst⟩ := exists_kink_eq_ring
  exact IsConnected.union ⟨kinkCurve s, ⟨s, rfl⟩, t, hst.symm⟩
    (isConnected_range contDiff_kinkCurve.continuous)
    (isConnected_range (continuous_iff_continuousAt.2 fun u =>
      (hasDerivAt_ringCurve u).continuousAt))

/-! ### What is not a mutation -/

/-- Turned about the first axis, the circle cannot stay where it is. -/
theorem not_isMutationAlong_same_place (σ σ' : Bool) :
    ¬ IsMutationAlong (eightCircle true σ) (eightCircle true σ') stripCoord 0 := by
  intro h
  set p := smallCircle true σ 0 with hp
  have hx := stripCoord_stripInv (smallCircle_sq_lt true σ 0)
  have hmem : stripInv p ∈ closedBall (0 : E2) 1 :=
    mem_closedBall_zero_iff.2 (norm_stripInv_smallCircle true σ 0).le
  have h1 := (h.image_inside _ hmem).2
    ((mem_eightCircle_iff _ _ _).2 (Or.inr ⟨0, hx.symm⟩))
  rw [stripCoord_planeTurn, hx, mem_eightCircle_iff] at h1
  rcases h1 with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine kinkCurve_ne_smallCircle false true t 0 (ht.trans ?_)
    ext k; fin_cases k <;>
      simp [smallCircle, height, planeTurn, vertProj, Knot.halfTurn]
  · have e : height true + turning σ' * (1 / 4) * Real.sin t =
        -(height true + turning σ * (1 / 4) * Real.sin 0) := by
      simpa [hp, smallCircle, planeTurn, vertProj, Knot.halfTurn] using
        congrFun (congrArg WithLp.ofLp ht) 1
    rcases σ' with _ | _ <;> simp [height, turning] at e <;>
      nlinarith [Real.sin_le_one t, Real.neg_one_le_sin t]

/-- One sign serves the whole disc: turned about the second axis, the circle beside the crossing
must be reversed, as the direction carried along fits at the four points and the crossing. -/
theorem not_isMutationAlong_same_direction (σ : Bool) :
    ¬ IsMutationAlong (eightCircle true σ) (eightCircle true σ) stripCoord 1 := by
  intro h
  obtain ⟨ε, hε⟩ := h.branch_inside
  have surj : ∀ x v, ∃ w, fderiv ℝ stripCoord x w = v := fun x v =>
    LinearMap.surjective_of_injective (f := (fderiv ℝ stripCoord x).toLinearMap)
      (fderiv_stripCoord_injective x) v
  have hzero : stripCoord 0 = 0 := by ext k; fin_cases k <;> simp [stripCoord]
  -- at the crossing the carried direction fits
  obtain ⟨w, hw⟩ := surj 0 (deriv kinkCurve 0)
  obtain ⟨j, s, c, hc, he, hd, -⟩ := hε 0 (by simp) 0 0 w
    (by rw [hzero]; exact (kinkCurve_eq_zero_iff 0).2 Real.sin_zero) hw
  rw [fderiv_stripCoord_planeTurn, hw] at hd
  rw [stripCoord_planeTurn, hzero] at he
  have hplane : planeTurn 1 (0 : E2) = 0 := by ext k; fin_cases k <;>
    simp [planeTurn, vertProj, Knot.halfTurn]
  rw [hplane] at he
  fin_cases j
  swap
  · exact kinkCurve_ne_smallCircle true σ 0 s
      (((kinkCurve_eq_zero_iff 0).2 Real.sin_zero).trans he.symm)
  change deriv kinkCurve s = _ at hd
  have hs : Real.sin s = 0 := (kinkCurve_eq_zero_iff s).1 he
  rw [deriv_kinkCurve, deriv_kinkCurve] at hd
  have e0 : Real.cos s = ((ε : ℤ) : ℝ) * c * -1 := by
    simpa [kinkVelocity, planeTurn, vertProj, Knot.halfTurn] using
      congrFun (congrArg WithLp.ofLp hd) 0
  have e1 : Real.cos s * Real.cos s - Real.sin s * Real.sin s = ((ε : ℤ) : ℝ) * c := by
    simpa [kinkVelocity, planeTurn, vertProj, Knot.halfTurn] using
      congrFun (congrArg WithLp.ofLp hd) 1
  have hε1 : ε = 1 := by
    rcases Int.units_eq_one_or ε with e | e
    · exact e
    · rw [e] at e0 e1
      simp at e0 e1
      nlinarith
  -- on the circle it does not
  have hx := stripCoord_stripInv (smallCircle_sq_lt true σ 0)
  obtain ⟨w', hw'⟩ := surj (stripInv (smallCircle true σ 0)) (deriv (smallCircle true σ) 0)
  obtain ⟨j', s', c', hc', he', hd', -⟩ := hε _
    (mem_closedBall_zero_iff.2 (norm_stripInv_smallCircle true σ 0).le) 1 0 w' hx.symm hw'
  rw [fderiv_stripCoord_planeTurn, hw'] at hd'
  rw [stripCoord_planeTurn, hx] at he'
  have ec : planeTurn 1 (smallCircle true σ 0) = smallCircle true σ Real.pi := by
    ext k; fin_cases k <;> simp [smallCircle, planeTurn, vertProj, Knot.halfTurn]
  rw [ec] at he'
  fin_cases j'
  · exact kinkCurve_ne_smallCircle true σ _ _ he'
  change deriv (smallCircle true σ) s' = _ at hd'
  change smallCircle true σ s' = _ at he'
  have hcos : Real.cos s' = -1 := by
    have : 1 / 4 * Real.cos s' = 1 / 4 * Real.cos Real.pi := congrFun (congrArg WithLp.ofLp he') 0
    rw [Real.cos_pi] at this
    linarith
  rw [deriv_smallCircle, deriv_smallCircle] at hd'
  have e2 : turning σ * (1 / 4) * Real.cos s' = c' * (turning σ * (1 / 4)) := by
    simpa [hε1, planeTurn, vertProj, Knot.halfTurn] using congrFun (congrArg WithLp.ofLp hd') 1
  rw [hcos] at e2
  rcases σ with _ | _ <;> simp [turning] at e2 <;> linarith

/-- No turn of a disc takes the figure eight to its mirror image: the crossing is inside and the
branches over and under would be the other way round. -/
theorem not_isMutationAlong_mirror (a : Fin 3) :
    ¬ IsMutationAlong kinkPlane kinkPlane.mirror stripCoord a := by
  intro h
  obtain ⟨ε, hε⟩ := h.branch_inside
  have hzero : stripCoord 0 = 0 := by ext k; fin_cases k <;> simp [stripCoord]
  have hplane : planeTurn a (0 : E2) = 0 := by
    ext k; fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective (f := (fderiv ℝ stripCoord 0).toLinearMap)
    (fderiv_stripCoord_injective 0) (deriv kinkCurve 0)
  obtain ⟨j, s, c, hc, he, hd, ho⟩ := hε 0 (by simp) 0 0 w
    (by rw [hzero]; exact (kinkCurve_eq_zero_iff 0).2 Real.sin_zero) hw
  change kinkCurve s = _ at he
  change deriv kinkCurve s = _ at hd
  have hw' : fderiv ℝ stripCoord 0 w = deriv kinkCurve 0 := hw
  rw [fderiv_stripCoord_planeTurn, hw', deriv_kinkCurve, deriv_kinkCurve] at hd
  rw [stripCoord_planeTurn, hzero, hplane] at he
  have hs : Real.sin s = 0 := (kinkCurve_eq_zero_iff s).1 he
  have hmem : kinkPlane j s ∈ kinkPlane.crossings := (kinkPlane_mem_crossings_iff j s).2 hs
  have hmem0 : kinkPlane 0 0 ∈ kinkPlane.crossings :=
    (kinkPlane_mem_crossings_iff 0 0).2 Real.sin_zero
  have hover : kinkPlane.mirror.IsOver j s ↔ ¬ kinkPlane.IsOver j s := by
    refine and_iff_right ?_
    rcases cos_eq_one_or_neg_one_of_sin_eq_zero hs with e | e
    · refine ⟨j, s + Real.pi, ?_, ?_⟩
      · exact (kinkCurve_eq_iff _ _).2 (Or.inr ⟨hs, by rw [Real.sin_add_pi, hs, neg_zero]⟩)
      · intro hk
        have := kinkPlane.over_iff_of_sameParam hk
        simp [kinkPlane_isOver_iff, e, Real.cos_add_pi] at this
        norm_num at this
    · refine ⟨j, s + Real.pi, ?_, ?_⟩
      · exact (kinkCurve_eq_iff _ _).2 (Or.inr ⟨hs, by rw [Real.sin_add_pi, hs, neg_zero]⟩)
      · intro hk
        have := kinkPlane.over_iff_of_sameParam hk
        simp [kinkPlane_isOver_iff, e, Real.cos_add_pi] at this
        norm_num at this
  rw [hover] at ho
  simp only [hmem0, true_and, true_iff, kinkPlane_isOver_iff,
    Real.cos_zero] at ho
  have c0 := congrFun (congrArg WithLp.ofLp hd) 0
  have c1 := congrFun (congrArg WithLp.ofLp hd) 1
  have hcs := cos_eq_one_or_neg_one_of_sin_eq_zero hs
  fin_cases a <;>
    simp [kinkVelocity, planeTurn, vertProj, Knot.halfTurn, hs] at c0 c1 ho <;>
    rcases hcs with e | e <;> simp [e] at c0 c1 ho <;> nlinarith

/-- The direction outside the disc is kept: the reverse of the figure eight is no mutation. -/
theorem not_isMutationAlong_reverse (a : Fin 3) :
    ¬ IsMutationAlong kinkPlane kinkPlane.reverse stripCoord a := by
  intro h
  have hq : kinkPlane 0 (Real.pi / 2) ∉ stripCoord '' ball 0 1 := by
    rintro ⟨x, -, hx⟩
    have := stripCoord_sq_lt x
    rw [hx] at this
    simp [kinkPlane_apply, kinkCurve] at this
  obtain ⟨j, s, c, hc, he, hd, -⟩ := h.branch_outside 0 (Real.pi / 2) hq
  change kinkCurve (-s) = _ at he
  change deriv (fun t => kinkCurve (-t)) s = _ at hd
  rw [deriv_comp_neg, kinkPlane_apply] at *
  rw [deriv_kinkCurve] at hd
  change -kinkVelocity (-s) = c • deriv kinkCurve (Real.pi / 2) at hd
  rw [deriv_kinkCurve] at hd
  have e0 : Real.sin (-s) = 1 := by
    simpa [kinkCurve] using congrFun (congrArg WithLp.ofLp he) 0
  have hc0 : Real.cos (-s) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (-s)]
  have e1 : -(Real.cos (-s) * Real.cos (-s) - Real.sin (-s) * Real.sin (-s)) = c * -1 := by
    simpa [kinkVelocity] using congrFun (congrArg WithLp.ofLp hd) 1
  rw [hc0, e0] at e1
  linarith

/-- Outside the disc over and under are kept: the ring cannot go from over to under. -/
theorem not_isMutationAlong_switched (a : Fin 3) :
    ¬ IsMutationAlong (eightRing true) (eightRing false) stripCoord a := by
  intro h
  obtain ⟨s, t, hst⟩ := exists_kink_eq_ring
  have hq : ringCurve t ∉ stripCoord '' ball 0 1 := by
    rintro ⟨x, hx, he⟩
    exact stripCoord_not_mem_ring (by linarith [mem_ball_zero_iff.1 hx]) ⟨t, he.symm⟩
  obtain ⟨j, u, c, hc, he, hd, ho⟩ := h.branch_outside 1 t hq
  have hover : (eightRing true).IsOver 1 t := Or.inr ⟨rfl, rfl, s, hst⟩
  have hj := ho.2 hover
  rcases hj with ⟨rfl, -⟩ | ⟨-, hb, -⟩
  · change kinkCurve u = ringCurve t at he
    change deriv kinkCurve u = c • deriv ringCurve t at hd
    exact planeDet_kink_ring he (by rw [hd]; simp [planeDet]; ring)
  · exact Bool.false_ne_true hb

/-- The points of the figure eight. -/
theorem mem_kinkPlane_iff (q : E2) :
    q ∈ ⋃ i, Set.range (kinkPlane i) ↔ q ∈ Set.range kinkCurve :=
  Set.mem_iUnion.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- No component appears outside the disc: the figure eight with a ring there is no mutation of
the figure eight alone. -/
theorem not_isMutationAlong_extraRing (a : Fin 3) (b : Bool) :
    ¬ IsMutationAlong kinkPlane (eightRing b) stripCoord a := by
  intro h
  obtain ⟨x, hx, hn, hne⟩ := exists_ring_far 1 one_pos
  have hq : stripCoord x ∉ stripCoord '' ball 0 1 := by
    rintro ⟨y, hy, he⟩
    rw [stripCoord_injective he, mem_ball_zero_iff] at hy
    linarith
  exact hne <| (stripCoord_mem_kink_iff x).1 <| (mem_kinkPlane_iff _).1 <|
    (h.image_outside _ hq).1 ((mem_eightRing_iff b _).2 (Or.inr hx))

/-- No component appears in the disc: the figure eight with a small circle beside its crossing is
no mutation of the figure eight alone. -/
theorem not_isMutationAlong_extraCircle (a : Fin 3) (u σ : Bool) :
    ¬ IsMutationAlong kinkPlane (eightCircle u σ) stripCoord a := by
  intro h
  set x := stripInv (smallCircle u σ 0) with hx
  have he : stripCoord x = smallCircle u σ 0 := stripCoord_stripInv (smallCircle_sq_lt u σ 0)
  have hb : planeTurn a x ∈ closedBall (0 : E2) 1 := by
    rw [mem_closedBall_zero_iff, norm_planeTurn]
    exact (norm_stripInv_smallCircle u σ 0).le
  have h1 : stripCoord (planeTurn a (planeTurn a x)) ∈ ⋃ j, Set.range (eightCircle u σ j) := by
    rw [planeTurn_planeTurn]
    exact (mem_eightCircle_iff u σ _).2 (Or.inr ⟨0, he.symm⟩)
  obtain ⟨t, ht⟩ := (mem_kinkPlane_iff _).1 ((h.image_inside _ hb).1 h1)
  refine kinkCurve_ne_smallCircle u σ (kinkShift a t) 0 ?_
  rw [(kinkCurve_planeTurn a t).1, ht, stripCoord_planeTurn, planeTurn_planeTurn, he]

/-- The round circle misses the unit circle after scaling, so it has no mutation there. -/
theorem not_isMutationAlong_round (D' : PlaneDiagram n) (a : Fin 3) :
    ¬ IsMutationAlong roundPlane D' (fun x => (2 : ℝ) • x) a := by
  intro h
  have h1 : (2 : ℝ) • !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] ∈
      (⋃ i, Set.range (roundPlane i)) ∩ (fun x : E2 => (2 : ℝ) • x) '' sphere 0 1 := by
    rw [image_inter_circle h]; exact ⟨_, firstPoint_mem, rfl⟩
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 h1.1
  have e := congrArg norm ht
  rw [roundPlane_apply, norm_smul, norm_of_mem_discPoints firstPoint_mem] at e
  have hn : ‖roundCurve t‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [roundCurve]
  rw [hn] at e
  norm_num at e

end StandardForms.OddMutation.Sanity

end
