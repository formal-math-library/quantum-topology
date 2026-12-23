import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.Chart

/-!
# Large flattenings keep the cuts of rows

A height whose part across the axis is `1 + Λ` times the rescaled part across it of a function with
a fold is, at a point critical in the coordinates after the axis, below the height on the axis less
any given width once a coordinate before the axis has a given size and `Λ` is large; and where the
coordinates before the axis are small it is above the height on the axis plus the width once a
coordinate after it has a given size.  Both hold at all scales over a compact part of the axis, for
an open set of multiples closed upwards.  So over a window of that width the cuts of the rows are
submersive outside a given neighbourhood of the axis, and narrow rows confine to it.

## Main definitions

* `TangleGeneral.Higher.IsSteepRows`, `TangleGeneral.Higher.IsSteepSides`: the two margins.

## Main results

* `exists_isSteepRows`, `isOpen_setOf_isSteepRows` and the same for sides: the margins can be
  chosen.
* `TangleGeneral.Higher.IsSteepRows.abs_lt`, `IsSteepSides.abs_lt`: what they give.
* `TangleGeneral.Higher.IsBirthChart.surjective_of_isSteepRows`: the cuts of the rows.
-/

open Canon.Bordism Set Filter Metric
open CobordismGeneral (IsAxisFunction)
open CobordismGeneral.Generation (axisZoom axisCross axisCross_eq_self single_add_axisCross
  axisCross_apply axisCross_single isSmoothAlongFibres_axisZoom axisZoom_single axisZoom_neg
  axisZoom_pos axisZoom_nonpos axisZoom_le_tangent tangent_le_axisZoom)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {p : Fin N} {P : Type}

section Defs

variable (p : Fin N) (F : (Fin N → ℝ) × P → ℝ) (lo hi W δ : P → ℝ) (s : P)

/-- At all scales over the part of the axis, where the coordinates before it have size `δ`, the
flattened rescaled height is below the axis by more than the width `W`. -/
def IsSteepRows (Λ : ℝ) : Prop :=
  0 < Λ ∧ ∀ X ∈ uIcc (lo s) (hi s), ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ sphere (0 : Fin N → ℝ) 1,
    (∀ i, p ≤ i → v i = 0) →
      W s + (1 + Λ) * axisZoom p F (Pi.single p X + δ s • v, s, t) < 0

/-- At all scales over the part of the axis, where the coordinates before it are at most `ρ` and
those after it have size `δ`, the flattened rescaled height is above the axis by more than the
width `W`. -/
def IsSteepSides (ρ Λ : ℝ) : Prop :=
  ∀ X ∈ uIcc (lo s) (hi s), ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall (0 : Fin N → ℝ) 1,
    (∀ i, p ≤ i → v i = 0) → ∀ w ∈ sphere (0 : Fin N → ℝ) 1, (∀ i, i ≤ p → w i = 0) →
      W s < (1 + Λ) * axisZoom p F (Pi.single p X + ρ • v + δ s • w, s, t)

end Defs

variable {F : (Fin N → ℝ) × P → ℝ} {lo hi W δ : P → ℝ} {s : P} {ρ ρ' Λ Λ' : ℝ}

/-- A property over a part of the axis, by the positions in the unit interval. -/
theorem forall_uIcc_iff {a b : ℝ} {Q : ℝ → Prop} :
    (∀ X ∈ uIcc a b, Q X) ↔ ∀ τ ∈ Icc (0 : ℝ) 1, Q (a + τ * (b - a)) := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨fun h τ hτ ↦ h _ ⟨τ, hτ, rfl⟩, fun h X ⟨τ, hτ, e⟩ ↦ e ▸ h τ hτ⟩

/-- Vectors with some coordinates zero form a closed set. -/
theorem isClosed_setOf_forall_eq_zero (S : Fin N → Prop) :
    IsClosed {v : Fin N → ℝ | ∀ i, S i → v i = 0} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const

variable [TopologicalSpace P] (hF : IsSmoothAlongFibres F univ)
  (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)

include hF in
/-- The rescaled height is continuous. -/
theorem continuous_axisZoom : Continuous (axisZoom p F) :=
  continuousOn_univ.1 (isSmoothAlongFibres_axisZoom p hF).continuousOn

include hF in
/-- The rescaled height at moving points of the axis and moving vectors off it. -/
theorem continuous_axisZoom_add {Z : Type*} [TopologicalSpace Z] {X t : Z → ℝ}
    {u : Z → Fin N → ℝ} {r : Z → P} (hX : Continuous X) (ht : Continuous t) (hu : Continuous u)
    (hr : Continuous r) :
    Continuous fun z ↦ axisZoom p F (Pi.single p (X z) + u z, r z, t z) :=
  (continuous_axisZoom hF).comp ((((continuous_single (A := fun _ : Fin N ↦ ℝ) p).comp hX).add
    hu).prodMk (hr.prodMk ht))

include hF in
/-- **Being steep on the rows is open.** -/
theorem isOpen_setOf_isSteepRows (hlo : Continuous lo) (hhi : Continuous hi) (hW : Continuous W)
    (hδ : Continuous δ) : IsOpen {q : P × ℝ | IsSteepRows p F lo hi W δ q.1 q.2} := by
  refine isOpen_iff_eventually.2 fun q hq ↦ ?_
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ))
    (b := 1)).prod ((isCompact_sphere (0 : Fin N → ℝ) 1).inter_right
      (isClosed_setOf_forall_eq_zero (p ≤ ·))))
  have hZ := continuous_axisZoom_add (p := p) hF
    (X := fun z : (P × ℝ) × ℝ × ℝ × (Fin N → ℝ) ↦ lo z.1.1 + z.2.1 * (hi z.1.1 - lo z.1.1))
    (t := fun z ↦ z.2.2.1) (u := fun z ↦ δ z.1.1 • z.2.2.2) (r := fun z ↦ z.1.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  simp only [IsSteepRows, mem_ofPred_eq] at hq ⊢
  generalize axisZoom p F = A at hq hZ ⊢
  have hf : Continuous fun z : (P × ℝ) × ℝ × ℝ × (Fin N → ℝ) ↦ W z.1.1 + (1 + z.1.2) *
      A (Pi.single p (lo z.1.1 + z.2.1 * (hi z.1.1 - lo z.1.1)) + δ z.1.1 • z.2.2.2,
        z.1.1, z.2.2.1) := (hW.comp
          (continuous_fst.comp continuous_fst)).add
            ((continuous_const.add (continuous_snd.comp continuous_fst)).mul hZ)
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hq.1),
    hK.eventually_forall_of_forall_eventually (P := fun (z : P × ℝ) y ↦ W z.1 + (1 + z.2) *
      A (Pi.single p (lo z.1 + y.1 * (hi z.1 - lo z.1)) + δ z.1 • y.2.2, z.1, y.2.1) < 0)
      fun y hy ↦ hf.continuousAt.eventually_lt (continuousAt_const (y := (0 : ℝ))) (x₀ := (q, y))
      (forall_uIcc_iff.1 hq.2 y.1 hy.1 y.2.1 hy.2.1 y.2.2 hy.2.2.1 hy.2.2.2)] with z hz₁ hz₂
  exact ⟨hz₁, forall_uIcc_iff.2 fun τ hτ t ht v hv hv' ↦ hz₂ (τ, t, v) ⟨hτ, ht, hv, hv'⟩⟩

include hF in
/-- **Being steep on the sides is open.** -/
theorem isOpen_setOf_isSteepSides (hlo : Continuous lo) (hhi : Continuous hi) (hW : Continuous W)
    (hδ : Continuous δ) :
    IsOpen {q : P × ℝ × ℝ | IsSteepSides p F lo hi W δ q.1 q.2.1 q.2.2} := by
  refine isOpen_iff_eventually.2 fun q hq ↦ ?_
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ))
    (b := 1)).prod (((isCompact_closedBall (0 : Fin N → ℝ) 1).inter_right
      (isClosed_setOf_forall_eq_zero (p ≤ ·))).prod
        ((isCompact_sphere (0 : Fin N → ℝ) 1).inter_right
      (isClosed_setOf_forall_eq_zero (· ≤ p)))))
  have hZ := continuous_axisZoom_add (p := p) hF
    (X := fun z : (P × ℝ × ℝ) × ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) ↦
      lo z.1.1 + z.2.1 * (hi z.1.1 - lo z.1.1))
    (t := fun z ↦ z.2.2.1) (u := fun z ↦ z.1.2.1 • z.2.2.2.1 + δ z.1.1 • z.2.2.2.2)
    (r := fun z ↦ z.1.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  simp only [← add_assoc] at hZ
  simp only [IsSteepSides, mem_ofPred_eq] at hq ⊢
  generalize axisZoom p F = A at hq hZ ⊢
  have hf : Continuous fun z : (P × ℝ × ℝ) × ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) ↦
      (1 + z.1.2.2) * A (Pi.single p (lo z.1.1 + z.2.1 * (hi z.1.1 - lo z.1.1)) +
        z.1.2.1 • z.2.2.2.1 + δ z.1.1 • z.2.2.2.2, z.1.1, z.2.2.1) := (continuous_const.add
          (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul hZ
  have hev : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ
      (closedBall (0 : Fin N → ℝ) 1 ∩ {v | ∀ i, p ≤ i → v i = 0}) ×ˢ
        (sphere (0 : Fin N → ℝ) 1 ∩ {w | ∀ i, i ≤ p → w i = 0}),
      ∀ᶠ z : (P × ℝ × ℝ) × ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) in 𝓝 (q, y), W z.1.1 <
        (1 + z.1.2.2) * A (Pi.single p (lo z.1.1 + z.2.1 * (hi z.1.1 - lo z.1.1)) +
          z.1.2.1 • z.2.2.2.1 + δ z.1.1 • z.2.2.2.2, z.1.1, z.2.2.1) := fun y hy ↦
    (hW.comp (continuous_fst.comp continuous_fst)).continuousAt.eventually_lt hf.continuousAt
      (forall_uIcc_iff.1 hq y.1 hy.1 y.2.1 hy.2.1 y.2.2.1 hy.2.2.1.1 hy.2.2.1.2
        y.2.2.2 hy.2.2.2.1 hy.2.2.2.2)
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := fun (z : P × ℝ × ℝ) y ↦ W z.1 <
    (1 + z.2.2) * A (Pi.single p (lo z.1 + y.1 * (hi z.1 - lo z.1)) + z.2.1 • y.2.2.1 +
      δ z.1 • y.2.2.2, z.1, y.2.1)) hev] with z hz
  exact forall_uIcc_iff.2 fun τ hτ t ht v hv hv' w hw hw' ↦
    hz (τ, t, v, w) ⟨hτ, ht, ⟨hv, hv'⟩, hw, hw'⟩

omit [TopologicalSpace P] in
/-- A vector with no part before or after has its whole part across the axis. -/
theorem axisCross_single_add_smul (X c : ℝ) {v : Fin N → ℝ} (hv : v p = 0) :
    axisCross p (Pi.single p X + c • v) = c • v := by
  rw [map_add, axisCross_single, zero_add, map_smul, axisCross_eq_self p hv]

include hF hA in
/-- Steep multiples on the rows are closed upwards. -/
theorem IsSteepRows.mono (h : IsSteepRows p F lo hi W δ s Λ) (hle : Λ ≤ Λ') :
    IsSteepRows p F lo hi W δ s Λ' := by
  refine ⟨h.1.trans_le hle, fun X hX t ht v hv hv' ↦ ?_⟩
  have hn : axisZoom p F (Pi.single p X + δ s • v, s, t) ≤ 0 :=
    axisZoom_nonpos p hF hA fun i hi ↦ by simp [hi.ne', hv' i hi.le]
  nlinarith [h.2 X hX t ht v hv hv', mul_le_mul_of_nonpos_right hle hn]

omit [TopologicalSpace P] in
/-- Where the width is not negative, steep multiples on the sides are closed upwards. -/
theorem IsSteepSides.mono (h : IsSteepSides p F lo hi W δ s ρ Λ) (hW : 0 ≤ W s)
    (hΛ : 0 < 1 + Λ) (hle : Λ ≤ Λ') : IsSteepSides p F lo hi W δ s ρ Λ' :=
  fun X hX t ht v hv hv' w hw hw' ↦ by
    have h₁ := h X hX t ht v hv hv' w hw hw'
    exact h₁.trans_le (mul_le_mul_of_nonneg_right (by linarith)
      (pos_of_mul_pos_right (hW.trans_lt h₁) hΛ.le).le)

omit [TopologicalSpace P] in
/-- Narrower rows are steep with them. -/
theorem IsSteepSides.anti (h : IsSteepSides p F lo hi W δ s ρ Λ) (hρ' : 0 ≤ ρ') (hρ : 0 < ρ)
    (hle : ρ' ≤ ρ) : IsSteepSides p F lo hi W δ s ρ' Λ := fun X hX t ht v hv hv' w hw hw' ↦ by
  have h₁ := h X hX t ht ((ρ' / ρ) • v) ?_ (fun i hi ↦ by simp [hv' i hi]) w hw hw'
  · rwa [smul_smul, mul_div_cancel₀ _ hρ.ne'] at h₁
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hρ' hρ.le)]
  exact mul_le_one₀ ((div_le_one hρ).2 hle) (norm_nonneg _) (mem_closedBall_zero_iff.1 hv)

include hF hA in
/-- **Some multiple is steep on the rows.** -/
theorem exists_isSteepRows (hδ : 0 < δ s) : ∃ Λ, IsSteepRows p F lo hi W δ s Λ := by
  have hc := continuous_axisZoom_add (p := p) hF (X := fun y : ℝ × ℝ × (Fin N → ℝ) ↦ y.1)
    (t := fun y ↦ y.2.1) (u := fun y ↦ δ s • y.2.2) (r := fun _ ↦ s) (by fun_prop) (by fun_prop)
    (by fun_prop) continuous_const
  have hneg : ∀ X, ∀ t : ℝ, ∀ v ∈ sphere (0 : Fin N → ℝ) 1, (∀ i, p ≤ i → v i = 0) →
      axisZoom p F (Pi.single p X + δ s • v, s, t) < 0 := fun X t v hv hv' ↦ by
    refine axisZoom_neg p hF hA (fun i hi ↦ by simp [hi.ne', hv' i hi.le]) ?_
    rw [axisCross_single_add_smul _ _ (hv' p le_rfl)]
    exact smul_ne_zero hδ.ne' (ne_zero_of_mem_unit_sphere ⟨_, hv⟩)
  simp only [IsSteepRows]
  generalize axisZoom p F = A at hc hneg ⊢
  obtain ⟨m, hm, hle⟩ := ((isCompact_uIcc (a := lo s) (b := hi s)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_sphere (0 : Fin N → ℝ) 1).inter_right
      (isClosed_setOf_forall_eq_zero (p ≤ ·))))).exists_forall_le'
    (f := fun y : ℝ × ℝ × (Fin N → ℝ) ↦ -A (Pi.single p y.1 + δ s • y.2.2, s, y.2.1))
    (a := 0) hc.neg.continuousOn fun y hy ↦ neg_pos.2 (hneg _ _ _ hy.2.2.1 hy.2.2.2)
  refine ⟨|W s| / m + 1, by positivity, fun X hX t ht v hv hv' ↦ ?_⟩
  have h₁ := hle (X, t, v) ⟨hX, ht, hv, hv'⟩
  have h₂ : (1 + (|W s| / m + 1)) * m = |W s| + 2 * m := by field_simp; ring
  have h₃ : 0 ≤ |W s| / m := by positivity
  nlinarith [le_abs_self (W s),
    mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ 1 + (|W s| / m + 1))]

include hF hA in
/-- **Narrow rows are steep on the sides** over no width. -/
theorem exists_isSteepSides_zero (hδ : 0 < δ s) :
    ∃ ρ > 0, IsSteepSides p F lo hi 0 δ s ρ 0 := by
  have hK := (isCompact_uIcc (a := lo s) (b := hi s)).prod ((isCompact_Icc (a := (0 : ℝ))
    (b := 1)).prod ((isCompact_closedBall (0 : Fin N → ℝ) 1).prod
      ((isCompact_sphere (0 : Fin N → ℝ) 1).inter_right
        (isClosed_setOf_forall_eq_zero (· ≤ p)))))
  have hc := continuous_axisZoom_add (p := p) hF
    (X := fun z : ℝ × ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) ↦ z.2.1) (t := fun z ↦ z.2.2.1)
    (u := fun z ↦ z.1 • z.2.2.2.1 + δ s • z.2.2.2.2) (r := fun _ ↦ s)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ρ y ↦ 0 < axisZoom p F
      (Pi.single p y.1 + (ρ • y.2.2.1 + δ s • y.2.2.2), s, y.2.1)) fun y hy ↦ by
    refine continuousAt_const.eventually_lt hc.continuousAt ?_
    have hw := hy.2.2.2
    simp only [zero_smul, zero_add]
    refine axisZoom_pos p hF hA (fun i hi ↦ by simp [hi.ne, hw.2 i hi.le]) ?_
    rw [axisCross_single_add_smul _ _ (hw.2 p le_rfl)]
    exact smul_ne_zero hδ.ne' (ne_zero_of_mem_unit_sphere ⟨_, hw.1⟩)
  obtain ⟨ρ, hρ, hpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ρ, hpos, fun X hX t ht v hv hv' w hw hw' ↦ by
    simpa [add_assoc] using hρ (X, t, v, w) ⟨hX, ht, hv, hw, hw'⟩⟩

include hF in
/-- **Narrow rows have a multiple steep on the sides.** -/
theorem IsSteepSides.exists_width (h : IsSteepSides p F lo hi 0 δ s ρ 0) :
    ∃ Λ > 0, IsSteepSides p F lo hi W δ s ρ Λ := by
  have hc := continuous_axisZoom_add (p := p) hF
    (X := fun y : ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) ↦ y.1) (t := fun y ↦ y.2.1)
    (u := fun y ↦ ρ • y.2.2.1 + δ s • y.2.2.2) (r := fun _ ↦ s) (by fun_prop) (by fun_prop)
    (by fun_prop) continuous_const
  simp only [IsSteepSides] at h ⊢
  generalize axisZoom p F = A at h hc ⊢
  obtain ⟨m, hm, hle⟩ := ((isCompact_uIcc (a := lo s) (b := hi s)).prod ((isCompact_Icc
    (a := (0 : ℝ)) (b := 1)).prod (((isCompact_closedBall (0 : Fin N → ℝ) 1).inter_right
      (isClosed_setOf_forall_eq_zero (p ≤ ·))).prod
        ((isCompact_sphere (0 : Fin N → ℝ) 1).inter_right
      (isClosed_setOf_forall_eq_zero (· ≤ p)))))).exists_forall_le'
    (f := fun y : ℝ × ℝ × (Fin N → ℝ) × (Fin N → ℝ) ↦
      A (Pi.single p y.1 + (ρ • y.2.2.1 + δ s • y.2.2.2), s, y.2.1))
    (a := 0) hc.continuousOn fun y hy ↦ by
        simpa [add_assoc] using
          h y.1 hy.1 y.2.1 hy.2.1 y.2.2.1 hy.2.2.1.1 hy.2.2.1.2 y.2.2.2 hy.2.2.2.1 hy.2.2.2.2
  refine ⟨|W s| / m + 1, by positivity, fun X hX t ht v hv hv' w hw hw' ↦ ?_⟩
  have h₁ := hle (X, t, v, w) ⟨hX, ht, ⟨hv, hv'⟩, hw, hw'⟩
  simp only [← add_assoc] at h₁
  have h₂ : (1 + (|W s| / m + 1)) * m = |W s| + 2 * m := by field_simp; ring
  have h₃ : 0 ≤ |W s| / m := by positivity
  nlinarith [le_abs_self (W s),
    mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ 1 + (|W s| / m + 1))]

/-- The part of a vector on some coordinates, scaled into a sphere. -/
theorem exists_sphere_part (u : Fin N → ℝ) (S : Fin N → Prop) [DecidablePred S] {d : ℝ}
    (hd : 0 < d) {i : Fin N} (hi : S i) (h : d ≤ |u i|) :
    ∃ v ∈ sphere (0 : Fin N → ℝ) 1, (∀ j, ¬ S j → v j = 0) ∧ ∃ c ∈ Ioc (0 : ℝ) 1,
      d • v = c • fun j ↦ if S j then u j else 0 := by
  set η : Fin N → ℝ := fun j ↦ if S j then u j else 0 with hη
  have hle : d ≤ ‖η‖ := by
    refine h.trans (le_trans (le_of_eq ?_) (norm_le_pi_norm η i))
    simp [hη, hi]
  have h0 : 0 < ‖η‖ := hd.trans_le hle
  refine ⟨‖η‖⁻¹ • η, ?_, fun j hj ↦ by simp [hη, hj], d / ‖η‖,
    ⟨div_pos hd h0, (div_le_one h0).2 hle⟩, by rw [smul_smul, div_eq_mul_inv]⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

include hF hA in
/-- **Steep rows**: a point critical in the coordinates after the axis and at most the width below
it has the coordinates before the axis small. -/
theorem IsSteepRows.abs_lt (h : IsSteepRows p F lo hi W δ s Λ) (hδ : 0 < δ s) {u : Fin N → ℝ}
    {t : ℝ} (hX : u p ∈ uIcc (lo s) (hi s)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfold : ∀ v : Fin N → ℝ, (∀ i, i ≤ p → v i = 0) →
      fibreDeriv (axisZoom p F) (u, s, t) v = 0)
    (hlev : -W s ≤ (1 + Λ) * axisZoom p F (u, s, t)) {i : Fin N} (hi : i < p) :
    |u i| < δ s := by
  refine not_le.1 fun hle ↦ ?_
  obtain ⟨v, hv, hv', c, hc, hcv⟩ := exists_sphere_part u (· < p) hδ hi hle
  set η : Fin N → ℝ := fun j ↦ if j < p then u j else 0 with hη
  have hη0 : ∀ j, p ≤ j → η j = 0 := fun j hj ↦ if_neg hj.not_gt
  set e : Fin N → ℝ := Pi.single p (u p) with he
  -- the fold lies below the point before the axis
  have h₁ : axisZoom p F (u, s, t) ≤ axisZoom p F (e + η, s, t) := by
    have hz : ∀ j, j ≤ p → (e + η - u) j = 0 := fun j hj ↦ by
      rcases hj.eq_or_lt with rfl | hj
      · simp [he, hη]
      · simp [he, hη, hj, hj.ne]
    simpa [hfold _ hz] using tangent_le_axisZoom p hF hA s t hz
  -- along the ray it falls
  have h₂ := axisZoom_le_tangent p hF hA (x := e + c • η) (y := e + η) s t fun j hj ↦ by
    simp [hη0 j hj]
  have h₃ := axisZoom_le_tangent p hF hA (x := e + c • η) (y := e) s t fun j hj ↦ by
    simp [hη0 j hj]
  rw [show e + η - (e + c • η) = (1 - c) • η by module, map_smul, smul_eq_mul] at h₂
  rw [show e - (e + c • η) = -(c • η) by abel, map_neg, map_smul, smul_eq_mul,
    axisZoom_single p hF] at h₃
  have h₄ := h.2 (u p) hX t ht v hv fun j hj ↦ hv' j hj.not_gt
  rw [hcv] at h₄
  have hn : axisZoom p F (e + η, s, t) ≤ 0 :=
    axisZoom_nonpos p hF hA fun j hj ↦ by simp [he, hj.ne', hη0 j hj.le]
  have h₅ : c * axisZoom p F (e + η, s, t) ≤ axisZoom p F (e + c • η, s, t) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hc.1.le,
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 hc.2)]
  have h₆ := h.1
  nlinarith [mul_le_mul_of_nonpos_right hc.2 hn,
    mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ 1 + Λ)]

include hF hA in
/-- **Steep sides**: a point with small coordinates before the axis and at most the width above it
has those after the axis small. -/
theorem IsSteepSides.abs_lt (h : IsSteepSides p F lo hi W δ s ρ Λ) (hδ : 0 < δ s) (hρ : 0 < ρ)
    (hW : 0 ≤ W s) (hΛ : 0 < 1 + Λ) {u : Fin N → ℝ} {t : ℝ} (hX : u p ∈ uIcc (lo s) (hi s))
    (ht : t ∈ Icc (0 : ℝ) 1) (hrow : ∀ i, i < p → |u i| ≤ ρ)
    (hlev : (1 + Λ) * axisZoom p F (u, s, t) ≤ W s) {i : Fin N} (hi : p < i) :
    |u i| < δ s := by
  refine not_le.1 fun hle ↦ ?_
  obtain ⟨w, hw, hw', c, hc, hcw⟩ := exists_sphere_part u (p < ·) hδ hi hle
  set ζ : Fin N → ℝ := fun j ↦ if p < j then u j else 0 with hζ
  have hζ0 : ∀ j, j ≤ p → ζ j = 0 := fun j hj ↦ if_neg hj.not_gt
  set η : Fin N → ℝ := fun j ↦ if j < p then u j else 0 with hη
  set e : Fin N → ℝ := Pi.single p (u p) with he
  have hu : e + η + ζ = u := funext fun j ↦ by
    rcases lt_trichotomy j p with hj | rfl | hj
    · simp [he, hη, hζ, hj, hj.ne, hj.not_gt]
    · simp [he, hη, hζ]
    · simp [he, hη, hζ, hj, hj.ne', hj.not_gt]
  have hv : (ρ⁻¹ • η) ∈ closedBall (0 : Fin N → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_le_iff₀ hρ, mul_one, pi_norm_le_iff_of_nonneg hρ.le]
    intro j
    by_cases hj : j < p <;> simp [hη, hj, hρ.le, hrow]
  have h₄ := h (u p) hX t ht _ hv (fun j hj ↦ by simp [hη, hj.not_gt]) w hw
    fun j hj ↦ hw' j hj.not_gt
  rw [smul_inv_smul₀ hρ.ne', hcw] at h₄
  have h₂ := tangent_le_axisZoom p hF hA (x := e + η + c • ζ) (y := u) s t fun j hj ↦ by
    rw [← hu]
    simp [hζ0 j hj]
  have h₃ := tangent_le_axisZoom p hF hA (x := e + η + c • ζ) (y := e + η) s t fun j hj ↦ by
    simp [hζ0 j hj]
  rw [show u - (e + η + c • ζ) = (1 - c) • ζ by rw [← hu]; module, map_smul, smul_eq_mul] at h₂
  rw [show e + η - (e + η + c • ζ) = -(c • ζ) by abel, map_neg, map_smul, smul_eq_mul] at h₃
  have hn : axisZoom p F (e + η, s, t) ≤ 0 :=
    axisZoom_nonpos p hF hA fun j hj ↦ by simp [he, hη, hj.ne', hj.not_gt]
  have h₅ : axisZoom p F (e + η + c • ζ, s, t) ≤ c * axisZoom p F (u, s, t) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hc.1.le,
      mul_le_mul_of_nonneg_left (h₃.trans hn) (sub_nonneg.2 hc.2)]
  nlinarith [mul_le_mul_of_nonneg_left h₅ hΛ.le, mul_le_mul_of_nonneg_left hlev hc.1.le,
    mul_le_mul_of_nonneg_right hc.2 hW]

section Cut

variable {k n l : ℕ} {p : Fin (n + 1)} {M : Set (HigherBord.Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

omit [TopologicalSpace P] in
/-- **The cuts of the rows**: where the height moves in a direction after the axis, the sheet has
every value from each row on. -/
theorem IsBirthChart.surjective_of_fderiv_ne_zero (h : IsBirthChart p M dom φ G sh)
    {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom) {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, i ≤ p → u i = 0) (hne : fderiv ℝ (fun x ↦ G (x, q.2)) q.1 u ≠ 0)
    {r : Fin (k + (n + 1))} (hk : k ≤ r) (hr : k + n ≤ r + ((p : ℕ) + 1)) :
    Function.Surjective fun v (a : {a // r ≤ a}) ↦ fderiv ℝ φ q (v, 0) a.1 := by
  intro f
  have hd : DifferentiableAt ℝ φ q :=
    (h.contDiffOn.differentiableOn (by simp) q hq).differentiableAt (h.isOpen.mem_nhds hq)
  have hev := h.isOpen.mem_nhds hq
  have hlast : ∀ v, fderiv ℝ φ q (v, 0) (Fin.last (k + n)) =
      fderiv ℝ (fun x ↦ G (x, q.2)) q.1 v := fun v ↦ by
    have hG := (h.contDiff_height.differentiable (by simp) q).hasFDerivAt
    have e := ((hasFDerivAt_pi'.1 hd.hasFDerivAt) (Fin.last (k + n))).unique
      (hG.congr_of_eventuallyEq (eventually_of_mem hev fun _ ↦ h.last_eq _))
    rw [show (fun x ↦ G (x, q.2)) = G ∘ fun x ↦ (x, q.2) from rfl,
      (hG.comp q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).fderiv]
    exact DFunLike.congr_fun e (v, 0)
  let D := fderiv ℝ sh (q.1 p, q.2)
  have hrow : ∀ (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : i ≤ p)
      (hi' : (p : ℕ) + 1 ≤ n + i),
      fderiv ℝ φ q (v, 0) ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = v i + D (v p, 0) i := by
    intro v i hi hi'
    have hc := fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
      i).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))
    have hs := ((hasFDerivAt_pi'.1 (h.contDiff_shift.differentiable (by simp)
      (q.1 p, q.2)).hasFDerivAt) i).comp q ((hc p).prodMk (hasFDerivAt_snd (p := q)))
    exact DFunLike.congr_fun (((hasFDerivAt_pi'.1 hd.hasFDerivAt) _).unique
      (((hc i).add hs).congr_of_eventuallyEq
        (eventually_of_mem hev fun q' hq' ↦ h.row_eq q' hq' i hi hi'))) (v, 0)
  let g : Fin (k + (n + 1)) → ℝ := fun a ↦ if ha : r ≤ a then f ⟨a, ha⟩ else 0
  let y : ℝ := if n = 0 then 0 else g ⟨k + n - 1, by omega⟩
  let v₀ : Fin (n + 1) → ℝ := fun i ↦ if i = p then y else if hi : i < p then
    g ⟨k + n + i - ((p : ℕ) + 1), by have := Fin.lt_def.1 hi; omega⟩ - D (y, 0) i else 0
  let c := (g (Fin.last (k + n)) - fderiv ℝ (fun x ↦ G (x, q.2)) q.1 v₀) /
    fderiv ℝ (fun x ↦ G (x, q.2)) q.1 u
  refine ⟨v₀ + c • u, funext fun ⟨a, ha⟩ ↦ ?_⟩
  have hga : g a = f ⟨a, ha⟩ := dif_pos ha
  rw [← hga]
  rcases eq_or_ne a (Fin.last (k + n)) with rfl | hal
  · show fderiv ℝ φ q (v₀ + c • u, 0) _ = _
    rw [hlast, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
    ring
  have ha' : (a : ℕ) < k + n := Fin.val_lt_last hal
  have ha'' : (r : ℕ) ≤ a := ha
  let i : Fin (n + 1) := ⟨a + ((p : ℕ) + 1) - (k + n), by omega⟩
  have hi : i ≤ p := Fin.le_def.2 (show (a : ℕ) + ((p : ℕ) + 1) - (k + n) ≤ p by omega)
  have hi' : (p : ℕ) + 1 ≤ n + i :=
    show (p : ℕ) + 1 ≤ n + ((a : ℕ) + ((p : ℕ) + 1) - (k + n)) by omega
  have hai : (⟨k + n + i - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) = a :=
    Fin.ext (show k + n + ((a : ℕ) + ((p : ℕ) + 1) - (k + n)) - ((p : ℕ) + 1) = a by omega)
  have hn : n ≠ 0 := by omega
  show fderiv ℝ φ q (v₀ + c • u, 0) a = g a
  rw [← hai, hrow _ i hi hi']
  have hyp : (v₀ + c • u) p = y := by simp [v₀, hu p le_rfl]
  rw [hyp, Pi.add_apply, Pi.smul_apply, hu i hi, smul_zero, add_zero]
  rcases hi.eq_or_lt with e | e
  · have hD : D (y, 0) i = 0 := by
      have h0 : HasFDerivAt (fun z ↦ sh z i)
          (0 : ℝ × (Fin (l + 1) → ℝ) →L[ℝ] ℝ) (q.1 p, q.2) := by
        rw [show (fun z ↦ sh z i) = fun _ ↦ 0 from funext fun z ↦ by rw [e]; exact h.shift_axis z]
        exact hasFDerivAt_const _ _
      exact DFunLike.congr_fun (((hasFDerivAt_pi'.1
        (h.contDiff_shift.differentiable (by simp) (q.1 p, q.2)).hasFDerivAt) i).unique h0) (y, 0)
    rw [hD, add_zero, show v₀ i = y by simp [v₀, e]]
    simp only [y, if_neg hn]
    congr 1
    exact Fin.ext (show k + n - 1 = k + n + i - ((p : ℕ) + 1) by
      have := congrArg Fin.val e; omega)
  · simp [v₀, e, e.ne]

/-- **Steep rows keep the cuts**: over a height which is `1 + Λ` times the rescaled one across the
axis, a point at most the width below the axis with a coordinate before the axis large has every
value from each row on. -/
theorem IsBirthChart.surjective_of_isSteepRows {F : (Fin (n + 1) → ℝ) × P → ℝ}
    (hF : IsSmoothAlongFibres F univ) (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
    {lo hi W δ : P → ℝ} {s : P} {Λ : ℝ} (hrows : IsSteepRows p F lo hi W δ s Λ) (hδ : 0 < δ s)
    (h : IsBirthChart p M dom φ G sh) {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom)
    {X t c : ℝ} (hX : X ∈ uIcc (lo s) (hi s)) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : ∀ y : Fin (n + 1) → ℝ, y p = q.1 p → G (y, q.2) =
      c + (1 + Λ) * axisZoom p F (Pi.single p X + axisCross p y, s, t))
    (hlev : c - W s ≤ φ q (Fin.last (k + n))) {i : Fin (n + 1)} (hi : i < p)
    (hfar : δ s ≤ |q.1 i|) {r : Fin (k + (n + 1))} (hk : k ≤ r)
    (hr : k + n ≤ r + ((p : ℕ) + 1)) :
    Function.Surjective fun v (a : {a // r ≤ a}) ↦ fderiv ℝ φ q (v, 0) a.1 := by
  set x : Fin (n + 1) → ℝ := Pi.single p X + axisCross p q.1 with hx
  have hxp : x p = X := by simp [hx]
  rw [h.last_eq q hq, he q.1 rfl] at hlev
  by_contra hsur
  refine absurd (hrows.abs_lt hF hA hδ (u := x) (by rwa [hxp]) ht (fun v hv ↦ ?_)
    (by linarith) hi) (not_lt.2 (hfar.trans_eq ?_))
  · by_contra hne
    refine hsur (h.surjective_of_fderiv_ne_zero hq hv ?_ hk hr)
    have hd : HasDerivAt (fun τ : ℝ ↦ G (q.1 + τ • v, q.2))
        (fderiv ℝ (fun y ↦ G (y, q.2)) q.1 v) 0 :=
      ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        q.1).hasFDerivAt.hasLineDerivAt v
    have hz : HasDerivAt (fun τ : ℝ ↦ c + (1 + Λ) * axisZoom p F (x + τ • v, s, t))
        ((1 + Λ) * fibreDeriv (axisZoom p F) (x, s, t) v) 0 :=
      ((((isSmoothAlongFibres_axisZoom p hF).hasFDerivAt (q := (x, s, t))
        trivial).hasLineDerivAt v).const_mul (1 + Λ)).const_add c
    have hcong : (fun τ : ℝ ↦ G (q.1 + τ • v, q.2)) =
        fun τ ↦ c + (1 + Λ) * axisZoom p F (x + τ • v, s, t) := funext fun τ ↦ by
      rw [he _ (by simp [hv p le_rfl]), map_add, map_smul, axisCross_eq_self p (hv p le_rfl),
        ← add_assoc]
    rw [hcong] at hd
    rw [hd.unique hz]
    exact mul_ne_zero (by linarith [hrows.1]) hne
  · simp [hx, axisCross_apply, hi.ne]

end Cut

end TangleGeneral.Higher
