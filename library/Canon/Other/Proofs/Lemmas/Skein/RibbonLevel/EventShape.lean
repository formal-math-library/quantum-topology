import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventLegs

/-!
# The legs of an event are shaped

Near a vertex or coupon of an admissible layout the legs leave in straight lines, so their offsets
at a small distance in height are multiples of their slopes, and their framings are the horizontal
parts of the framing at the node. The conditions on a layout at its nodes give the shape of the
event.

## Main results

* `Canon.Skein.RibbonLevel.Layout.isShaped_of_directions`: legs along turning directions at a
  vertex are shaped.
* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.isShaped_clusterAt`: the legs of an event, cut at
  any positive distance, are shaped.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- The horizontal displacement of a direction for one unit of height. -/
def slope (d : Point) : ℝ × ℝ := (d 1)⁻¹ • planeCoords d

theorem horizontalPart_eq_slope (d f : Point) :
    horizontalPart d f = planeCoords f - f 1 • slope d := by
  rw [horizontalPart, slope, smul_smul, div_eq_mul_inv]

section Vectors

variable {d₀ d₁ f : Point}
  (h : ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(1 - α) • d₀ + α • d₁, f])
include h

theorem eq_zero_of_combination {α x y : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (e : x • ((1 - α) • d₀ + α • d₁) + y • f = 0) : x = 0 ∧ y = 0 :=
  LinearIndependent.pair_iff.1 (h α hα) x y e

/-- While a direction turns without becoming horizontal, the horizontal part of a framing that
is not tangent does not vanish. -/
theorem zero_notMem_segment_horizontalPart (hd : 0 < d₀ 1 * d₁ 1) :
    (0 : ℝ × ℝ) ∉ segment ℝ (horizontalPart d₀ f) (horizontalPart d₁ f) := by
  rintro ⟨a, b, ha, hb, hab, e⟩
  have A : d₀ 1 ≠ 0 := left_ne_zero_of_mul hd.ne'
  have B : d₁ 1 ≠ 0 := right_ne_zero_of_mul hd.ne'
  set D := b * d₀ 1 + a * d₁ 1 with hD
  have hp : 0 < D * d₀ 1 := by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      nlinarith [mul_self_pos.2 A]
    · nlinarith [mul_pos ha hd, mul_nonneg hb (mul_self_nonneg (d₀ 1))]
  have hD0 : D ≠ 0 := left_ne_zero_of_mul hp.ne'
  have hα : b * d₀ 1 / D ∈ Icc (0 : ℝ) 1 := by
    have e₁ : b * d₀ 1 / D = b * (d₀ 1 * d₀ 1) / (D * d₀ 1) := by field_simp
    rw [e₁]
    refine ⟨div_nonneg (mul_nonneg hb (mul_self_nonneg _)) hp.le, (div_le_one hp).2 ?_⟩
    nlinarith [mul_nonneg ha hd.le]
  simp only [horizontalPart, planeCoords, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk,
    smul_eq_mul, Prod.mk_eq_zero] at e
  refine hd.ne' (eq_zero_of_combination h hα (x := -(f 1 * D)) (y := d₀ 1 * d₁ 1) ?_).2
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk] <;>
    field_simp at e ⊢ <;> grind

/-- The two legs of a turning, cut at one distance from its height, form a turn. -/
theorem isTurn_horizontalPart (hd : d₀ 1 * d₁ 1 < 0) {ε : ℝ} (hε : ε ≠ 0) :
    IsTurn (ε • slope d₀, horizontalPart d₀ f) (ε • slope d₁, horizontalPart d₁ f) := by
  have A : d₀ 1 ≠ 0 := left_ne_zero_of_mul hd.ne
  have B : d₁ 1 ≠ 0 := right_ne_zero_of_mul hd.ne
  rw [horizontalPart_eq_slope, horizontalPart_eq_slope]
  set u := slope d₀ with hu
  set w := slope d₁ - slope d₀ with hw
  have hw₁ : slope d₁ = u + w := by rw [hw, hu]; abel
  rw [hw₁]
  have e₀ : planeCoords d₀ = d₀ 1 • u := by rw [hu, slope, smul_inv_smul₀ A]
  have e₁ : planeCoords d₁ = d₁ 1 • (u + w) := by rw [← hw₁, slope, smul_inv_smul₀ B]
  clear_value u w
  obtain ⟨u₀, u₂⟩ := u
  obtain ⟨w₀, w₂⟩ := w
  simp only [planeCoords, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at e₀ e₁
  have hne : w₀ ≠ 0 ∨ w₂ ≠ 0 := by
    by_contra! hc
    obtain ⟨rfl, rfl⟩ := hc
    have hD : d₀ 1 - d₁ 1 ≠ 0 := fun e => by rw [sub_eq_zero] at e; rw [e] at hd; nlinarith
    have hα : d₀ 1 / (d₀ 1 - d₁ 1) ∈ Icc (0 : ℝ) 1 := by
      rcases A.lt_or_gt with hA | hA
      · have hB : 0 < d₁ 1 := by nlinarith
        exact ⟨div_nonneg_of_nonpos hA.le (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      · have hB : d₁ 1 < 0 := by nlinarith
        exact ⟨div_nonneg hA.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine one_ne_zero (eq_zero_of_combination h hα (x := 1) (y := 0) ?_).1
    ext i
    fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk] <;>
      field_simp <;> grind
  refine ⟨fun e => ?_, ?_, ?_⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at e
    rcases hne with hn | hn
    exacts [mul_ne_zero hε hn (by linarith [e.1]), mul_ne_zero hε hn (by linarith [e.2])]
  · simp only [planeDet, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul]
    ring
  refine or_iff_not_imp_left.2 fun hdet => ?_
  rw [not_not] at hdet
  simp only [planeDet, planeCoords, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hdet ⊢
  obtain ⟨a, ha₀, ha₂⟩ : ∃ a, f 0 - f 1 * u₀ = a * w₀ ∧ f 2 - f 1 * u₂ = a * w₂ := by
    refine ⟨((f 0 - f 1 * u₀) * w₀ + (f 2 - f 1 * u₂) * w₂) / (w₀ * w₀ + w₂ * w₂), ?_⟩
    have : w₀ * (f 2 - f 1 * u₂) - w₂ * (f 0 - f 1 * u₀) = 0 := by
      refine (mul_eq_zero.1
          (?_ : ε * (w₀ * (f 2 - f 1 * u₂) - w₂ * (f 0 - f 1 * u₀)) = 0)).resolve_left hε
      linear_combination hdet
    have hpos : 0 < w₀ * w₀ + w₂ * w₂ := by
      rcases hne with hn | hn <;> nlinarith [mul_self_pos.2 hn]
    constructor <;> rw [div_mul_eq_mul_div, eq_div_iff hpos.ne'] <;> grind
  have hpos : 0 < w₀ * w₀ + w₂ * w₂ := by
    rcases hne with hn | hn <;> nlinarith [mul_self_pos.2 hn]
  have key : a * (a - f 1) < 0 := by
    by_contra! hc
    have hnn : 0 ≤ a * d₀ 1 * ((f 1 - a) * d₁ 1) := by nlinarith
    by_cases hD : a * d₀ 1 + (f 1 - a) * d₁ 1 = 0
    · have ha : a * d₀ 1 = 0 := by nlinarith
      obtain rfl : a = 0 := (mul_eq_zero.1 ha).resolve_right A
      have hf : f 1 = 0 := (mul_eq_zero.1 (by linarith : f 1 * d₁ 1 = 0)).resolve_right B
      refine (h 0 ⟨le_rfl, zero_le_one⟩).ne_zero 1 ?_
      ext i
      fin_cases i <;> simp_all
    have hα : a * d₀ 1 / (a * d₀ 1 + (f 1 - a) * d₁ 1) ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hD with hn | hn
      · refine ⟨div_nonneg_of_nonpos ?_ hn.le, (div_le_one_of_neg hn).2 ?_⟩ <;> nlinarith
      · refine ⟨div_nonneg ?_ hn.le, (div_le_one hn).2 ?_⟩ <;> nlinarith
    refine hd.ne (neg_eq_zero.1 (eq_zero_of_combination h hα
      (x := a * d₀ 1 + (f 1 - a) * d₁ 1) (y := -(d₀ 1 * d₁ 1)) ?_).2)
    ext i
    fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk] <;>
      field_simp
    · rw [e₀.1, e₁.1]; linear_combination (-(d₀ 1 * d₁ 1)) * ha₀
    · ring
    · rw [e₀.2, e₁.2]; linear_combination (-(d₀ 1 * d₁ 1)) * ha₂
  have e : (f 0 - f 1 * u₀) * (f 0 - f 1 * (u₀ + w₀)) + (f 2 - f 1 * u₂) * (f 2 - f 1 * (u₂ + w₂))
      = a * (a - f 1) * (w₀ * w₀ + w₂ * w₂) := by
    linear_combination (f 0 - f 1 * u₀ + a * w₀ - f 1 * w₀) * ha₀ +
      (f 2 - f 1 * u₂ + a * w₂ - f 1 * w₂) * ha₂
  rw [e]
  exact mul_neg_of_neg_of_pos key hpos

end Vectors

namespace Shape

/-- The framing at the end of a segment at a vertex is that of the vertex. -/
theorem frame_eq_vertex {L : Layout S} {k : Fin S.numSegments} {b : Bool} {v : Fin S.numVertices}
    (h : S.node k b = .inl v) : L.frame k b = (L.vertex v).2 := by
  obtain rfl := S.node_eq_inl_iff.1 h
  cases b <;> simp [Layout.frame, segmentAt]

/-- The framing of the end of a segment at a stop is that of the stop. -/
theorem frame_segmentAtStop {L : Layout S} (a : Stop S.label S.numBottom S.numTop) :
    L.frame (S.segmentAtStop a) (stopArrives S.bottom S.top a) = L.stopFrame a := by
  unfold segmentAtStop
  by_cases h : stopArrives S.bottom S.top a = true
  · rw [dif_pos h, h]
    simp [Layout.frame]
  · rw [dif_neg h, Bool.eq_false_of_not_eq_true h]
    simp [Layout.frame]

end Shape

namespace Layout

variable (L : Layout S)

theorem paramAt_node {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) (b : Bool) :
    L.paramAt k (L.pos (S.node k b) 1) = if b then 1 else 0 := by
  cases b
  · simp [paramAt]
  · simp [paramAt, ← L.dir_apply_one, hd]

/-- At the height of its node a segment is at the node. -/
theorem levelPoint_fst_node {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) (b : Bool) (h' : ℝ) :
    (L.levelPoint k (L.pos (S.node k b) 1) h').1 = planeCoords (L.pos (S.node k b)) := by
  rw [levelPoint, L.paramAt_node hd]
  cases b <;> simp

/-- At the height of its node the framing of a segment is the horizontal part of the framing
there. -/
theorem levelPoint_snd_node {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) (b : Bool) (h : ℝ) :
    (L.levelPoint k h (L.pos (S.node k b) 1)).2 = horizontalPart (L.dir k) (L.frame k b) := by
  rw [levelPoint, L.paramAt_node hd]
  cases b <;> simp [frameAt]

/-- The places of a segment differ by multiples of its slope. -/
theorem levelPoint_fst_sub (k : Fin S.numSegments) (h g h' g' : ℝ) :
    (L.levelPoint k h h').1 - (L.levelPoint k g g').1 = (h - g) • slope (L.dir k) := by
  rw [levelPoint_fst, levelPoint_fst, slope]
  module

theorem levelPoint_snd_vertex {v : Fin S.numVertices} {k : Fin S.numSegments} {b : Bool}
    (hd : L.dir k 1 ≠ 0) (hb : S.node k b = .inl v) (h : ℝ) :
    (L.levelPoint k h (L.height (.inl v))).2 = horizontalPart (L.dir k) (L.vertex v).2 := by
  have e := L.levelPoint_snd_node hd b h
  rw [Shape.frame_eq_vertex hb, hb] at e
  exact e

theorem levelPoint_snd_coupon {c : Fin S.numCoupons} (ha : L.IsSloped (.inr c))
    (p : (S.label c).Port) (h : ℝ) :
    (L.levelPoint (S.segmentAtStop (.inl ⟨c, p⟩)) h (L.height (.inr c))).2 =
      drawnFrame ((S.label c).portEnd p) := by
  have e := L.levelPoint_snd_node (ha _ _ (S.node_segmentAtStop (.inl ⟨c, p⟩)))
    (stopArrives S.bottom S.top (.inl ⟨c, p⟩)) h
  rw [Shape.frame_segmentAtStop, S.node_segmentAtStop] at e
  refine e.trans ?_
  rw [horizontalPart_of_eq_zero (by simp [stopFrame])]
  simp [stopFrame, planeCoords, drawnFrame]

variable {L}

/-- Legs along directions that turn at a vertex without a tangent framing and point up and down as
in the layout have the shape of its event. -/
theorem isShaped_of_directions {v : Fin S.numVertices} {D : Fin S.numSegments → Point}
    {f : Point} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(1 - α) • D (S.segmentAt v true) + α • D (S.segmentAt v false), f])
    (hD : ∀ e, 0 < L.dir (S.segmentAt v e) 1 * D (S.segmentAt v e) 1)
    {b : Level (Fin (L.eventAt (.inl v)).event.src.length)}
    {c : Level (Fin (L.eventAt (.inl v)).event.tgt.length)}
    (hb : ∀ j, b j = ((-δ) • slope (D ((L.eventAt (.inl v)).below j)),
      horizontalPart (D ((L.eventAt (.inl v)).below j)) f))
    (hc : ∀ j, c j = (δ • slope (D ((L.eventAt (.inl v)).above j)),
      horizontalPart (D ((L.eventAt (.inl v)).above j)) f)) :
    (L.eventAt (.inl v)).event.IsShaped b c := by
  have pos_iff : ∀ e, (0 < D (S.segmentAt v e) 1 ↔ 0 < L.dir (S.segmentAt v e) 1) := fun e => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hD e) with h | h
    · exact iff_of_true h.2 h.1
    · exact iff_of_false h.2.not_gt h.1.not_gt
  have ne : ∀ e, D (S.segmentAt v e) 1 ≠ 0 := fun e => right_ne_zero_of_mul (hD e).ne'
  by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
    by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1
  · revert b c
    rw [L.eventAt_pass_up p₀ p₁]
    intro b c hb hc
    simpa [Event.IsShaped, hb, hc] using zero_notMem_segment_horizontalPart hf
      (mul_pos ((pos_iff true).2 p₀) ((pos_iff false).2 p₁))
  · revert b c
    rw [L.eventAt_maximum p₀ p₁]
    intro b c hb hc
    simpa [Event.IsShaped, hb] using isTurn_horizontalPart hf
      (mul_neg_of_pos_of_neg ((pos_iff true).2 p₀)
        ((ne false).lt_of_le (not_lt.1 (mt (pos_iff false).1 p₁)))) (neg_ne_zero.2 hδ.ne')
  · revert b c
    rw [L.eventAt_minimum p₀ p₁]
    intro b c hb hc
    simpa [Event.IsShaped, hc] using isTurn_horizontalPart hf
      (mul_neg_of_neg_of_pos ((ne true).lt_of_le (not_lt.1 (mt (pos_iff true).1 p₀)))
        ((pos_iff false).2 p₁)) hδ.ne'
  · revert b c
    rw [L.eventAt_pass_down p₀ p₁]
    intro b c hb hc
    simpa [Event.IsShaped, hb, hc, segment_symm] using zero_notMem_segment_horizontalPart hf
      (mul_pos_of_neg_of_neg ((ne true).lt_of_le (not_lt.1 (mt (pos_iff true).1 p₀)))
        ((ne false).lt_of_le (not_lt.1 (mt (pos_iff false).1 p₁))))

variable (hL : L.IsAdmissible) {a : S.EventNode} (ha : L.IsSloped a)
include ha

/-- The offsets of the legs below are multiples of their slopes. -/
theorem IsSloped.clusterAt_below_fst (δ : ℝ)
    (j : Fin (L.eventAt a).event.src.length) :
    ((L.clusterAt a (L.eventAt a) δ).below j).1 =
      (-δ) • slope (L.dir ((L.eventAt a).below j)) := by
  obtain ⟨b, hb⟩ := L.exists_end_below a j
  have e := L.levelPoint_fst_node (ha _ _ hb) b (L.height a)
  rw [hb, ← L.height_eq] at e
  simp only [Cluster.below, clusterAt, ← e, levelPoint_fst_sub]
  congr 1
  ring

/-- The offsets of the legs above are multiples of their slopes. -/
theorem IsSloped.clusterAt_above_fst (δ : ℝ)
    (j : Fin (L.eventAt a).event.tgt.length) :
    ((L.clusterAt a (L.eventAt a) δ).above j).1 = δ • slope (L.dir ((L.eventAt a).above j)) := by
  obtain ⟨b, hb⟩ := L.exists_end_above a j
  have e := L.levelPoint_fst_node (ha _ _ hb) b (L.height a)
  rw [hb, ← L.height_eq] at e
  simp only [Cluster.above, clusterAt, ← e, levelPoint_fst_sub]
  congr 1
  ring

include hL in
/-- The legs of an event, cut at a positive distance, are shaped. -/
theorem IsAdmissible.isShaped_clusterAt {δ : ℝ} (hδ : 0 < δ) :
    (L.eventAt a).event.IsShaped (L.clusterAt a (L.eventAt a) δ).below
      (L.clusterAt a (L.eventAt a) δ).above := by
  rcases a with v | c
  · refine isShaped_of_directions (D := L.dir) (f := (L.vertex v).2) hδ (hL.independent_turn v)
      (fun b => mul_self_pos.2 (ha _ b (S.node_segmentAt v b))) (fun j => ?_) fun j => ?_
    · obtain ⟨b, hb⟩ := L.exists_end_below (.inl v) j
      exact Prod.ext (ha.clusterAt_below_fst δ j)
        (L.levelPoint_snd_vertex (ha _ _ hb) hb (L.height (.inl v) - δ))
    · obtain ⟨b, hb⟩ := L.exists_end_above (.inl v) j
      exact Prod.ext (ha.clusterAt_above_fst δ j)
        (L.levelPoint_snd_vertex (ha _ _ hb) hb (L.height (.inl v) + δ))
  · have ob : ∀ i, L.outward (.inl ⟨c, .inl i⟩) 0 / -L.outward (.inl ⟨c, .inl i⟩) 1 =
        -(slope (L.dir (S.segmentAtStop (.inl ⟨c, .inl i⟩)))).1 := fun i => by
      rw [L.outward_eq]
      split_ifs <;> simp [slope, planeCoords] <;> ring
    have oa : ∀ j, L.outward (.inl ⟨c, .inr j⟩) 0 / L.outward (.inl ⟨c, .inr j⟩) 1 =
        (slope (L.dir (S.segmentAtStop (.inl ⟨c, .inr j⟩)))).1 := fun j => by
      rw [L.outward_eq]
      split_ifs <;> simp [slope, planeCoords] <;> ring
    refine ⟨fun i i' hi => ?_, fun j j' hj => ?_,
      fun i => L.levelPoint_snd_coupon ha (.inl i) (L.height (.inr c) - δ),
      fun j => L.levelPoint_snd_coupon ha (.inr j) (L.height (.inr c) + δ)⟩
    · have e := fun k => congrArg Prod.fst (ha.clusterAt_below_fst δ k)
      refine lt_of_eq_of_lt ((e i).trans ?_) (lt_of_lt_of_eq
        (mul_lt_mul_of_pos_left (hL.order_bottom c hi) hδ) ((e i').trans ?_).symm) <;>
      · refine Eq.trans ?_ (congrArg (δ * ·) (ob _)).symm
        exact (neg_mul _ _).trans (mul_neg _ _).symm
    · have e := fun k => congrArg Prod.fst (ha.clusterAt_above_fst δ k)
      refine lt_of_eq_of_lt ((e j).trans ?_) (lt_of_lt_of_eq
        (mul_lt_mul_of_pos_left (hL.order_top c hj) hδ) ((e j').trans ?_).symm) <;>
        exact (congrArg (δ * ·) (oa _)).symm

omit ha in
include hL in
/-- The colour and direction of a leg below are those of its end. -/
theorem IsAdmissible.segmentEnd_below (a : S.EventNode) :
    ∀ j, L.segmentEnd ((L.eventAt a).below j) = (L.eventAt a).event.src.get j := by
  rcases a with v | c
  · have hc : S.colour (S.segmentAt v false) = S.colour (S.segmentAt v true) := S.colour_vertex v
    by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
      rintro ⟨_ | _ | _, hj⟩ <;>
      first
      | (simp only [Event.src, List.length] at hj; omega)
      | simp [Event.src, segmentEnd, TangleEnd.flip, p₀, p₁, hc]
  · intro i
    have ho := hL.outward_bottom c i
    rw [L.outward_eq] at ho
    have hh : S.colour (S.segmentAtStop (.inl ⟨c, .inl i⟩)) = ((S.label c).bottom.get i).1 := by
      unfold Shape.segmentAtStop
      split_ifs with h
      exacts [S.colour_head _, S.colour_tail _]
    refine Prod.ext hh ?_
    change decide (0 < L.dir (S.segmentAtStop (.inl ⟨c, .inl i⟩)) 1) = ((S.label c).bottom.get i).2
    rw [show stopArrives S.bottom S.top (.inl ⟨c, .inl i⟩ : Stop S.label _ _) =
      (((S.label c).bottom.get i).2) from rfl] at ho
    cases hb : ((S.label c).bottom.get i).2 <;> rw [hb] at ho <;> simp at ho ⊢ <;> linarith

omit ha in
include hL in
/-- The colour and direction of a leg above are those of its end. -/
theorem IsAdmissible.segmentEnd_above (a : S.EventNode) :
    ∀ j, L.segmentEnd ((L.eventAt a).above j) = (L.eventAt a).event.tgt.get j := by
  rcases a with v | c
  · have hc : S.colour (S.segmentAt v false) = S.colour (S.segmentAt v true) := S.colour_vertex v
    by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
      rintro ⟨_ | _ | _, hj⟩ <;>
      first
      | (simp only [Event.tgt, List.length] at hj; omega)
      | simp [Event.tgt, segmentEnd, TangleEnd.flip, p₀, p₁, hc]
  · intro j
    have ho := hL.outward_top c j
    rw [L.outward_eq] at ho
    have hh : S.colour (S.segmentAtStop (.inl ⟨c, .inr j⟩)) = ((S.label c).top.get j).1 := by
      unfold Shape.segmentAtStop
      split_ifs with h
      exacts [S.colour_head _, S.colour_tail _]
    refine Prod.ext hh ?_
    change decide (0 < L.dir (S.segmentAtStop (.inl ⟨c, .inr j⟩)) 1) = ((S.label c).top.get j).2
    rw [show stopArrives S.bottom S.top (.inl ⟨c, .inr j⟩ : Stop S.label _ _) =
      (!((S.label c).top.get j).2) from rfl] at ho
    cases hb : ((S.label c).top.get j).2 <;> rw [hb] at ho <;> simp at ho ⊢ <;> linarith

end Layout

end Canon.Skein.RibbonLevel

end
