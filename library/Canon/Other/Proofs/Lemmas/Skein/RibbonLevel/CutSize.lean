import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LayoutFamily

/-!
# Cutting the legs of an event

In a slab that holds one vertex or coupon, the levels on the way to the event and from it are
levels and the cluster at the event is valid, once the legs are cut so near the event that they
stay nearer to it than the other segments. A continuous family of such slabs has one such
distance for all times.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsSlab`: a slab with one vertex or coupon.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.exists_isSlabSize`: a slab has a slab size.
* `Canon.Skein.RibbonLevel.Layout.IsFamily.exists_isSlabSize`: a family of slabs has one.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- Between the heights `p` and `q` lies the event `a` and no other vertex or coupon. -/
structure IsSlab (a : S.EventNode) (p q : ℝ) : Prop where
  neg_one_le : -1 ≤ p
  le_one : q ≤ 1
  lt_height : p < L.height a
  height_lt : L.height a < q
  eq_of_mem : ∀ b, L.height b ∈ Icc p q → b = a

variable {L}

namespace IsSlab

variable {a : S.EventNode} {p q : ℝ}

theorem height_ne (h : L.IsSlab a p q) {s : ℝ} (hs : s ∈ Icc p q) (hne : s ≠ L.height a)
    (b : S.EventNode) : L.height b ≠ s := fun e =>
  hne (by rw [← e, h.eq_of_mem b (e ▸ hs)])

/-- A node other than that of the event is outside the slab or on its boundary. -/
theorem node_outside (h : L.IsSlab a p q) {n : S.Node} (hn : n ≠ Shape.eventNode a) :
    L.pos n 1 ≤ p ∨ q ≤ L.pos n 1 := by
  obtain ⟨b, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
  · rw [← L.height_eq]
    by_contra! hc
    exact hn (by rw [h.eq_of_mem b ⟨hc.1.le, hc.2.le⟩])
  · rcases i with i | j
    · exact .inl (by simpa [pos] using h.neg_one_le)
    · exact .inr (by simpa [pos] using h.le_one)

theorem crossing_bounds (h : L.IsSlab a p q) (k : L.Crossing (L.height a)) :
    L.pos (L.lowNode k.1) 1 ≤ p ∧ q ≤ L.pos (L.highNode k.1) 1 := by
  obtain ⟨hl, hg⟩ := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
  constructor
  · refine (h.node_outside fun e => ?_).resolve_right (by linarith [h.height_lt])
    rw [e, ← L.height_eq] at hl
    exact hl.false
  · refine (h.node_outside fun e => ?_).resolve_left (by linarith [h.lt_height])
    rw [e, ← L.height_eq] at hg
    exact hg.false

/-- A segment through the height of the event reaches the whole slab. -/
theorem reaches_crossing (h : L.IsSlab a p q) (k : L.Crossing (L.height a))
    {s : ℝ} (hm : s ∈ Icc p q) : L.Reaches k.1 s :=
  (L.reaches_iff (L.reaches_of_crossing k).2).2
    ⟨(h.crossing_bounds k).1.trans hm.1, hm.2.trans (h.crossing_bounds k).2⟩

variable (hL : L.IsAdmissible)
include hL

/-- No segment at the event of a slab is horizontal. -/
theorem isSloped (h : L.IsSlab a p q) : L.IsSloped a := fun k b hb hd => by
  have hne : S.node k (!b) ≠ Shape.eventNode a := fun e => by
    simpa using hL.end_unique (e.trans hb.symm)
  have e : L.pos (S.node k (!b)) 1 = L.height a := by
    rw [dir_apply_one, sub_eq_zero] at hd
    rw [L.height_eq, ← hb]
    cases b
    exacts [hd, hd.symm]
  rcases h.node_outside hne with h' | h' <;> linarith [h.lt_height, h.height_lt]

/-- A leg below reaches the slab below the event. -/
theorem reaches_below (h : L.IsSlab a p q) (j : Fin (L.eventAt a).event.src.length) {s : ℝ}
    (hm : s ∈ Icc p (L.height a)) : L.Reaches ((L.eventAt a).below j) s := by
  have ha := h.isSloped hL
  obtain ⟨b, hb⟩ := L.exists_end_below a j
  have hd := ha _ b hb
  have hg := (hL.mem_below_iff ha _).1 ⟨j, rfl⟩
  have hlt := L.pos_lowNode_lt_highNode hd
  rw [hg, ← L.height_eq] at hlt
  refine (L.reaches_iff hd).2 ⟨le_trans ?_ hm.1, by rw [hg, ← L.height_eq]; exact hm.2⟩
  refine (h.node_outside fun e => ?_).resolve_right (by linarith [h.height_lt])
  rw [e, ← L.height_eq] at hlt
  exact hlt.false

/-- A leg above reaches the slab above the event. -/
theorem reaches_above (h : L.IsSlab a p q) (j : Fin (L.eventAt a).event.tgt.length) {s : ℝ}
    (hm : s ∈ Icc (L.height a) q) : L.Reaches ((L.eventAt a).above j) s := by
  have ha := h.isSloped hL
  obtain ⟨b, hb⟩ := L.exists_end_above a j
  have hd := ha _ b hb
  have hl := (hL.mem_above_iff ha _).1 ⟨j, rfl⟩
  have hlt := L.pos_lowNode_lt_highNode hd
  rw [hl, ← L.height_eq] at hlt
  refine (L.reaches_iff hd).2 ⟨by rw [hl, ← L.height_eq]; exact hm.1, hm.2.trans ?_⟩
  refine (h.node_outside fun e => ?_).resolve_left (by linarith [h.lt_height])
  rw [e, ← L.height_eq] at hlt
  exact hlt.false

end IsSlab

section Admissible

variable (hL : L.IsAdmissible)
include hL

/-- A segment through the height of an event misses its point. -/
theorem IsAdmissible.levelPoint_ne_centre (a : S.EventNode) (k : L.Crossing (L.height a))
    (h' : ℝ) : (L.levelPoint k.1 (L.height a) h').1 ≠ planeCoords (L.pos (Shape.eventNode a)) := by
  intro e
  have hk := L.reaches_of_crossing k
  have hp := L.point_paramAt_one hk.2 (L.height a)
  have e' : L.point k.1 (L.paramAt k.1 (L.height a)) = L.pos (Shape.eventNode a) :=
    eq_of_planeCoords_eq e (by rw [hp, L.height_eq])
  have h01 := L.paramAt_mem hk
  have hmem : L.paramAt k.1 (L.height a) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨h01.1.lt_of_ne fun h₀ => ?_, h01.2.lt_of_ne fun h₁ => ?_⟩
    · rw [← h₀, point_zero] at hp
      have := k.2
      rw [hp, sub_self, zero_mul] at this
      exact this.false
    · rw [h₁, point_one] at hp
      have := k.2
      rw [hp, sub_self, mul_zero] at this
      exact this.false
  rcases a with v | c
  · rw [Shape.eventNode, Sum.elim_inl, ← S.node_segmentAt v true, ← point_one] at e'
    obtain ⟨-, h₁⟩ | ⟨b, b', hb, -⟩ :=
      hL.embedded k.1 _ _ h01 _ (right_mem_Icc.2 zero_le_one) e'
    · exact hmem.2.ne h₁
    · rcases b with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
        linarith [hmem.1, hmem.2]
  · exact hL.ne_coupon k.1 c _ hmem e'

/-- Two segments at one place at the height of an event, one of them passing it, are one. -/
theorem IsAdmissible.eq_of_crossing {a : S.EventNode} (k k' : L.Crossing (L.height a))
    (e : (L.levelPoint k.1 (L.height a) (L.height a)).1 =
      (L.levelPoint k'.1 (L.height a) (L.height a)).1) : k = k' := by
  obtain h | ⟨b, b', -, hb⟩ :=
    hL.eq_or_node_eq (L.reaches_of_crossing k) (L.reaches_of_crossing k') e
  · exact Subtype.ext h
  · have hd := (L.reaches_of_crossing k).2
    have := (L.crossing_iff hd).1 k.2
    rcases L.nodes_cases k.1 hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> cases b <;>
      simp only [h₀, h₁] at hb <;> linarith [this.1, this.2]

/-- The legs may be cut at every distance at which they stay nearer to the event than the other
segments. -/
theorem IsAdmissible.isCutSize {a : S.EventNode} {p q δ : ℝ} (hS : L.IsSlab a p q) (hδ : 0 < δ)
    (hb : δ < L.height a - p) (ha : δ < q - L.height a)
    (h : ∀ (k : L.Crossing (L.height a)) (k' : Fin S.numSegments),
      (∃ b, S.node k' b = Shape.eventNode a) → δ * (5 * (‖slope (L.dir k')‖ + ‖slope (L.dir k.1)‖))
          <
        ‖(L.levelPoint k.1 (L.height a) (L.height a)).1 -
          planeCoords (L.pos (Shape.eventNode a))‖) :
    L.IsCutSize a (L.eventAt a) p q δ := by
  set c := planeCoords (L.pos (Shape.eventNode a)) with hc
  have hsa := hS.isSloped hL
  have eb := L.exists_end_below a
  have ea := L.exists_end_above a
  have hpq : ∀ {s}, s ∈ Icc p (L.height a) → s ∈ Icc p q := fun hm =>
    ⟨hm.1, hm.2.trans hS.height_lt.le⟩
  have hqp : ∀ {s}, s ∈ Icc (L.height a) q → s ∈ Icc p q := fun hm =>
    ⟨hS.lt_height.le.trans hm.1, hm.2⟩
  have hfree : ∀ {s}, s ∈ Icc p q → s ≠ L.height a → ∀ b, L.height b ≠ s :=
    fun hm hne => hS.height_ne hm hne
  have far : ∀ (k : L.Crossing (L.height a)) (k' : Fin S.numSegments),
      (∃ b, S.node k' b = Shape.eventNode a) → ∀ s h' : ℝ, |s - L.height a| ≤ δ →
        4 * ‖δ • slope (L.dir k')‖ < ‖(L.levelPoint k.1 s h').1 - c‖ := fun k k' hk' s h' hm => by
    have e : (L.levelPoint k.1 s h').1 - c = ((L.levelPoint k.1 (L.height a) (L.height a)).1 - c) +
        (s - L.height a) • slope (L.dir k.1) := by
      rw [← L.levelPoint_fst_sub k.1 s (L.height a) h' (L.height a)]
      abel
    have hn := norm_sub_le ((L.levelPoint k.1 s h').1 - c) ((s - L.height a) • slope (L.dir k.1))
    rw [e, add_sub_cancel_right, ← e] at hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    rw [norm_smul, Real.norm_eq_abs] at hn
    have := h k k' hk'
    have h₁ := mul_le_mul_of_nonneg_right hm (norm_nonneg (slope (L.dir k.1)))
    nlinarith [mul_nonneg hδ.le (norm_nonneg (slope (L.dir k'))),
      mul_nonneg hδ.le (norm_nonneg (slope (L.dir k.1)))]
  have hcb := fun j => hsa.clusterAt_below_fst δ j
  have hca := fun j => hsa.clusterAt_above_fst δ j
  simp only [Cluster.below, Cluster.above, clusterAt, ← hc] at hcb hca
  have nb : ∀ (k : L.Crossing (L.height a)) j, k.1 ≠ (L.eventAt a).below j := fun k j e => by
    have := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
    rw [e, (hL.mem_below_iff hsa _).1 ⟨j, rfl⟩, ← L.height_eq] at this
    exact this.2.false
  have na : ∀ (k : L.Crossing (L.height a)) j, k.1 ≠ (L.eventAt a).above j := fun k j e => by
    have := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
    rw [e, (hL.mem_above_iff hsa _).1 ⟨j, rfl⟩, ← L.height_eq] at this
    exact this.1.false
  have others : ∀ s ∈ Icc p q, ∀ k k' : L.Crossing (L.height a),
      (L.levelPoint k.1 s s).1 = (L.levelPoint k'.1 s s).1 → k = k' := fun s hm k k' e => by
    rcases eq_or_ne s (L.height a) with rfl | hne
    · exact hL.eq_of_crossing k k' e
    · exact Subtype.ext (hL.levelPoint_injective (hS.reaches_crossing k hm)
        (hS.reaches_crossing k' hm) (hfree hm hne) e)
  refine ⟨hδ, hb, ha, ⟨⟨fun k k' e => hL.eq_of_crossing k k' e, fun k =>
    hL.levelPoint_snd_ne_zero (L.reaches_of_crossing k) _⟩,
      fun k => hL.levelPoint_ne_centre a k _, fun k j => ?_, fun k j => ?_,
      hL.isShaped_clusterAt hsa hδ⟩, fun s hm => ⟨?_, ?_⟩, fun s hm => ⟨?_, ?_⟩⟩
  · change 4 * ‖_‖ < ‖(L.levelPoint k.1 (L.height a) (L.height a)).1 - c‖
    simp only [Cluster.below, clusterAt, ← hc, hcb, neg_smul, norm_neg]
    exact far k _ (eb j) _ _ (by simp [hδ.le])
  · change 4 * ‖_‖ < ‖(L.levelPoint k.1 (L.height a) (L.height a)).1 - c‖
    simp only [Cluster.above, clusterAt, ← hc, hca]
    exact far k _ (ea j) _ _ (by simp [hδ.le])
  · set u := min s (L.height a - δ) with hu
    have hu₁ : u ∈ Icc p (L.height a) := ⟨le_min hm.1 (by linarith), (min_le_left _ _).trans hm.2⟩
    have hu₂ : ∀ b, L.height b ≠ u := hfree (hpq hu₁)
      (((min_le_right _ _).trans_lt (by linarith)).ne)
    have mixed : ∀ (k : L.Crossing (L.height a)) j,
        (L.levelPoint k.1 s s).1 ≠ (L.levelPoint ((L.eventAt a).below j) u s).1 := by
      intro k j e
      rcases le_total s (L.height a - δ) with hle | hle
      · rw [hu, min_eq_left hle] at e hu₂
        exact nb k j (hL.levelPoint_injective (hS.reaches_crossing k (hpq hm))
          (hS.reaches_below hL j hm) hu₂ e)
      · have hfar := far k ((L.eventAt a).below j) (eb j) s s
          (abs_le.2 ⟨by linarith, by linarith [hm.2]⟩)
        have e' : (L.levelPoint ((L.eventAt a).below j) u s).1 - c =
            (-δ) • slope (L.dir ((L.eventAt a).below j)) := by
          rw [← hcb j, hu, min_eq_right hle]
          rfl
        rw [e, e', neg_smul, norm_neg] at hfar
        linarith [norm_nonneg (δ • slope (L.dir ((L.eventAt a).below j)))]
    rintro (k | i) (k' | j) e <;> simp only [belowPath, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (others s (hpq hm) k k' e)
    · exact absurd e (mixed k j)
    · exact absurd e.symm (mixed k' i)
    · exact congrArg Sum.inr (hL.below_injective a (hL.levelPoint_injective
        (hS.reaches_below hL i hu₁) (hS.reaches_below hL j hu₁) hu₂ e))
  · rintro (k | j)
    exacts [hL.levelPoint_snd_ne_zero (hS.reaches_crossing k (hpq hm)) _,
      hL.levelPoint_snd_ne_zero (hS.reaches_below hL j hm) _]
  · set u := max s (L.height a + δ) with hu
    have hu₁ : u ∈ Icc (L.height a) q := ⟨hm.1.trans (le_max_left _ _), max_le hm.2 (by linarith)⟩
    have hu₂ : ∀ b, L.height b ≠ u := hfree (hqp hu₁)
      (((lt_of_lt_of_le (by linarith) (le_max_right _ _))).ne')
    have mixed : ∀ (k : L.Crossing (L.height a)) j,
        (L.levelPoint k.1 s s).1 ≠ (L.levelPoint ((L.eventAt a).above j) u s).1 := by
      intro k j e
      rcases le_total (L.height a + δ) s with hle | hle
      · rw [hu, max_eq_left hle] at e hu₂
        exact na k j (hL.levelPoint_injective (hS.reaches_crossing k (hqp hm))
          (hS.reaches_above hL j hm) hu₂ e)
      · have hfar := far k ((L.eventAt a).above j) (ea j) s s
          (abs_le.2 ⟨by linarith [hm.1], by linarith⟩)
        have e' : (L.levelPoint ((L.eventAt a).above j) u s).1 - c =
            δ • slope (L.dir ((L.eventAt a).above j)) := by
          rw [← hca j, hu, max_eq_right hle]
          rfl
        rw [e, e'] at hfar
        linarith [norm_nonneg (δ • slope (L.dir ((L.eventAt a).above j)))]
    rintro (k | i) (k' | j) e <;> simp only [abovePath, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (others s (hqp hm) k k' e)
    · exact absurd e (mixed k j)
    · exact absurd e.symm (mixed k' i)
    · exact congrArg Sum.inr (hL.above_injective a (hL.levelPoint_injective
        (hS.reaches_above hL i hu₁) (hS.reaches_above hL j hu₁) hu₂ e))
  · rintro (k | j)
    exacts [hL.levelPoint_snd_ne_zero (hS.reaches_crossing k (hqp hm)) _,
      hL.levelPoint_snd_ne_zero (hS.reaches_above hL j hm) _]

end Admissible

section Family

variable {L : ℝ → Layout S} (hF : IsFamily L) {a : S.EventNode}
  {p q : ℝ → ℝ} (hS : ∀ t, (L t).IsSlab a (p t) (q t))
include hF hS

/-- The segments that pass the height of the event of a family of slabs stay. -/
theorem IsFamily.crossing_iff_zero (k : Fin S.numSegments) (t : ℝ) :
    ((L t).pos (S.node k false) 1 - (L t).height a) *
        ((L t).pos (S.node k true) 1 - (L t).height a) < 0 ↔
      ((L 0).pos (S.node k false) 1 - (L 0).height a) *
        ((L 0).pos (S.node k true) 1 - (L 0).height a) < 0 := by
  have key : ∀ (n : S.Node) (x y : ℝ), (L x).pos n 1 < (L x).height a →
      (L y).pos n 1 < (L y).height a := by
    intro n x y h
    have hn : n ≠ Shape.eventNode a := fun e => by
      rw [e, ← height_eq] at h
      exact h.false
    by_contra! hy
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (a := x) (b := y)
      (((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_pos n)).sub
        (hF.continuous_height a)).continuousOn
      (Icc_subset_uIcc ⟨(sub_neg.2 h).le, sub_nonneg.2 hy⟩ : (0 : ℝ) ∈ _)
    rw [Pi.sub_apply, Function.comp_apply, sub_eq_zero] at hz
    rcases (hS z).node_outside hn with h' | h' <;>
      linarith [(hS z).lt_height, (hS z).height_lt]
  have key' : ∀ (n : S.Node) (x y : ℝ), (L x).height a < (L x).pos n 1 →
      (L y).height a < (L y).pos n 1 := by
    intro n x y h
    have hn : n ≠ Shape.eventNode a := fun e => by
      rw [e, ← height_eq] at h
      exact h.false
    by_contra! hy
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (a := y) (b := x)
      (((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_pos n)).sub
        (hF.continuous_height a)).continuousOn
      (Icc_subset_uIcc ⟨sub_nonpos.2 hy, (sub_pos.2 h).le⟩ : (0 : ℝ) ∈ _)
    rw [Pi.sub_apply, Function.comp_apply, sub_eq_zero] at hz
    rcases (hS z).node_outside hn with h' | h' <;>
      linarith [(hS z).lt_height, (hS z).height_lt]
  simp only [mul_neg_iff, sub_pos, sub_neg]
  exact ⟨fun h => h.imp (fun h => ⟨key' _ t 0 h.1, key _ t 0 h.2⟩)
      fun h => ⟨key _ t 0 h.1, key' _ t 0 h.2⟩,
    fun h => h.imp (fun h => ⟨key' _ 0 t h.1, key _ 0 t h.2⟩)
      fun h => ⟨key _ 0 t h.1, key' _ 0 t h.2⟩⟩

/-- A family of slabs has one slab size for the times in the unit interval. -/
theorem IsFamily.exists_isSlabSize (hL : ∀ t, (L t).IsAdmissible) (hp : Continuous p)
    (hq : Continuous q) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (L t).IsSlabSize a ((L t).eventAt a) (p t) (q t) δ := by
  have small : ∀ {A D : ℝ → ℝ}, Continuous A → Continuous D → (∀ t, 0 < D t) →
      ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, δ * A t < D t := fun hA hD h =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      ((isOpen_lt (continuous_fst.mul (hA.comp continuous_snd))
        (hD.comp continuous_snd)).mem_nhds (by simpa using h t) : _ ∈ 𝓝 ((0 : ℝ), t))
  have hh := hF.continuous_height a
  have hk : ∀ (k : (L 0).Crossing ((L 0).height a))
      (k' : {k' : Fin S.numSegments // ∃ b, S.node k' b = Shape.eventNode a}),
      ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        δ * (5 * (‖slope ((L t).dir k'.1)‖ + ‖slope ((L t).dir k.1)‖)) <
          ‖((L t).levelPoint k.1 ((L t).height a) ((L t).height a)).1 -
            planeCoords ((L t).pos (Shape.eventNode a))‖ := fun k k' => by
    have hc : ∀ t, (L t).dir k.1 1 ≠ 0 := fun t =>
      ((L t).reaches_of_crossing ⟨k.1, (hF.crossing_iff_zero hS k.1 t).2 k.2⟩).2
    have hc' : ∀ t, (L t).dir k'.1 1 ≠ 0 := fun t =>
      k'.2.elim fun b hb => (hS t).isSloped (hL t) _ b hb
    exact small (continuous_const.mul ((hF.continuous_slope hc').norm.add
        (hF.continuous_slope hc).norm))
      (((hF.continuous_levelPoint hc continuous_id hh hh).fst.sub
        (continuous_planeCoords.comp (hF.continuous_pos _))).norm)
      fun t => norm_pos_iff.2 (sub_ne_zero.2 ((hL t).levelPoint_ne_centre a
        ⟨k.1, (hF.crossing_iff_zero hS k.1 t).2 k.2⟩ _))
  have hgap₁ := small continuous_const (hh.sub hp) (A := fun _ => 1)
    fun t => sub_pos.2 (hS t).lt_height
  have hgap₂ := small continuous_const (hq.sub hh) (A := fun _ => 1)
    fun t => sub_pos.2 (hS t).height_lt
  have hall := hgap₁.and (hgap₂.and
    (eventually_all.2 fun k => eventually_all.2 fun k' => hk k k'))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r / 2, by positivity, fun t ht => ⟨by positivity, fun δ hδ => ?_⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := hr' (y := δ)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; linarith [hδ.2])
  exact (hL t).isCutSize (hS t) hδ.1 (by simpa using h₁ t ht) (by simpa using h₂ t ht)
    fun k k' hk' => h₃ ⟨k.1, (hF.crossing_iff_zero hS k.1 t).1 k.2⟩ ⟨k', hk'⟩ t ht

end Family

/-- A slab has a slab size. -/
theorem IsAdmissible.exists_isSlabSize {L : Layout S} (hL : L.IsAdmissible)
    {a : S.EventNode} {p q : ℝ} (hS : L.IsSlab a p q) :
    ∃ δ, L.IsSlabSize a (L.eventAt a) p q δ := by
  obtain ⟨δ, -, h⟩ := (isFamily_const L).exists_isSlabSize (fun _ => hS)
    (fun _ => hL) continuous_const continuous_const
  exact ⟨δ, h 0 ⟨le_rfl, zero_le_one⟩⟩

end Layout

end Canon.Skein.RibbonLevel

end
