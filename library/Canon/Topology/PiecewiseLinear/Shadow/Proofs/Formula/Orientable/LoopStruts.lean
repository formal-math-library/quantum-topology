/-
The segments of a diagram cut along the arcs of its graph.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopSpace
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramShear
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Flows

/-!
# Directed subsegments of a diagram

The segments of a diagram whose graph is cut into directed arcs are cut into directed subsegments,
each in one arc along which it increases and on which the height does not change its sign.

* `HandleCalculus.Shadow.IsStrutFamily`: such subsegments.
* `HandleCalculus.Shadow.IsLoopDiagram.exists_struts`: they exist.
* `HandleCalculus.Shadow.IsStrutFamily.start_iff`: where exactly two meet, one starts.
-/

noncomputable section

open Set Filter Topology
open Canon (IsPiecewiseAffineOn)

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {c : Fin 7 → ℝ × ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}
  {g : ℝ × ℝ → ℝ} {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))}

/-- The point of space over a lifted point determines it. -/
theorem graphPoint_injective (g : ℝ × ℝ → ℝ) : Function.Injective (graphPoint g) := by
  intro p q e
  have h0 : p.1.1 = q.1.1 := congrFun e 0
  have h1 : p.1.2 = q.1.2 := congrFun e 1
  have h2 : p.2 + g p.1 = q.2 + g q.1 := congrFun e 2
  have hpq : p.1 = q.1 := Prod.ext h0 h1
  rw [hpq] at h2
  exact Prod.ext hpq (add_right_cancel h2)

/-- The point of space over a lifted point depends continuously on it. -/
theorem continuous_graphPoint (hg : Continuous g) : Continuous (graphPoint g) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [graphPoint] <;> fun_prop

/-- The graph of a diagram of high segments. -/
theorem IsLoopDiagram.mem_highGraph_iff (h : IsLoopDiagram σ ρ c S) {z : Fin 3 → ℝ} :
    z ∈ highGraph S g ↔ ∃ e ∈ S, ∃ p ∈ liftedEdge e, graphPoint g p = z := by
  constructor
  · rintro ⟨e, he, -, hp⟩
    refine ⟨e, he, _, hp, ?_⟩
    ext i
    fin_cases i <;> simp [graphPoint]
  · rintro ⟨e, he, p, hp, rfl⟩
    refine ⟨e, he, h.high e he, ?_⟩
    simpa [graphPoint] using hp

/-- The segments of a diagram cut into directed subsegments along the arcs of its graph. -/
structure IsStrutFamily (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (g : ℝ × ℝ → ℝ)
    (𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)))
    (W : Finset (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ))) : Prop where
  /-- A subsegment is not vertical. -/
  fst_ne : ∀ w ∈ W, w.1.1 ≠ w.2.1
  /-- The height does not change its sign. -/
  heights : ∀ w ∈ W, 0 ≤ w.1.2 * w.2.2 ∧ (w.1.2 ≠ 0 ∨ w.2.2 ≠ 0)
  /-- A subsegment lies in a segment. -/
  edge : ∀ w ∈ W, ∃ e ∈ S, segment ℝ w.1 w.2 ⊆ liftedEdge e
  /-- The subsegments fill the segments. -/
  cover : ∀ e ∈ S, ∀ p ∈ liftedEdge e, ∃ w ∈ W, p ∈ segment ℝ w.1 w.2
  /-- Two projections meet in ends, over which the heights are equal or of opposite signs. -/
  meet : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ p ∈ segment ℝ w.1 w.2, ∀ p' ∈ segment ℝ w'.1 w'.2,
    p.1 = p'.1 → (p = w.1 ∨ p = w.2) ∧ (p = p' ∨ p.2 * p'.2 < 0)
  /-- A subsegment lies in one arc. -/
  arc : ∀ w ∈ W, ∃ a ∈ 𝒜, ∀ p ∈ segment ℝ w.1 w.2, graphPoint g p ∈ a.1
  /-- Along it all parameters increase. -/
  increase : ∀ w ∈ W, ∀ a ∈ 𝒜, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
    graphPoint g (w.1 + s • (w.2 - w.1)) ∈ a.1 → graphPoint g (w.1 + t • (w.2 - w.1)) ∈ a.1 →
      a.2 (graphPoint g (w.1 + s • (w.2 - w.1))) < a.2 (graphPoint g (w.1 + t • (w.2 - w.1)))

/-- Two consecutive members of a finite set of numbers surround each number between its least
and its greatest. -/
theorem exists_consecutive {F : Finset ℝ} {a b t : ℝ} (ha : a ∈ F) (hb : b ∈ F) (hab : a < b)
    (ht : t ∈ Icc a b) : ∃ u ∈ F, ∃ v ∈ F, u < v ∧ t ∈ Icc u v ∧ ∀ x ∈ F, x ∉ Ioo u v := by
  classical
  rcases ht.2.eq_or_lt with rfl | htb
  · have hne : (F.filter (· < t)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩⟩
    obtain ⟨hu, hut⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    exact ⟨_, hu, t, hb, hut, ⟨hut.le, le_rfl⟩, fun x hx hx' =>
      (Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, hx'.2⟩)).not_gt hx'.1⟩
  · have h1 : (F.filter (· ≤ t)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, ht.1⟩⟩
    have h2 : (F.filter (t < ·)).Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, htb⟩⟩
    obtain ⟨hu, hut⟩ := Finset.mem_filter.1 (Finset.max'_mem _ h1)
    obtain ⟨hv, htv⟩ := Finset.mem_filter.1 (Finset.min'_mem _ h2)
    refine ⟨_, hu, _, hv, hut.trans_lt htv, ⟨hut, htv.le⟩, fun x hx hx' => ?_⟩
    rcases le_or_gt x t with hxt | hxt
    · exact (Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, hxt⟩)).not_gt hx'.1
    · exact (Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, hxt⟩)).not_gt hx'.2

/-- An interval free of ends of arcs lies in one arc. -/
theorem exists_arc_of_Icc {X : Type*} [TopologicalSpace X] [T2Space X] {Γ R : Set X} {p : X → ℝ}
    {𝒜 : Finset (Set X × (X → ℝ))} (h : IsFlow Γ R p 𝒜) {γ : ℝ → X} {u v : ℝ} (huv : u < v)
    (hγ : ContinuousOn γ (Icc u v)) (hΓ : ∀ t ∈ Icc u v, γ t ∈ Γ)
    (hfree : ∀ t ∈ Ioo u v, ∀ a ∈ 𝒜, γ t ∈ a.1 → a.2 (γ t) ≠ 0 ∧ a.2 (γ t) ≠ 1) :
    ∃ a ∈ 𝒜, ∀ t ∈ Icc u v, γ t ∈ a.1 := by
  classical
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 huv
  obtain ⟨a, ha, hta⟩ := h.exists_mem (hΓ t₀ (Ioo_subset_Icc_self ht₀))
  refine ⟨a, ha, ?_⟩
  have hcl : ∀ b ∈ 𝒜, IsClosed (Icc u v ∩ γ ⁻¹' b.1) := fun b hb =>
    hγ.preimage_isClosed_of_isClosed isClosed_Icc (h.compact b hb).isClosed
  have hsub : Ioo u v ⊆ Icc u v ∩ γ ⁻¹' a.1 := by
    by_contra hcon
    obtain ⟨t, ht, hta'⟩ := not_subset.1 hcon
    obtain ⟨b, hb, htb⟩ := h.exists_mem (hΓ t (Ioo_subset_Icc_self ht))
    have hba : b ≠ a := fun e => hta' ⟨Ioo_subset_Icc_self ht, e ▸ htb⟩
    obtain ⟨z, hz, ⟨-, hza⟩, hzo⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo
      _ (⋃ b ∈ 𝒜.erase a, Icc u v ∩ γ ⁻¹' b.1) (hcl a ha)
      ((Finset.finite_toSet _).isClosed_biUnion fun b hb => hcl b (Finset.mem_of_mem_erase hb))
      (fun z hz => by
        obtain ⟨b, hb, hzb⟩ := h.exists_mem (hΓ z (Ioo_subset_Icc_self hz))
        by_cases e : b = a
        · exact Or.inl ⟨Ioo_subset_Icc_self hz, e ▸ hzb⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨b, Finset.mem_erase.2 ⟨e, hb⟩,
            Ioo_subset_Icc_self hz, hzb⟩))
      ⟨t₀, ht₀, Ioo_subset_Icc_self ht₀, hta⟩
      ⟨t, ht, mem_iUnion₂.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, Ioo_subset_Icc_self ht, htb⟩⟩
    obtain ⟨b', hb', -, hzb⟩ := mem_iUnion₂.1 hzo
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.1 hb'
    rcases h.meet a ha b' hb' hne.symm _ hza hzb with e | e
    exacts [(hfree z hz a ha hza).1 e, (hfree z hz a ha hza).2 e]
  intro t ht
  exact ((hcl a ha).closure_subset (closure_mono hsub (by rw [closure_Ioo huv.ne]; exact ht))).2

/-- Subsegments exist. -/
theorem IsLoopDiagram.exists_struts (h : IsLoopDiagram σ ρ c S) (hg : Continuous g)
    (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜) : ∃ W, IsStrutFamily S g 𝒜 W := by
  classical
  let at' : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool → ℝ → (ℝ × ℝ) × ℝ :=
    fun e t => e.1.1 + t • (e.1.2 - e.1.1)
  have hmem : ∀ e t, t ∈ Icc (0 : ℝ) 1 → at' e t ∈ liftedEdge e := fun e t ht =>
    mem_liftedEdge_iff.2 ⟨t, ht, rfl⟩
  have hfst : ∀ e ∈ S, ∀ s t, (at' e s).1 = (at' e t).1 → s = t := fun e he s t est => by
    have hd : e.1.2.1 - e.1.1.1 ≠ 0 := sub_ne_zero.2 (h.diagram.fst_ne e he).symm
    simp only [at', Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_right_inj] at est
    exact smul_left_injective ℝ hd est
  have hatinj : ∀ e ∈ S, Function.Injective (at' e) := fun e he s t est =>
    hfst e he s t (congrArg Prod.fst est)
  have hcont : ∀ e, Continuous fun t => graphPoint g (at' e t) := fun e =>
    (continuous_graphPoint hg).comp (by simp only [at']; fun_prop)
  have hline : ∀ e u v r, at' e u + r • (at' e v - at' e u) = at' e (u + r * (v - u)) :=
    fun e u v r => by simp only [at']; module
  -- the parameters at which to cut
  let bad : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool → Set ℝ := fun e =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 ∨ t = 1 ∨ (at' e t).2 = 0 ∨
      ∃ a ∈ 𝒜, graphPoint g (at' e t) ∈ a.1 ∧
        (a.2 (graphPoint g (at' e t)) = 0 ∨ a.2 (graphPoint g (at' e t)) = 1))}
  have hbad : ∀ e ∈ S, (bad e).Finite := fun e he => by
    have hzero : {t : ℝ | (at' e t).2 = 0}.Subsingleton := fun s hs t ht => by
      simp only [at', mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        at hs ht
      rcases eq_or_ne (e.1.2.2 - e.1.1.2) 0 with h0 | h0
      · exact absurd (by simpa [h0] using hs) (h.diagram.height_ne e he).1
      · exact mul_right_cancel₀ h0 (by linarith)
    have harc : (⋃ a ∈ 𝒜, {x ∈ a.1 | a.2 x = 0 ∨ a.2 x = 1}).Finite :=
      𝒜.finite_toSet.biUnion fun a ha => Set.Finite.of_finite_image
        ((toFinite {(0 : ℝ), 1}).subset (by rintro _ ⟨x, ⟨-, hx⟩, rfl⟩; simpa using hx))
        ((h𝒜.injective a ha).mono (sep_subset _ _))
    refine ((((finite_singleton (0 : ℝ)).union (finite_singleton 1)).union hzero.finite).union
      (harc.preimage ((graphPoint_injective g).comp (hatinj e he)).injOn)).subset ?_
    rintro t ⟨-, h1 | h1 | h1 | ⟨a, ha, h2, h3⟩⟩
    exacts [Or.inl (Or.inl (Or.inl h1)), Or.inl (Or.inl (Or.inr h1)), Or.inl (Or.inr h1),
      Or.inr (mem_iUnion₂.2 ⟨a, ha, h2, h3⟩)]
  let cuts : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool → Finset ℝ := fun e =>
    if he : e ∈ S then ((hbad e he).toFinset ×ˢ (hbad e he).toFinset).image fun q => (q.1 + q.2) / 2
    else ∅
  let consec : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool → Finset (ℝ × ℝ) := fun e =>
    ((cuts e) ×ˢ (cuts e)).filter fun q => q.1 < q.2 ∧ ∀ x ∈ cuts e, x ∉ Ioo q.1 q.2
  have hcuts : ∀ e ∈ S, ∀ t, t ∈ cuts e ↔ ∃ u ∈ bad e, ∃ v ∈ bad e, (u + v) / 2 = t :=
    fun e he t => by simp [cuts, he, and_assoc]
  have hcut01 : ∀ e ∈ S, ∀ t ∈ cuts e, t ∈ Icc (0 : ℝ) 1 := fun e he t ht => by
    obtain ⟨u, hu, v, hv, rfl⟩ := (hcuts e he t).1 ht
    constructor <;> linarith [hu.1.1, hu.1.2, hv.1.1, hv.1.2]
  have hsub : ∀ e ∈ S, ∀ t ∈ bad e, t ∈ cuts e := fun e he t ht =>
    (hcuts e he t).2 ⟨t, ht, t, ht, by ring⟩
  let orient : ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) × (ℝ × ℝ) →
      ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) := fun q =>
    if ∀ a ∈ 𝒜, (∀ t ∈ Icc q.2.1 q.2.2, graphPoint g (at' q.1 t) ∈ a.1) →
        a.2 (graphPoint g (at' q.1 q.2.1)) ≤ a.2 (graphPoint g (at' q.1 q.2.2))
    then (at' q.1 q.2.1, at' q.1 q.2.2) else (at' q.1 q.2.2, at' q.1 q.2.1)
  refine ⟨S.biUnion fun e => (consec e).image fun q => orient (e, q), ?_⟩
  -- a subsegment
  have hw : ∀ w ∈ S.biUnion (fun e => (consec e).image fun q => orient (e, q)), ∃ e ∈ S, ∃ u v,
      u ∈ cuts e ∧ v ∈ cuts e ∧ u < v ∧ (∀ x ∈ cuts e, x ∉ Ioo u v) ∧ w = orient (e, (u, v)) ∧
      segment ℝ w.1 w.2 = at' e '' Icc u v := by
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_image] at hw
    obtain ⟨e, he, ⟨u, v⟩, hq, rfl⟩ := hw
    simp only [consec, Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨e, he, u, v, hq.1.1, hq.1.2, hq.2.1, hq.2.2, rfl, ?_⟩
    have hseg : segment ℝ (at' e u) (at' e v) = at' e '' Icc u v := by
      have : at' e = AffineMap.lineMap e.1.1 e.1.2 := by
        funext t
        rw [AffineMap.lineMap_apply_module']
        exact add_comm _ _
      rw [← segment_eq_Icc hq.2.1.le, this, image_segment]
    by_cases hor : ∀ a ∈ 𝒜, (∀ t ∈ Icc u v, graphPoint g (at' e t) ∈ a.1) →
        a.2 (graphPoint g (at' e u)) ≤ a.2 (graphPoint g (at' e v))
    · simp only [orient, if_pos hor, hseg]
    · simp only [orient, if_neg hor, segment_symm ℝ (at' e v), hseg]
  -- between two consecutive cuts
  have hfree : ∀ e ∈ S, ∀ u v, (∀ x ∈ cuts e, x ∉ Ioo u v) → ∀ t ∈ Ioo u v, t ∉ bad e :=
    fun e he u v hc t ht htb => hc t (hsub e he t htb) ht
  have harc : ∀ e ∈ S, ∀ u v, u ∈ cuts e → v ∈ cuts e → u < v → (∀ x ∈ cuts e, x ∉ Ioo u v) →
      ∃ a ∈ 𝒜, ∀ t ∈ Icc u v, graphPoint g (at' e t) ∈ a.1 := by
    intro e he u v hu hv huv hc
    have hI : ∀ t ∈ Icc u v, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨(hcut01 e he u hu).1.trans ht.1, ht.2.trans (hcut01 e he v hv).2⟩
    refine exists_arc_of_Icc h𝒜 huv (hcont e).continuousOn
      (fun t ht => h.mem_highGraph_iff.2 ⟨e, he, _, hmem e t (hI t ht), rfl⟩)
      fun t ht a ha hta => ?_
    have := hfree e he u v hc t ht
    exact ⟨fun e0 => this ⟨hI t (Ioo_subset_Icc_self ht), Or.inr (Or.inr (Or.inr
        ⟨a, ha, hta, Or.inl e0⟩))⟩,
      fun e1 => this ⟨hI t (Ioo_subset_Icc_self ht), Or.inr (Or.inr (Or.inr
        ⟨a, ha, hta, Or.inr e1⟩))⟩⟩
  refine ⟨fun w hmw => ?_, fun w hmw => ?_, fun w hmw => ?_, fun e he p hp => ?_,
    fun w hmw w' hmw' hne p hp p' hp' hpp => ?_, fun w hmw => ?_,
    fun w hmw a ha s hs t ht hst hsa hta => ?_⟩
  · obtain ⟨e, he, u, v, -, -, huv, -, rfl, -⟩ := hw w hmw
    simp only [orient]
    split
    exacts [fun e0 => huv.ne (hfst e he u v e0), fun e0 => huv.ne' (hfst e he v u e0)]
  · obtain ⟨e, he, u, v, hu, hv, huv, hc, rfl, -⟩ := hw w hmw
    have hu' := hcut01 e he u hu
    have hv' := hcut01 e he v hv
    have e2 : ∀ t, (at' e t).2 = e.1.1.2 + t * (e.1.2.2 - e.1.1.2) := fun t => by
      simp [at']
    have h0 : 0 ≤ (at' e u).2 * (at' e v).2 := by
      by_contra! hlt
      set m := (at' e u).2 with hm
      set n := (at' e v).2 with hn
      have hmn : m - n ≠ 0 := fun e0 => by
        rw [sub_eq_zero.1 e0] at hlt
        nlinarith
      have hr : m / (m - n) ∈ Ioo (0 : ℝ) 1 := by
        rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
        · exact ⟨div_pos_of_neg_of_neg h1 (by linarith),
            (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
      refine hfree e he u v hc (u + m / (m - n) * (v - u)) ⟨by nlinarith [hr.1],
        by nlinarith [hr.2]⟩ ⟨⟨by nlinarith [hr.1, hu'.1], by nlinarith [hr.2, hv'.2]⟩,
        Or.inr (Or.inr (Or.inl ?_))⟩
      have k : (at' e (u + m / (m - n) * (v - u))).2 = m + m / (m - n) * (n - m) := by
        simp only [hm, hn, e2]
        ring
      rw [k]
      field_simp
      ring
    have hnz : (at' e u).2 ≠ 0 ∨ (at' e v).2 ≠ 0 := by
      by_contra! hcon
      rw [e2, e2] at hcon
      have hd : (u - v) * (e.1.2.2 - e.1.1.2) = 0 := by linarith [hcon.1, hcon.2]
      rcases mul_eq_zero.1 hd with hd | hd
      · linarith
      · exact (h.diagram.height_ne e he).1 (by have := hcon.1; rw [hd] at this; linarith)
    simp only [orient]
    split
    exacts [⟨h0, hnz⟩, ⟨by rw [mul_comm]; exact h0, hnz.symm⟩]
  · obtain ⟨e, he, u, v, hu, hv, -, -, -, hseg⟩ := hw w hmw
    refine ⟨e, he, ?_⟩
    rw [hseg, image_subset_iff]
    exact fun t ht => hmem e t ⟨(hcut01 e he u hu).1.trans ht.1, ht.2.trans (hcut01 e he v hv).2⟩
  · obtain ⟨t, ht, rfl⟩ := mem_liftedEdge_iff.1 hp
    obtain ⟨u, hu, v, hv, huv, htuv, hc⟩ := exists_consecutive
      (hsub e he 0 ⟨by simp, Or.inl rfl⟩) (hsub e he 1 ⟨by simp, Or.inr (Or.inl rfl)⟩) one_pos ht
    refine ⟨orient (e, (u, v)), Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv, hc⟩)⟩, ?_⟩
    have hp' : at' e t ∈ segment ℝ (at' e u) (at' e v) := by
      rw [segment_eq_image']
      refine ⟨(t - u) / (v - u), ⟨div_nonneg (by linarith [htuv.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [htuv.2])⟩, ?_⟩
      simp only [hline]
      congr 1
      field_simp [sub_ne_zero.2 huv.ne']
      ring
    simp only [orient]
    split
    exacts [hp', by rw [segment_symm]; exact hp']
  · obtain ⟨e, he, u, v, hu, hv, huv, hc, hwe, hseg⟩ := hw w hmw
    obtain ⟨e', he', u', v', hu', hv', huv', hc', hwe', hseg'⟩ := hw w' hmw'
    rw [hseg] at hp
    rw [hseg'] at hp'
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨t', ht', rfl⟩ := hp'
    have hends : (t = u ∨ t = v) → at' e t = w.1 ∨ at' e t = w.2 := by
      rw [hwe]
      simp only [orient]
      split <;> rintro (rfl | rfl) <;> simp
    by_cases hee : e = e'
    · subst hee
      obtain rfl := hfst e he t t' hpp
      refine ⟨hends ?_, Or.inl rfl⟩
      by_contra! hnot
      have htI : t ∈ Ioo u v := ⟨ht.1.lt_of_ne' hnot.1, ht.2.lt_of_ne hnot.2⟩
      rcases lt_trichotomy u u' with h1 | h1 | h1
      · exact hc u' hu' ⟨h1, ht'.1.trans_lt htI.2⟩
      · subst h1
        rcases lt_trichotomy v v' with h2 | h2 | h2
        · exact hc' v hv ⟨huv, h2⟩
        · subst h2
          exact hne (hwe.trans hwe'.symm)
        · exact hc v' hv' ⟨huv', h2⟩
      · exact hc' u hu ⟨h1, htI.1.trans_le ht'.2⟩
    · have hI : t ∈ Icc (0 : ℝ) 1 :=
        ⟨(hcut01 e he u hu).1.trans ht.1, ht.2.trans (hcut01 e he v hv).2⟩
      have hI' : t' ∈ Icc (0 : ℝ) 1 :=
        ⟨(hcut01 e' he' u' hu').1.trans ht'.1, ht'.2.trans (hcut01 e' he' v' hv').2⟩
      have h1 := h.diagram.mem_ends he he' hee (hmem e t hI) (hmem e' t' hI') hpp
      have h2 := h.diagram.mem_ends he' he (Ne.symm hee) (hmem e' t' hI') (hmem e t hI) hpp.symm
      refine ⟨hends ?_, or_iff_not_imp_left.2 fun hd =>
        (h.diagram.double e he e' he' _ h1 _ h2 hd hpp).1⟩
      have h01 : t = 0 ∨ t = 1 := by
        rcases h1 with h1 | h1
        · exact Or.inl (hatinj e he (h1.trans (by simp [at'])))
        · exact Or.inr (hatinj e he (h1.trans (by simp [at'])))
      rcases h01 with rfl | rfl
      · exact Or.inl (le_antisymm (hcut01 e he u hu).1 ht.1)
      · exact Or.inr (le_antisymm ht.2 (hcut01 e he v hv).2)
  · obtain ⟨e, he, u, v, hu, hv, huv, hc, -, hseg⟩ := hw w hmw
    obtain ⟨a, ha, hua⟩ := harc e he u v hu hv huv hc
    refine ⟨a, ha, fun p hp => ?_⟩
    rw [hseg] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact hua t ht
  obtain ⟨e, he, u, v, hu, hv, huv, hc, rfl, -⟩ := hw w hmw
  obtain ⟨a₀, ha₀, hua⟩ := harc e he u v hu hv huv hc
  set F : ℝ → ℝ := fun r => a₀.2 (graphPoint g (at' e r))
  have hFc : ContinuousOn F (Icc u v) :=
    (h𝒜.continuous a₀ ha₀).comp (hcont e).continuousOn hua
  have hFi : InjOn F (Icc u v) := fun x hx y hy exy =>
    hatinj e he (graphPoint_injective g (h𝒜.injective a₀ ha₀ (hua x hx) (hua y hy) exy))
  -- only the arc of the interval has points of it other than one end
  have honly : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≠ y → graphPoint g (at' e x) ∈ a.1 →
      graphPoint g (at' e y) ∈ a.1 → a = a₀ := by
    intro x hx y hy hxy hxa hya
    by_contra hne
    have hends : ∀ r ∈ Icc u v, graphPoint g (at' e r) ∈ a.1 → r ∈ bad e ∧ (r = u ∨ r = v) := by
      intro r hr hra
      have hb : r ∈ bad e :=
        ⟨⟨(hcut01 e he u hu).1.trans hr.1, hr.2.trans (hcut01 e he v hv).2⟩,
          Or.inr (Or.inr (Or.inr ⟨a₀, ha₀, hua r hr,
            h𝒜.meet a₀ ha₀ a ha (Ne.symm hne) _ (hua r hr) hra⟩))⟩
      refine ⟨hb, ?_⟩
      by_contra! hnot
      exact hfree e he u v hc r ⟨hr.1.lt_of_ne' hnot.1, hr.2.lt_of_ne hnot.2⟩ hb
    obtain ⟨hxb, hx'⟩ := hends x hx hxa
    obtain ⟨hyb, hy'⟩ := hends y hy hya
    refine hc ((x + y) / 2) ((hcuts e he _).2 ⟨x, hxb, y, hyb, rfl⟩) ?_
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> first
      | exact absurd rfl hxy
      | constructor <;> linarith
  have hor : (∀ b ∈ 𝒜, (∀ r ∈ Icc u v, graphPoint g (at' e r) ∈ b.1) →
      b.2 (graphPoint g (at' e u)) ≤ b.2 (graphPoint g (at' e v))) ↔ F u ≤ F v := by
    refine ⟨fun H => H a₀ ha₀ hua, fun H b hb hub => ?_⟩
    have : b = a₀ := by
      by_contra hne
      obtain ⟨r, hr⟩ := nonempty_Ioo.2 huv
      exact hfree e he u v hc r hr ⟨⟨(hcut01 e he u hu).1.trans hr.1.le,
        hr.2.le.trans (hcut01 e he v hv).2⟩, Or.inr (Or.inr (Or.inr ⟨b, hb,
          hub r (Ioo_subset_Icc_self hr), h𝒜.meet b hb a₀ ha₀ hne _
            (hub r (Ioo_subset_Icc_self hr)) (hua r (Ioo_subset_Icc_self hr))⟩))⟩
    exact this ▸ H
  have hr : ∀ r ∈ Icc (0 : ℝ) 1, u + r * (v - u) ∈ Icc u v ∧ v + r * (u - v) ∈ Icc u v :=
    fun r hr => ⟨⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, by nlinarith [hr.2],
      by nlinarith [hr.1]⟩
  by_cases H : F u ≤ F v
  · simp only [orient, if_pos (hor.2 H), hline] at hsa hta ⊢
    rw [honly _ (hr s hs).1 _ (hr t ht).1 (by nlinarith) hsa hta]
    exact hFc.strictMonoOn_of_injOn_Icc huv.le H hFi (hr s hs).1 (hr t ht).1 (by nlinarith)
  · simp only [orient, if_neg (fun H' => H (hor.1 H')), hline] at hsa hta ⊢
    rw [honly _ (hr s hs).2 _ (hr t ht).2 (by nlinarith) hsa hta]
    exact hFc.strictAntiOn_of_injOn_Icc huv.le (le_of_not_ge H) hFi (hr t ht).2 (hr s hs).2
      (by nlinarith)

variable {W : Finset (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ))}
  {w w' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} {p q : (ℝ × ℝ) × ℝ}

/-- The projection of a segment is the segment of the projections. -/
theorem image_fst_segment (a b : (ℝ × ℝ) × ℝ) :
    Prod.fst '' segment ℝ a b = segment ℝ a.1 b.1 :=
  image_segment ℝ (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap a b

/-- An end of a subsegment is on it. -/
theorem mem_segment_of_end {a b : (ℝ × ℝ) × ℝ} (hp : p = a ∨ p = b) : p ∈ segment ℝ a b := by
  rcases hp with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- The projections of two subsegments have at most one common point. -/
theorem IsStrutFamily.eq_of_fst_mem (hW : IsStrutFamily S g 𝒜 W) (hw : w ∈ W) (hw' : w' ∈ W)
    (hne : w ≠ w') (hp : p ∈ segment ℝ w.1 w.2) (hq : q ∈ segment ℝ w.1 w.2)
    (hp' : p.1 ∈ segment ℝ w'.1.1 w'.2.1) (hq' : q.1 ∈ segment ℝ w'.1.1 w'.2.1) : p = q := by
  have hend : ∀ r ∈ segment ℝ w.1 w.2, r.1 ∈ segment ℝ w'.1.1 w'.2.1 → r = w.1 ∨ r = w.2 := by
    intro r hr hr'
    rw [← image_fst_segment] at hr'
    obtain ⟨r', hr', e⟩ := hr'
    exact (hW.meet w hw w' hw' hne r hr r' hr' e.symm).1
  by_contra hpq
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = (1 / 2 : ℝ) • w.1 + (1 / 2 : ℝ) • w.2 := by
    rcases hend p hp hp' with rfl | rfl <;> rcases hend q hq hq' with rfl | rfl
    exacts [absurd rfl hpq, rfl, add_comm _ _, absurd rfl hpq]
  have h12 : w.1.1 - w.2.1 ≠ 0 := sub_ne_zero.2 (hW.fst_ne w hw)
  rcases hend _ ((convex_segment w.1 w.2) hp hq (by norm_num) (by norm_num) (by norm_num :
      (1 / 2 : ℝ) + 1 / 2 = 1)) ((convex_segment w'.1.1 w'.2.1) hp' hq' (by norm_num)
      (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)) with e | e <;>
    rw [hmid] at e <;> have e' := congrArg Prod.fst e <;>
    simp only [Prod.fst_add, Prod.smul_fst] at e'
  · exact h12 (by linear_combination (norm := module) (-2 : ℝ) • e')
  · exact h12 (by linear_combination (norm := module) (2 : ℝ) • e')

variable {a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)}

/-- The parameter of the arc of a subsegment increases from its start to its end, inside the
unit interval. -/
theorem IsStrutFamily.param_lt (hW : IsStrutFamily S g 𝒜 W) (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜)
    (hw : w ∈ W) (ha : a ∈ 𝒜) (hwa : ∀ q ∈ segment ℝ w.1 w.2, graphPoint g q ∈ a.1) :
    a.2 (graphPoint g w.1) < a.2 (graphPoint g w.2) ∧ 0 ≤ a.2 (graphPoint g w.1) ∧
      a.2 (graphPoint g w.2) ≤ 1 := by
  refine ⟨?_, (h𝒜.image_eq a ha ▸ mem_image_of_mem a.2 (hwa _ (left_mem_segment ℝ _ _))).1,
    (h𝒜.image_eq a ha ▸ mem_image_of_mem a.2 (hwa _ (right_mem_segment ℝ _ _))).2⟩
  simpa using hW.increase w hw a ha 0 (by simp) 1 (by simp) one_pos
    (by simpa using hwa _ (left_mem_segment ℝ _ _)) (by simpa using hwa _ (right_mem_segment ℝ _ _))

/-- A value between those at the ends is taken between them. -/
theorem IsStrutFamily.exists_param_eq (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜)
    (hg : Continuous g) (ha : a ∈ 𝒜) (hwa : ∀ q ∈ segment ℝ w.1 w.2, graphPoint g q ∈ a.1) {r : ℝ}
    (hr : r ∈ Ioo (a.2 (graphPoint g w.1)) (a.2 (graphPoint g w.2))) :
    ∃ q ∈ segment ℝ w.1 w.2, q ≠ w.1 ∧ q ≠ w.2 ∧ a.2 (graphPoint g q) = r := by
  obtain ⟨q, hq, hqr⟩ := (convex_segment w.1 w.2).isPreconnected.intermediate_value
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    ((h𝒜.continuous a ha).comp (continuous_graphPoint hg).continuousOn hwa)
    (Ioo_subset_Icc_self hr)
  exact ⟨q, hq, fun e => hr.1.ne (e ▸ hqr), fun e => hr.2.ne' (e ▸ hqr), hqr⟩

/-- A point of a subsegment other than its ends lies in its arc only. -/
theorem IsStrutFamily.arc_unique (hW : IsStrutFamily S g 𝒜 W) (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜)
    (hw : w ∈ W) (ha : a ∈ 𝒜) (hwa : ∀ q ∈ segment ℝ w.1 w.2, graphPoint g q ∈ a.1)
    (hq : q ∈ segment ℝ w.1 w.2) (h1 : q ≠ w.1) (h2 : q ≠ w.2)
    {b : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)} (hb : b ∈ 𝒜) (hqb : graphPoint g q ∈ b.1) :
    b = a := by
  by_contra hne
  obtain ⟨-, r0, r1⟩ := hW.param_lt h𝒜 hw ha hwa
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ w.1 w.2).subset hq
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨ht0.lt_of_ne fun e => h1 (by simp [← e]), ht1.lt_of_ne fun e => h2 (by simp [e])⟩
  have l0 := hW.increase w hw a ha 0 (by simp) t ⟨ht0, ht1⟩ ht.1
    (by simpa using hwa _ (left_mem_segment ℝ _ _)) (hwa _ hq)
  have l1 := hW.increase w hw a ha t ⟨ht0, ht1⟩ 1 (by simp) ht.2 (hwa _ hq)
    (by simpa using hwa _ (right_mem_segment ℝ _ _))
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at l0 l1
  rcases h𝒜.meet a ha b hb (Ne.symm hne) _ (hwa _ hq) hqb with e | e <;> simp only at e <;>
    linarith

/-- A point of an arc is the limit of others of the arc. -/
theorem IsFlow.mem_closure_sdiff {X : Type*} [TopologicalSpace X] [T2Space X] {Γ R : Set X}
    {p : X → ℝ} {𝒜 : Finset (Set X × (X → ℝ))} (h : IsFlow Γ R p 𝒜) {b : Set X × (X → ℝ)}
    (hb : b ∈ 𝒜) {x : X} (hx : x ∈ b.1) : x ∈ closure (b.1 \ {x}) := by
  have hsub : closure (b.1 \ {x}) ⊆ b.1 := closure_minimal sdiff_subset (h.compact b hb).isClosed
  have hclosed := (((h.compact b hb).of_isClosed_subset isClosed_closure hsub).image_of_continuousOn
    ((h.continuous b hb).mono hsub)).isClosed
  have hmem : b.2 x ∈ closure (Icc (0 : ℝ) 1 \ {b.2 x}) := by
    obtain ⟨h0, h1⟩ : b.2 x ∈ Icc (0 : ℝ) 1 := h.image_eq b hb ▸ mem_image_of_mem b.2 hx
    rcases h0.eq_or_lt with e | h0'
    · refine closure_mono (s := Ioo (0 : ℝ) 1) (t := Icc 0 1 \ {b.2 x}) (fun t ht =>
        ⟨Ioo_subset_Icc_self ht, by simpa [← e] using ht.1.ne'⟩) ?_
      rw [closure_Ioo zero_ne_one, ← e]
      simp
    · refine closure_mono (s := Ioo 0 (b.2 x)) (t := Icc 0 1 \ {b.2 x}) (fun t ht =>
        ⟨⟨ht.1.le, ht.2.le.trans h1⟩, by simpa using ht.2.ne⟩) ?_
      rw [closure_Ioo h0'.ne]
      exact right_mem_Icc.2 h0'.le
  have himg : Icc (0 : ℝ) 1 \ {b.2 x} ⊆ b.2 '' closure (b.1 \ {x}) := by
    rintro t ⟨ht, hne⟩
    rw [← h.image_eq b hb] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    exact mem_image_of_mem _ (subset_closure ⟨hy, fun e => hne (congrArg b.2 e)⟩)
  obtain ⟨y, hy, hyx⟩ := hclosed.closure_subset_iff.2 himg hmem
  rwa [h.injective b hb (hsub hy) hx hyx] at hy

/-- Where exactly two subsegments meet, one of them starts iff the other ends. -/
theorem IsStrutFamily.start_iff (hW : IsStrutFamily S g 𝒜 W) (hg : Continuous g)
    (h : IsLoopDiagram σ ρ c S) (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜) (hw : w ∈ W) (hw' : w' ∈ W)
    (hne : w ≠ w') (hp : p = w.1 ∨ p = w.2) (hp' : p = w'.1 ∨ p = w'.2)
    (honly : ∀ v ∈ W, (p = v.1 ∨ p = v.2) → v = w ∨ v = w') : p = w.1 ↔ p = w'.2 := by
  obtain ⟨a, ha, hwa⟩ := hW.arc w hw
  obtain ⟨a', ha', hwa'⟩ := hW.arc w' hw'
  obtain ⟨i1, hl0, hl1⟩ := hW.param_lt h𝒜 hw ha hwa
  obtain ⟨i2, hl0', hl1'⟩ := hW.param_lt h𝒜 hw' ha' hwa'
  have hne1 : w.1 ≠ w.2 := fun e => hW.fst_ne w hw (congrArg Prod.fst e)
  have hne2 : w'.1 ≠ w'.2 := fun e => hW.fst_ne w' hw' (congrArg Prod.fst e)
  by_cases haa : a = a'
  · subst haa
    have hclash : ∀ r, r ∈ Ioo (a.2 (graphPoint g w.1)) (a.2 (graphPoint g w.2)) →
        r ∈ Ioo (a.2 (graphPoint g w'.1)) (a.2 (graphPoint g w'.2)) → False := by
      intro r hr hr'
      obtain ⟨q, hq, hq1, hq2, rfl⟩ := exists_param_eq h𝒜 hg ha hwa hr
      obtain ⟨q', hq', -, -, e⟩ := exists_param_eq h𝒜 hg ha hwa' hr'
      obtain rfl := graphPoint_injective g (h𝒜.injective a ha (hwa' q' hq') (hwa q hq) e)
      exact (hW.meet w hw w' hw' hne q' hq q' hq' rfl).1.elim hq1 hq2
    rcases hp with rfl | rfl <;> rcases hp' with e | e
    · rw [← e] at i2
      obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min i1 i2)
      exact (hclash r ⟨hr1, hr2.trans_le (min_le_left _ _)⟩
        (e ▸ ⟨hr1, hr2.trans_le (min_le_right _ _)⟩)).elim
    · exact iff_of_true rfl e
    · exact iff_of_false hne1.symm fun e' => hne2 (e.symm.trans e')
    · rw [← e] at i2
      obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt i1 i2)
      exact (hclash r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩
        (e ▸ ⟨(le_max_right _ _).trans_lt hr1, hr2⟩)).elim
  have hPa : graphPoint g p ∈ a.1 := hwa p (mem_segment_of_end hp)
  have hPa' : graphPoint g p ∈ a'.1 := hwa' p (mem_segment_of_end hp')
  -- no third arc
  have hsum := h𝒜.flow a ha a' ha' haa _ hPa hPa' fun b hb hPb => by
    classical
    by_contra! hcon
    let far : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) → Set ((ℝ × ℝ) × ℝ) := fun v =>
      if p ∈ segment ℝ v.1 v.2 then {v.1, v.2} \ {p} else segment ℝ v.1 v.2
    have hfar : ∀ v ∈ W, IsCompact (far v) ∧ p ∉ far v := fun v _ => by
      by_cases hpv : p ∈ segment ℝ v.1 v.2
      · simp only [far, if_pos hpv]
        exact ⟨((toFinite _).subset sdiff_subset).isCompact, fun hh => hh.2 rfl⟩
      · simp only [far, if_neg hpv]
        exact ⟨by rw [← convexHull_pair]; exact (toFinite _).isCompact_convexHull (𝕜 := ℝ), hpv⟩
    have hK : IsCompact (graphPoint g '' ⋃ v ∈ W, far v) :=
      ((W.finite_toSet.isCompact_biUnion fun v hv => (hfar v hv).1).image
        (continuous_graphPoint hg))
    obtain ⟨_, hzK, hzb, hzP⟩ := mem_closure_iff.1 (h𝒜.mem_closure_sdiff hb hPb) _
      hK.isClosed.isOpen_compl fun ⟨q, hq, e⟩ => by
        obtain ⟨v, hv, hqv⟩ := mem_iUnion₂.1 hq
        exact (hfar v hv).2 (graphPoint_injective g e ▸ hqv)
    obtain ⟨e, he, q, hq, rfl⟩ := h.mem_highGraph_iff.1 (h𝒜.subset hb hzb)
    obtain ⟨v, hv, hqv⟩ := hW.cover e he q hq
    have hqfar : q ∉ far v := fun hh => hzK (mem_image_of_mem _ (mem_iUnion₂.2 ⟨v, hv, hh⟩))
    have hpv : p ∈ segment ℝ v.1 v.2 := by
      by_contra hpv
      exact hqfar (by simpa only [far, if_neg hpv] using hqv)
    simp only [far, if_pos hpv, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_and, not_not]
      at hqfar
    have hvw : v = w ∨ v = w' := by
      by_contra! hv'
      exact (honly v hv (hW.meet v hv w hw hv'.1 p hpv p (mem_segment_of_end hp) rfl).1).elim
        hv'.1 hv'.2
    have hqp : q ≠ p := fun e' => hzP (by rw [e']; rfl)
    have h1 : q ≠ v.1 := fun e' => hqp (hqfar (Or.inl e'))
    have h2 : q ≠ v.2 := fun e' => hqp (hqfar (Or.inr e'))
    rcases hvw with rfl | rfl
    exacts [hcon.1 (hW.arc_unique h𝒜 hv ha hwa hqv h1 h2 hb hzb),
      hcon.2 (hW.arc_unique h𝒜 hv ha' hwa' hqv h1 h2 hb hzb)]
  have h01 := h𝒜.meet a ha a' ha' haa _ hPa hPa'
  rcases hp with rfl | rfl <;> rcases hp' with e | e
  · rw [← e] at i2 hl0'
    rcases h01 with e' | e' <;> linarith
  · exact iff_of_true rfl e
  · exact iff_of_false hne1.symm fun e' => hne2 (e.symm.trans e')
  · rw [← e] at i2 hl1'
    rcases h01 with e' | e' <;> linarith

end HandleCalculus.Shadow
