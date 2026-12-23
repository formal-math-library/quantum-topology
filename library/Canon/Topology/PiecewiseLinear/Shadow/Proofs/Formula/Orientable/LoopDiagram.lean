/-
The diagram of a graph with a loop over everything.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopSpace
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.GraphDrawing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Flows

/-!
# Diagrams of looped graphs

A graph of which one arc runs along the loop, the rest lying over the small square, has a diagram
inside the moved loop, and the arc runs along the border with the region on its left.

## Main results

* `HandleCalculus.Shadow.exists_loopDiagram`: the diagram.
-/

noncomputable section

open Set Filter Topology Geometry
open Canon (IsPiecewiseAffineOn)

namespace HandleCalculus.Shadow

/-- A point of a segment of space over the segment between the projections. -/
theorem proj_combo (a b : Fin 3 → ℝ) (t : ℝ) :
    ((((1 - t) • a + t • b) 0, ((1 - t) • a + t • b) 1) : ℝ × ℝ) =
      (1 - t) • (a 0, a 1) + t • (b 0, b 1) := by
  ext <;> simp

/-- A graph in the open cube whose edges are the chain along the loop and edges over the small
square is moved by a homeomorphism of the cube to the sheared graph of a diagram inside a loop;
an arc that runs along the chain grows along the border. -/
theorem exists_loopDiagram {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hT : T.faces.Finite)
    (hdim : ∀ s ∈ T.faces, s.card ≤ 2)
    (hval : ∀ x, {x} ∈ T.faces → 2 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
      {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3)
    (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1)
    (hchain : ∀ k : Fin 6, ({loopVertex k.castSucc, loopVertex k.succ} : Finset _) ∈ T.faces)
    (hrest : ∀ s ∈ T.faces, s.card = 2 →
      (∃ k : Fin 6, s = {loopVertex k.castSucc, loopVertex k.succ}) ∨
        ∀ v ∈ s, |v 0| < 1 / 20 ∧ |v 1| < 1 / 20)
    {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))} (h𝒜 : IsFlow T.space ∅ 0 𝒜)
    {a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)} (ha : a ∈ 𝒜)
    (hmono : ∀ k : Fin 6, segment ℝ (loopVertex k.castSucc) (loopVertex k.succ) ⊆ a.1 ∧
      a.2 (loopVertex k.castSucc) < a.2 (loopVertex k.succ)) :
    ∃ (σ ρ : ℝ) (c : Fin 7 → ℝ × ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
      (g : ℝ × ℝ → ℝ) (H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)),
      σ < 1 ∧ ρ < 1 ∧ IsLoopDiagram σ ρ c S ∧ IsPiecewiseAffineOn g univ ∧ (∀ q, |g q| < 1) ∧
      (∀ e ∈ S, ∀ p ∈ liftedEdge e, |p.2 + g p.1| < 1) ∧
      IsPiecewiseAffineOn H univ ∧ IsPiecewiseAffineOn H.symm univ ∧
      (∀ x, (∃ i, 1 ≤ |x i|) → H x = x) ∧ highGraph S g = H '' T.space ∧
      ∀ k : Fin 6, k ≠ 0 → ∀ e ∈ S,
        segment ℝ e.1.1.1 e.1.2.1 ⊆ segment ℝ (c k.castSucc) (c k.succ) →
        ∀ b ∈ 𝒜, ∀ p ∈ liftedEdge e, ∀ p' ∈ liftedEdge e, graphPoint g p ∈ H '' b.1 →
          graphPoint g p' ∈ H '' b.1 → ∀ t : ℝ, 0 < t →
          p'.1 = p.1 + t • (c k.succ - c k.castSucc) →
          b.2 (H.symm (graphPoint g p)) < b.2 (H.symm (graphPoint g p')) := by
  classical
  -- the neighbourhoods of the projections
  have hev := eventually_isLoopShape
  rw [Filter.Eventually, nhds_pi, Filter.mem_pi] at hev
  obtain ⟨I, -, N, hN, hshape⟩ := hev
  let O : (Fin 3 → ℝ) → Set (ℝ × ℝ) := fun v =>
    {x | (|v 0| < 1 / 20 ∧ |v 1| < 1 / 20 → |x.1| < 1 / 20 ∧ |x.2| < 1 / 20) ∧
      ∀ k, loopVertex k = v → x ∈ N k}
  have hO : ∀ v, O v ∈ 𝓝 (v 0, v 1) := fun v => by
    refine Filter.Eventually.and ?_ (eventually_all.2 fun k => ?_)
    · by_cases h : |v 0| < 1 / 20 ∧ |v 1| < 1 / 20
      · filter_upwards [(continuous_fst.abs.continuousAt (x := (v 0, v 1))).eventually
          (gt_mem_nhds h.1), (continuous_snd.abs.continuousAt (x := (v 0, v 1))).eventually
          (gt_mem_nhds h.2)] with x h1 h2 _ using ⟨h1, h2⟩
      · exact Filter.Eventually.of_forall fun x h' => absurd h' h
    · by_cases h : loopVertex k = v
      · subst h
        filter_upwards [hN k] with x hx _ using hx
      · exact Filter.Eventually.of_forall fun x h' => absurd h' h
  obtain ⟨σ, ρ, S, g, H, hσ, hρ, hS, hg, hg1, hS1, hH, hH', hfix, hgraph, hσρ, hvert, hlin,
      hsub, hpart, hhigh⟩ :=
    exists_diagram_of_graph hT hdim (fun x hx => ⟨one_le_two.trans (hval x hx).1, (hval x hx).2⟩)
      hcube hO
  let π : (Fin 3 → ℝ) → ℝ × ℝ := fun z => (z 0, z 1)
  let c : Fin 7 → ℝ × ℝ := fun k => π (H (loopVertex k))
  have hne : ∀ k : Fin 6, loopVertex k.castSucc ≠ loopVertex k.succ := fun k e =>
    Fin.castSucc_lt_succ.ne (loopVertex_injective e)
  have hmem : ∀ k, {loopVertex k} ∈ T.faces := fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · exact T.down_closed (hchain 5) (Finset.singleton_subset_iff.2 (by simp [Fin.last]))
        (Finset.singleton_nonempty _)
    · exact T.down_closed (hchain k) (Finset.singleton_subset_iff.2 (by simp))
        (Finset.singleton_nonempty _)
  have hc : IsLoopShape c := hshape fun k _ => (hvert _ (hmem k)).1.2 k rfl
  -- points over the segments of the loop
  have hon : ∀ (k : Fin 6), ∀ q ∈ segment ℝ (c k.castSucc) (c k.succ),
      ∃ r ∈ segment ℝ (loopVertex k.castSucc) (loopVertex k.succ), π (H r) = q := by
    intro k q hq
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hq
    obtain rfl : u = 1 - v := by linarith
    exact ⟨_, ⟨1 - v, v, hu, hv, huv, rfl⟩, by
      simp only [π, c, hlin _ _ (hchain k) v ⟨hv, by linarith⟩, proj_combo]⟩
  have hspace : ∀ (k : Fin 6), segment ℝ (loopVertex k.castSucc) (loopVertex k.succ) ⊆ T.space :=
    fun k x hx => T.convexHull_subset_space (hchain k) (by
      rwa [Finset.coe_pair, convexHull_pair])
  have hlift : ∀ r ∈ T.space, ∃ e ∈ S,
      ((π (H r)), H r 2 - g (π (H r))) ∈ liftedEdge e := fun r hr => by
    obtain ⟨e, he, -, hz⟩ := hgraph.symm.subset (mem_image_of_mem H hr)
    exact ⟨e, he, hz⟩
  have hfst : ∀ {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} {p : (ℝ × ℝ) × ℝ},
      p ∈ liftedEdge e → p.1 ∈ segment ℝ e.1.1.1 e.1.2.1 := fun {e p} hp => by
    obtain ⟨t, ht, rfl⟩ := mem_liftedEdge_iff.1 hp
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  -- the edge of the graph under an edge of the diagram
  have hunder : ∀ e ∈ S, ∃ u v, {u, v} ∈ T.faces ∧ u ≠ v ∧
      (∀ p ∈ liftedEdge e, ∃ t ∈ Icc (0 : ℝ) 1,
        graphPoint g p = (1 - t) • H u + t • H v) ∧
      segment ℝ e.1.1.1 e.1.2.1 ⊆ segment ℝ (π (H u)) (π (H v)) := by
    intro e he
    have hall := hhigh (fun v hv h1 => by have := (hval v hv).1; omega) e he
    obtain ⟨u, v, huv, hne, hp⟩ := hpart e he hall
    refine ⟨u, v, huv, hne, hp, (convex_segment _ _).segment_subset ?_ ?_⟩
    · obtain ⟨t, ht, e1⟩ := hp e.1.1 (left_mem_segment ℝ _ _)
      refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
      rw [← proj_combo, ← e1]
      rfl
    · obtain ⟨t, ht, e1⟩ := hp e.1.2 (right_mem_segment ℝ _ _)
      refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
      rw [← proj_combo, ← e1]
      rfl
  have hσ9 : 9 / 10 ≤ σ := by
    refine le_trans (le_of_eq ?_) ((hvert _ (hmem 5)).2 0)
    rw [show loopVertex 5 0 = 4 / 5 from rfl]
    norm_num
  have hpair : ∀ {u v : Fin 3 → ℝ} {k : Fin 6},
      ({u, v} : Finset (Fin 3 → ℝ)) = {loopVertex k.castSucc, loopVertex k.succ} →
      (u = loopVertex k.castSucc ∧ v = loopVertex k.succ) ∨
        (u = loopVertex k.succ ∧ v = loopVertex k.castSucc) := fun h => by
    rwa [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at h
  refine ⟨σ, ρ, c, S, g, H, hσ, hρ, ⟨hS, hc, hσ9, hσ9.trans hσρ.le,
    hhigh (fun v hv h1 => by have := (hval v hv).1; omega), fun e he => ?_, fun k hk q hq => ?_,
    fun q hq hq' => ?_⟩, hg, hg1, hS1, hH, hH', hfix, hgraph,
    fun k hk e he hek b hb p hp p' hp' hpb hpb' t ht hpp => ?_⟩
  · -- along the loop or inside it
    obtain ⟨u, v, huv, hne', -, hsubseg⟩ := hunder e he
    rcases hrest _ huv (Finset.card_pair hne') with ⟨k, hk⟩ | hbox
    · have hseg : segment ℝ (π (H u)) (π (H v)) = segment ℝ (c k.castSucc) (c k.succ) := by
        rcases hpair hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, segment_symm ℝ _ _]
      rw [hseg] at hsubseg
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inr fun x hx => hc.mem_interior_first (hsubseg hx)
      · exact Or.inl ⟨k, hk0, hsubseg⟩
    · refine Or.inr fun x hx => (hc.square_subset ?_).2
      have hball : ∀ w ∈ ({u, v} : Finset (Fin 3 → ℝ)), {w} ∈ T.faces →
          π (H w) ∈ Metric.closedBall (0 : ℝ × ℝ) (1 / 20) := fun w hw hwT => by
        obtain ⟨h1, h2⟩ := (hvert w hwT).1.1 (hbox w hw)
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact max_le h1.le h2.le
      have := (convex_closedBall (0 : ℝ × ℝ) (1 / 20)).segment_subset
        (hball u (by simp) (T.down_closed huv (by simp) (Finset.singleton_nonempty _)))
        (hball v (by simp) (T.down_closed huv (by simp) (Finset.singleton_nonempty _)))
        (hsubseg hx)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs] at this
      exact this
  · -- the border is covered
    obtain ⟨r, hr, rfl⟩ := hon k q hq
    obtain ⟨e, he, hz⟩ := hlift r (hspace k hr)
    exact mem_iUnion₂.2 ⟨e, he, hfst hz⟩
  · -- two strands at the crossing
    obtain ⟨r, hr, rfl⟩ := hon 1 q hq
    obtain ⟨r', hr', hrr⟩ := hon 5 (π (H r)) hq'
    have hne' : r ≠ r' := fun e => by
      subst e
      have := T.inter_subset_convexHull (hchain 1) (hchain 5)
        ⟨by rwa [Finset.coe_pair, convexHull_pair], by rwa [Finset.coe_pair, convexHull_pair]⟩
      rw [show ((({loopVertex (1 : Fin 6).castSucc, loopVertex (1 : Fin 6).succ} :
          Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
          ({loopVertex (5 : Fin 6).castSucc, loopVertex (5 : Fin 6).succ} :
          Finset (Fin 3 → ℝ))) = ∅ from by
        rw [Finset.coe_pair, Finset.coe_pair]
        ext w
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h | h⟩ <;> exact absurd (loopVertex_injective h) (by decide),
        convexHull_empty] at this
      exact this
    have hdirs : ∀ r ∈ T.space, (dirsAt S (π (H r), H r 2 - g (π (H r)))).Nonempty := fun r hr => by
      obtain ⟨e, he, hz⟩ := hlift r hr
      by_cases h : e.1.1 = (π (H r), H r 2 - g (π (H r)))
      · refine ⟨(e.1.2 - _, e.2), e, he, rfl, hz, Or.inr rfl, ?_⟩
        rw [← h, sub_ne_zero]
        exact fun e' => hS.fst_ne e he (congrArg Prod.fst e').symm
      · exact ⟨(e.1.1 - _, e.2), e, he, rfl, hz, Or.inl rfl, sub_ne_zero.2 h⟩
    refine ⟨_, (π (H r'), H r' 2 - g (π (H r'))), fun e => hne' (H.injective ?_), rfl, hrr,
      hdirs r (hspace 1 hr), hdirs r' (hspace 5 hr')⟩
    simp only [Prod.mk.injEq, hrr, sub_left_inj] at e
    ext i
    fin_cases i
    exacts [(congrArg Prod.fst hrr).symm, (congrArg Prod.snd hrr).symm, e.2]
  -- the arc grows along the border
  obtain ⟨u, v, huv, hne', hpuv, hsubseg⟩ := hunder e he
  set v₀ := loopVertex k.castSucc
  set v₁ := loopVertex k.succ
  have heq : ({u, v} : Finset (Fin 3 → ℝ)) = {v₀, v₁} := by
    by_contra hne''
    exact hS.fst_ne e he (hsub u v v₀ v₁ huv (hchain k) hne' (hne k) hne''
      ⟨hsubseg (left_mem_segment ℝ _ _), hek (left_mem_segment ℝ _ _)⟩
      ⟨hsubseg (right_mem_segment ℝ _ _), hek (right_mem_segment ℝ _ _)⟩)
  have hval' : ∀ p ∈ liftedEdge e, ∃ s ∈ Icc (0 : ℝ) 1,
      graphPoint g p = H ((1 - s) • v₀ + s • v₁) ∧
      p.1 = c k.castSucc + s • (c k.succ - c k.castSucc) := by
    intro p hp
    obtain ⟨s, hs, hgp⟩ := hpuv p hp
    obtain ⟨s', hs', hgp'⟩ : ∃ s' ∈ Icc (0 : ℝ) 1,
        graphPoint g p = (1 - s') • H v₀ + s' • H v₁ := by
      rcases hpair heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s, hs, hgp⟩
      · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rw [hgp, sub_sub_cancel,
          add_comm]⟩
    refine ⟨s', hs', hgp'.trans (hlin _ _ (hchain k) s' hs').symm, ?_⟩
    have e1 : π (graphPoint g p) = (1 - s') • c k.castSucc + s' • c k.succ := by
      rw [hgp']
      exact proj_combo _ _ _
    rw [show p.1 = π (graphPoint g p) from rfl, e1]
    module
  obtain ⟨s, hs, e1, e1'⟩ := hval' p hp
  obtain ⟨s', hs', e2, e2'⟩ := hval' p' hp'
  have hcne : c k.succ - c k.castSucc ≠ 0 := fun h0 => hS.fst_ne e he (by
    have hz : segment ℝ (c k.castSucc) (c k.succ) = {c k.castSucc} := by
      rw [sub_eq_zero.1 h0, segment_same]
    rw [hz] at hek
    exact (hek (left_mem_segment ℝ _ _)).trans (hek (right_mem_segment ℝ _ _)).symm)
  have hss : s < s' := by
    have : (s' - s - t) • (c k.succ - c k.castSucc) = 0 := by
      rw [e1', e2'] at hpp
      rw [sub_smul, sub_smul, sub_sub, sub_eq_zero]
      exact add_left_cancel (hpp.trans (add_assoc _ _ _))
    linarith [(smul_eq_zero.1 this).resolve_right hcne]
  set f : ℝ → Fin 3 → ℝ := fun r => (1 - r) • v₀ + r • v₁
  have hfmem : ∀ r ∈ Icc (0 : ℝ) 1, f r ∈ a.1 := fun r hr =>
    (hmono k).1 ⟨1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩
  have hfinj : Function.Injective f := fun x y h => by
    have : (x - y) • (v₁ - v₀) = 0 := by
      have h' : (1 - x) • v₀ + x • v₁ = (1 - y) • v₀ + y • v₁ := h
      linear_combination (norm := module) h'
    linarith [(smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (hne k).symm)]
  have hsm : StrictMonoOn (a.2 ∘ f) (Icc 0 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_
      ((h𝒜.continuous a ha).comp (Continuous.continuousOn (by fun_prop)) hfmem)
      ((h𝒜.injective a ha).comp hfinj.injOn hfmem)
    simpa [f] using (hmono k).2.le
  have hlt : a.2 (f s) < a.2 (f s') := hsm hs hs' hss
  rw [e1] at hpb
  rw [e2] at hpb'
  rw [e1, e2, H.symm_apply_apply, H.symm_apply_apply]
  obtain rfl : b = a := by
    by_contra hba
    have h1 := h𝒜.meet a ha b hb (Ne.symm hba) (f s) (hfmem s hs)
      ((H.injective.mem_set_image).1 hpb)
    have h2 := h𝒜.meet a ha b hb (Ne.symm hba) (f s') (hfmem s' hs')
      ((H.injective.mem_set_image).1 hpb')
    have hpos : 0 < a.2 (f s) := by
      have h0 : 0 ≤ a.2 (loopVertex 0) := by
        have : a.2 (loopVertex 0) ∈ a.2 '' a.1 :=
          mem_image_of_mem _ ((hmono 0).1 (left_mem_segment ℝ _ _))
        rw [h𝒜.image_eq a ha] at this
        exact this.1
      have hchainmono : StrictMono fun j => a.2 (loopVertex j) :=
        Fin.strictMono_iff_lt_succ.2 fun j => (hmono j).2
      have : a.2 (loopVertex 0) < a.2 (loopVertex k.castSucc) :=
        hchainmono (Fin.pos_iff_ne_zero.2 (by simpa using hk))
      have h3 : a.2 v₀ ≤ a.2 (f s) := by
        simpa [f] using hsm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
      linarith
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  exact hlt

end HandleCalculus.Shadow
