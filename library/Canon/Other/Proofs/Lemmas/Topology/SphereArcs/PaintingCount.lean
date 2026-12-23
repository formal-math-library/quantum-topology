import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.Count
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.Painting

/-!
# Euler's formula for painted spheres

In a painting of the sphere each arc joins two different discs, each disc has four or more ends
of arcs and the light part has at most two pieces. Euler's formula leaves no room: there are
exactly two light regions, each disc has exactly four ends, each dark region lies at exactly two
arcs and all is connected.

## Main results

* `Canon.Sphere2.Painting.exists_exact_count`
-/

noncomputable section

open Set Metric Function
open scoped Topology

namespace Canon.Sphere2.Painting

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {V E : Type} (P : Painting V E) [Finite V] [Finite E]

/-- The discs and arcs as an arc system. -/
def graph [Nonempty E] : ArcSystem V E where
  piece v := range (P.disc v)
  arc := P.arc
  first e := P.endDisc e false
  last e := P.endDisc e true
  isClosed_piece := P.isClosed_range_disc
  isPreconnected_piece v := by
    have : PreconnectedSpace (closedBall (0 : E2) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    exact isPreconnected_range (P.disc v).continuous
  piece_nonempty v := ⟨_, mem_range_self ⟨0, by simp⟩⟩
  piece_disjoint := P.disjoint_disc
  isPreconnected_compl := P.isPreconnected_compl_discs
  compl_nonempty := ⟨P.arc (Classical.arbitrary E) (1 / 2), fun h => by
    obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact P.arc_notMem _ v _ (by norm_num) hv⟩
  continuousOn_arc := P.continuousOn_arc
  injOn_arc := P.injOn_arc
  arc_zero e := image_subset_range _ _ (P.arc_end_mem e false)
  arc_one e := image_subset_range _ _ (P.arc_end_mem e true)
  arc_notMem := P.arc_notMem
  arc_ne e e' h t ht s hs := P.arc_ne e e' h t (Ioo_subset_Icc_self ht) s hs

/-- A dark region lies at two arcs or more. -/
theorem two_le_sides [Nonempty E] {R : Set Sphere2} (hR : P.IsRegion R)
    (hd : R ⊆ P.dark \ P.light) : 2 ≤ {e | P.IsSide e R}.encard := by
  classical
  by_contra hlt
  set A := {e | P.IsSide e R}
  have hA : A.encard ≤ 1 := Order.le_of_lt_succ (not_le.1 hlt)
  set Z : Set Sphere2 := (⋃ v, range (P.disc v)) ∪ ⋃ e ∈ A, P.arc e '' Icc 0 1
  have hZ : IsClosed Z := (isClosed_iUnion_of_finite P.isClosed_range_disc).union
    ((Set.toFinite _).isClosed_biUnion fun e _ =>
      (isCompact_Icc.image_of_continuousOn (P.continuousOn_arc e)).isClosed)
  have hZc : IsPreconnected Zᶜ := by
    rcases A.eq_empty_or_nonempty with he | ⟨e, he⟩
    · simpa [Z, he] using P.isPreconnected_compl_discs
    have hAe : A = {e} := eq_singleton_iff_unique_mem.2
      ⟨he, fun x hx => Set.encard_le_one_iff.1 hA x e hx he⟩
    have h : IsChord (⋃ v, range (P.disc v)) (P.arc e) := ⟨isClosed_iUnion_of_finite
        P.isClosed_range_disc, P.continuousOn_arc e, P.injOn_arc e,
      mem_iUnion.2 ⟨_, image_subset_range _ _ (P.arc_end_mem e false)⟩,
      mem_iUnion.2 ⟨_, image_subset_range _ _ (P.arc_end_mem e true)⟩, fun t ht hm => by
        obtain ⟨v, hv⟩ := mem_iUnion.1 hm
        exact P.arc_notMem e v t ht hv⟩
    refine isPreconnected_of_forall_pair fun a ha b hb => ⟨_, connectedComponentIn_subset _ b, ?_,
      mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩
    simp only [Z, hAe, mem_singleton_iff, iUnion_iUnion_eq_left] at ha hb ⊢
    refine h.joined_of_separated (U := range (P.disc (P.endDisc e false)))
      (W := ⋃ w ∈ {w | w ≠ P.endDisc e false}, range (P.disc w)) (P.isClosed_range_disc _)
      ((Set.toFinite _).isClosed_biUnion fun w _ => P.isClosed_range_disc w)
      (disjoint_iUnion₂_right.2 fun w hw => P.disjoint_disc (Ne.symm hw)) ?_
      (image_subset_range _ _ (P.arc_end_mem e false))
      (mem_biUnion (show P.endDisc e true ∈ {w | w ≠ P.endDisc e false} from (P.endDisc_ne e).symm)
        (image_subset_range _ _ (P.arc_end_mem e true)))
      (P.isPreconnected_compl_discs.subset_connectedComponentIn (fun h => hb (Or.inl h))
        subset_rfl fun h => ha (Or.inl h)) (fun h => ha (Or.inr h)) fun h => hb (Or.inr h)
    refine subset_antisymm (iUnion_subset fun w => ?_) (union_subset (subset_iUnion (fun w =>
      range (P.disc w)) _)
      (iUnion₂_subset fun w _ => subset_iUnion (fun w => range (P.disc w)) w))
    by_cases hw : w = P.endDisc e false
    · exact hw ▸ subset_union_left
    · exact (subset_biUnion_of_mem (u := fun w => range (P.disc w))
        (show w ∈ {w | w ≠ P.endDisc e false} from hw)).trans subset_union_right
  have hRZ : R ⊆ Zᶜ := fun z hz hm => hR.subset hz (hm.imp id fun h =>
    let ⟨e, _, h⟩ := mem_iUnion₂.1 h; mem_iUnion.2 ⟨e, h⟩)
  have hall : Zᶜ ⊆ R := by
    obtain ⟨x, hx⟩ := hR.nonempty
    refine hZc.subset_of_closure_inter_subset hR.isOpen ⟨x, hRZ hx, hx⟩ fun z ⟨hzR, hzZ⟩ => ?_
    by_cases hzn : z ∈ P.net
    · rcases hzn with hzn | hzn
      · exact absurd (Or.inl hzn) hzZ
      obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hzn
      have ht' := (P.mem_Ioo_or_mem_rim e ht).resolve_right fun ⟨v, hv⟩ =>
        hzZ (Or.inl (mem_iUnion.2 ⟨v, image_subset_range _ _ hv⟩))
      exact absurd (Or.inr (mem_biUnion (x := e) (P.isSide_of_mem_closure hR ht' hzR)
        (mem_image_of_mem _ ht))) hzZ
    · obtain ⟨y, hy, hyR⟩ := mem_closure_iff.1 hzR _
        P.isClosed_net.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzn)
      exact (P.isRegion_component hzn).eq_of_mem hR hy hyR ▸ mem_connectedComponentIn hzn
  obtain ⟨-, B, -, hB, -, hBl, -⟩ := P.exists_coloured_sides (Classical.arbitrary E)
  obtain ⟨z, hz⟩ := hB.1.nonempty
  have hzZ : z ∈ Zᶜ := fun hm => hB.1.subset hz (hm.imp id fun h =>
    let ⟨e, _, h⟩ := mem_iUnion₂.1 h; mem_iUnion.2 ⟨e, h⟩)
  exact (hd (hall hzZ)).2 (hBl hz).1

include P in
omit [Finite V] [Finite E] in
/-- With discs there are arcs. -/
theorem nonempty_arcs [Nonempty V] : Nonempty E := by
  obtain ⟨p, -⟩ := Set.one_le_encard_iff_nonempty.1
    (le_trans (by norm_num) (P.four_le (Classical.arbitrary V)))
  exact ⟨p.1⟩

/-- **The count.** Each disc has exactly four ends, each dark region lies at exactly two arcs,
there are exactly two light regions, and the discs and arcs are connected. -/
theorem exists_exact_count [Nonempty V] :
    (∀ v, {p : E × Bool | P.endDisc p.1 p.2 = v}.ncard = 4) ∧
    (∀ R, P.IsRegion R → R ⊆ P.dark \ P.light → {e | P.IsSide e R}.ncard = 2) ∧
    {R | P.IsRegion R ∧ R ⊆ P.light \ P.dark}.ncard = 2 ∧
    IsPreconnected P.net ∧
    ∀ R, P.IsRegion R → IsPreconnected Rᶜ ∧ IsPreconnected (frontier R) := by
  classical
  have := P.nonempty_arcs
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  obtain ⟨f, S, hS, hA, hpre, hcard, -⟩ := P.graph.exists_count Finset.univ
  have hcar : P.graph.carrier Finset.univ = P.net := by simp [ArcSystem.carrier, graph, net]
  have hSmem : ∀ R, R ∈ S ↔ P.IsRegion R := fun R => by
    rw [← Finset.mem_coe, hS, ArcSystem.regions, hcar]
    exact Iff.rfl
  set Sd := S.filter fun R => R ⊆ P.dark \ P.light
  set Sl := S.filter fun R => ¬ R ⊆ P.dark \ P.light
  have hl : ∀ {R}, R ∈ Sl → P.IsRegion R ∧ R ⊆ P.light \ P.dark := fun {R} hR => by
    rw [Finset.mem_filter, hSmem] at hR
    exact ⟨hR.1, hR.1.subset_or.resolve_left hR.2⟩
  have hdm : ∀ {R}, R ∈ Sd → P.IsRegion R ∧ R ⊆ P.dark \ P.light := fun {R} hR => by
    rwa [Finset.mem_filter, hSmem] at hR
  -- light regions
  have hl2 : Sl.card ≤ 2 := by
    choose pt hpt using fun R (hR : R ∈ Sl) => (hl hR).1.nonempty
    let s : Set Sphere2 := range fun R : {R // R ∈ Sl} => pt R.1 R.2
    have hcomp : ∀ R (hR : R ∈ Sl),
        connectedComponentIn P.light (pt R hR) ⊆ closure R := fun R hR => by
      obtain ⟨hRr, hRl⟩ := hl hR
      refine isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        (closure R) (⋃ T ∈ Sl.erase R, closure T) isClosed_closure
        ((Sl.erase R).finite_toSet.isClosed_biUnion fun T _ => isClosed_closure) ?_ ?_
        |>.resolve_right ?_
      · intro z hz
        obtain ⟨T, hT, hTl, hzT⟩ :=
          P.exists_mem_closure_of_mem_light (connectedComponentIn_subset _ _ hz)
        by_cases h : T = R
        · exact Or.inl (h ▸ hzT)
        · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨h, Finset.mem_filter.2
            ⟨(hSmem T).2 hT, fun h' => hT.not_dark_and_light h' hTl⟩⟩) hzT)
      · refine eq_empty_of_forall_notMem fun z ⟨_, hzR, hzT⟩ => ?_
        obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1 hzT
        obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hT
        obtain ⟨hTr, hTl⟩ := hl hT
        by_cases hzn : z ∈ P.net
        · exact hne (P.eq_of_mem_closure hTr hRr hzn hzT hzR (Or.inr ⟨hTl, hRl⟩))
        · obtain ⟨y, hy, hyR⟩ := mem_closure_iff.1 hzR _
            P.isClosed_net.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzn)
          obtain ⟨y', hy', hyT⟩ := mem_closure_iff.1 hzT _
            P.isClosed_net.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzn)
          exact hne (((P.isRegion_component hzn).eq_of_mem hTr hy' hyT).symm.trans
            ((P.isRegion_component hzn).eq_of_mem hRr hy hyR))
      · intro hsub
        obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1
          (hsub (mem_connectedComponentIn (hRl (hpt R hR)).1))
        obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hT
        obtain ⟨y, hy, hyT⟩ := mem_closure_iff.1 hzT R hRr.isOpen (hpt R hR)
        exact hne ((hl hT).1.eq_of_mem hRr hyT hy)
    have hinj : Injective fun R : {R // R ∈ Sl} => pt R.1 R.2 := fun R R' h =>
      Subtype.ext ((hl R.2).1.eq_of_mem (hl R'.2).1 (hpt _ R.2) ((show pt R.1 R.2 = pt R'.1 R'.2
        from h) ▸ hpt _ R'.2))
    have hle := P.encard_light_pieces s (by rintro _ ⟨R, rfl⟩; exact ((hl R.2).2 (hpt _ R.2)).1) ?_
    · rw [show s = range fun R : {R // R ∈ Sl} => pt R.1 R.2 from rfl,
        ← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_coe] at hle
      exact_mod_cast hle
    rintro _ ⟨R, rfl⟩ _ ⟨R', rfl⟩ hy
    obtain ⟨y, hyR', hyR⟩ := mem_closure_iff.1 (hcomp _ R.2 hy) _ (hl R'.2).1.isOpen (hpt _ R'.2)
    exact congrArg (fun R : {R // R ∈ Sl} => pt R.1 R.2)
      (Subtype.ext ((hl R.2).1.eq_of_mem (hl R'.2).1 hyR hyR'))
  -- dark regions
  choose dside lside hds hls hdd hll huniq using fun e => P.exists_coloured_sides e
  have hfib : ∀ R ∈ Sd, {e | P.IsSide e R} = {e | dside e = R} := fun R hR => by
    obtain ⟨hRr, hRd⟩ := hdm hR
    ext e
    refine ⟨fun h => ?_, fun (h : dside e = R) => h ▸ hds e⟩
    exact ((huniq e R h).resolve_right fun h' =>
      hRr.not_dark_and_light hRd (h' ▸ hll e)).symm
  have hmaps : Set.MapsTo dside (Finset.univ : Finset E) Sd := fun e _ =>
    Finset.mem_filter.2 ⟨(hSmem _).2 (hds e).1, hdd e⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at hsum
  have hfib2 : ∀ R ∈ Sd, 2 ≤ (Finset.univ.filter fun e => dside e = R).card := fun R hR => by
    have := P.two_le_sides (hdm hR).1 (hdm hR).2
    rw [hfib R hR, Set.encard_eq_coe_toFinset_card, Set.toFinset_ofPred] at this
    exact_mod_cast this
  have hd2 : 2 * Sd.card ≤ Fintype.card E := by
    rw [hsum, mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hfib2
  -- ends
  have hfour : ∀ v, 4 ≤ (Finset.univ.filter fun p : E × Bool => P.endDisc p.1 p.2 = v).card :=
    fun v => by
      have := P.four_le v
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_ofPred] at this
      exact_mod_cast this
  have hends := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (E × Bool)))
    (t := Finset.univ) (f := fun p => P.endDisc p.1 p.2) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hends
  have hV : 4 * Fintype.card V ≤ Fintype.card E * 2 := by
    rw [hends, mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun v _ => hfour v
  have hsplit : Sd.card + Sl.card = S.card := Finset.card_filter_add_card_filter_not _
  have hc : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.2 (Finset.univ_nonempty.image f)
  rw [Finset.card_univ] at hcard
  have hex : (Finset.univ.image f).card = 1 ∧ Fintype.card E * 2 = 4 * Fintype.card V ∧
      2 * Sd.card = Fintype.card E ∧ Sl.card = 2 := by omega
  obtain ⟨hc1, hE, hD, hL⟩ := hex
  have hall : ∀ v w, f v = f w := fun v w => Finset.card_le_one.1 hc1.le _
    (Finset.mem_image_of_mem f (Finset.mem_univ v)) _ (Finset.mem_image_of_mem f (Finset.mem_univ
      w))
  have hpart : P.graph.part f Finset.univ (f (Classical.arbitrary V)) = P.net := by
    simp [ArcSystem.part, graph, net, hall _ (Classical.arbitrary V)]
  refine ⟨fun v => ?_, fun R hR hRd => ?_, ?_, hpart ▸ hpre _, fun R hR => ?_⟩
  · rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    exact ((Finset.sum_eq_sum_iff_of_le fun v _ => hfour v).1 (by
      rw [← hends, hE, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
        v (Finset.mem_univ v)).symm
  · have hRS : R ∈ Sd := Finset.mem_filter.2 ⟨(hSmem R).2 hR, hRd⟩
    rw [hfib R hRS, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    exact ((Finset.sum_eq_sum_iff_of_le hfib2).1 (by
      rw [← hsum, Finset.sum_const, smul_eq_mul, mul_comm, hD]) R hRS).symm
  · have : {R | P.IsRegion R ∧ R ⊆ P.light \ P.dark} = (Sl : Set (Set Sphere2)) := by
      ext R
      refine ⟨fun h => Finset.mem_filter.2 ⟨(hSmem R).2 h.1,
        fun h' => h.1.not_dark_and_light h' h.2⟩, hl⟩
    rw [this, Set.ncard_coe_finset, hL]
  · obtain ⟨x, -, rfl⟩ := hR
    rw [← hcar]
    exact P.graph.isPreconnected_frontier_of_subset (hpre (f (Classical.arbitrary V)))
      (by rw [hpart, hcar]; exact inter_subset_right)

end Canon.Sphere2.Painting
