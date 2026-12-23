import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Compactness.Compact

/-!
# Regions labelled by the vertices of a tree

A closed set `S` cuts a connected space into regions. Suppose that functions label the regions by
vertices of a tree and the points of `S` by its edges, locally constantly, that near each point of
`S` two connected halves lie off it with the two ends of the edge as labels, and that the points
with one edge form a connected set. Then each edge separates by the labels, and regions with
equal labels are equal: the dual graph of the cut embeds in the tree.

## Main results

* `Canon.IsRegionLabelling.component_eq`
-/

noncomputable section

open Set Filter Topology

namespace Canon

open TreePotential

variable {W V : Type*} [TopologicalSpace W] {T : SimpleGraph V} {S : Set W} {lab : W → V}
  {edge : W → V × V}

/-- A closed set with labels by edges of a tree, its complement with labels by vertices, the ends
of an edge on either side, the points with one edge forming a connected set. -/
structure IsRegionLabelling (T : SimpleGraph V) (S : Set W) (lab : W → V)
    (edge : W → V × V) : Prop where
  isTree : T.IsTree
  isClosed : IsClosed S
  eventually_eq : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, lab y = lab x
  adj : ∀ x ∈ S, T.Adj (edge x).1 (edge x).2
  halves : ∀ x ∈ S, ∃ O ∈ 𝓝 x, ∃ A B : Set W,
    (IsPreconnected A ∧ A ⊆ Sᶜ ∧ x ∈ closure A ∧ ∀ y ∈ A, lab y = (edge x).1) ∧
    (IsPreconnected B ∧ B ⊆ Sᶜ ∧ x ∈ closure B ∧ ∀ y ∈ B, lab y = (edge x).2) ∧
    O ⊆ S ∪ A ∪ B ∧ ∀ y ∈ O ∩ S, edge y = edge x
  isPreconnected_fibre : ∀ x ∈ S,
    IsPreconnected {y ∈ S | s((edge y).1, (edge y).2) = s((edge x).1, (edge x).2)}

namespace IsRegionLabelling

variable (h : IsRegionLabelling T S lab edge)

include h

/-- The points of `S` with edges outside a set form a closed set. -/
theorem isClosed_edgesNotIn (F : Set (Sym2 V)) :
    IsClosed {y ∈ S | s((edge y).1, (edge y).2) ∉ F} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  by_cases hxS : x ∈ S
  · obtain ⟨O, hO, A, B, -, -, -, heq⟩ := h.halves x hxS
    filter_upwards [hO] with y hy hyF
    exact hx ⟨hxS, heq y ⟨hy, hyF.1⟩ ▸ hyF.2⟩
  · filter_upwards [h.isClosed.isOpen_compl.mem_nhds hxS] with y hy hyF using hy hyF.1

/-- Which side of an edge a point is on is locally constant off the points with that edge. -/
theorem exists_side {u v : V} (huv : T.Adj u v) : ∃ side : W → Prop,
    (∀ x ∉ S, (side x ↔ OnSide T u v (lab x))) ∧
      ∀ x, (x ∈ S → s((edge x).1, (edge x).2) ≠ s(u, v)) → ∀ᶠ y in 𝓝 x, (side y ↔ side x) := by
  classical
  refine ⟨fun x => if x ∈ S then OnSide T u v (edge x).1 else OnSide T u v (lab x),
    fun x hx => iff_of_eq (if_neg hx), fun x hne => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨O, hO, A, B, ⟨-, hA, -, hlA⟩, ⟨-, hB, -, hlB⟩, hOs, heq⟩ := h.halves x hx
    filter_upwards [hO] with y hy
    rw [if_pos hx]
    rcases hOs hy with (hyS | hyA) | hyB
    · rw [if_pos hyS, heq y ⟨hy, hyS⟩]
    · rw [if_neg (hA hyA), hlA y hyA]
    · rw [if_neg (hB hyB), hlB y hyB]
      exact ⟨onSide_of_adj h.isTree huv (h.adj x hx).symm (by rw [Sym2.eq_swap]; exact hne hx),
        onSide_of_adj h.isTree huv (h.adj x hx) (hne hx)⟩
  · filter_upwards [h.eventually_eq x hx, h.isClosed.isOpen_compl.mem_nhds hx] with y hy hy'
    rw [if_neg hx, if_neg hy', hy]

/-- Taking one edge away from those cut joins no two regions with equal labels. -/
theorem mem_component_insert [LocallyConnectedSpace W] {F : Set (Sym2 V)} {x₀ : W} (hx₀ : x₀ ∈ S)
    {z z' : W} (hz : z ∉ S) (hz' : z' ∉ S) (heq : lab z = lab z')
    (hzz : z' ∈ connectedComponentIn
      {y ∈ S | s((edge y).1, (edge y).2) ∉ insert s((edge x₀).1, (edge x₀).2) F}ᶜ z) :
    z' ∈ connectedComponentIn {y ∈ S | s((edge y).1, (edge y).2) ∉ F}ᶜ z := by
  obtain ⟨u, v, huv⟩ : ∃ u v, edge x₀ = (u, v) := ⟨_, _, rfl⟩
  have hadj : T.Adj u v := by simpa [huv] using h.adj x₀ hx₀
  set k := {y ∈ S | s((edge y).1, (edge y).2) = s(u, v)} with hk
  set U := {y ∈ S | s((edge y).1, (edge y).2) ∉ insert s((edge x₀).1, (edge x₀).2) F}ᶜ with hU
  set C := connectedComponentIn U z with hC
  have hCo : IsOpen C := (h.isClosed_edgesNotIn _).isOpen_compl.connectedComponentIn
  have hkc : IsClosed k := by
    have := h.isClosed_edgesNotIn {s(u, v)}ᶜ
    simpa only [hk, mem_compl_iff, mem_singleton_iff, not_not] using this
  have hsub : ∀ {w}, w ∉ S → w ∈ U := fun hw hw' => hw hw'.1
  have hCU : C \ k ⊆ {y ∈ S | s((edge y).1, (edge y).2) ∉ F}ᶜ := by
    rintro w ⟨hw, hwk⟩ ⟨hwS, hwF⟩
    refine connectedComponentIn_subset U z hw ⟨hwS, ?_⟩
    simp only [huv, mem_insert_iff, not_or]
    exact ⟨fun e => hwk ⟨hwS, e⟩, hwF⟩
  have hzC : z ∈ C := mem_connectedComponentIn (hsub hz)
  obtain ⟨side, hside, hloc⟩ := h.exists_side hadj
  set Cd := C \ k
  have hCdo : IsOpen Cd := hCo.sdiff hkc
  have hzd : z ∈ Cd := ⟨hzC, fun e => hz e.1⟩
  have hzd' : z' ∈ Cd := ⟨hzz, fun e => hz' e.1⟩
  have hlast : z' ∈ connectedComponentIn Cd z →
      z' ∈ connectedComponentIn {y ∈ S | s((edge y).1, (edge y).2) ∉ F}ᶜ z :=
    fun hm => connectedComponentIn_mono z hCU hm
  -- a component off the edge that is not everything reaches the edge
  have hmeet : ∀ w ∈ Cd, (closure (connectedComponentIn Cd w) ∩ C ∩ k).Nonempty ∨
      C ⊆ connectedComponentIn Cd w := by
    intro w hw
    by_contra! hno
    refine hno.2 (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      hCdo.connectedComponentIn ⟨w, hw.1, mem_connectedComponentIn hw⟩ fun y ⟨hy, hyC⟩ => ?_)
    by_cases hyk : y ∈ k
    · exact absurd (⟨⟨hy, hyC⟩, hyk⟩ : y ∈ closure (connectedComponentIn Cd w) ∩ C ∩ k)
        (fun hm => notMem_empty y (hno.1.subset hm))
    · obtain ⟨q, hq, hqK⟩ := mem_closure_iff_nhds.1 hy _
        ((hCdo.connectedComponentIn (x := y)).mem_nhds (mem_connectedComponentIn ⟨hyC, hyk⟩))
      rw [connectedComponentIn_eq hqK, ← connectedComponentIn_eq hq]
      exact mem_connectedComponentIn ⟨hyC, hyk⟩
  rcases hmeet z hzd with ⟨y₀, ⟨hy₀, hy₀C⟩, hy₀k⟩ | hall
  swap
  · exact hlast (hall hzz)
  rcases hmeet z' hzd' with ⟨y₁, ⟨hy₁, hy₁C⟩, hy₁k⟩ | hall'
  swap
  · exact hlast (connectedComponentIn_eq (hall' hzC) ▸ mem_connectedComponentIn hzd')
  -- all points with this edge lie in the component and have the edge in one orientation
  have hkp : IsPreconnected k := by simpa [hk, huv] using h.isPreconnected_fibre x₀ hx₀
  have hx₀k : x₀ ∈ k := ⟨hx₀, by rw [huv]⟩
  have hkC : k ⊆ C := by
    rw [hC, connectedComponentIn_eq hy₀C]
    refine hkp.subset_connectedComponentIn hy₀k fun y hy hy' => hy'.2 ?_
    rw [hy.2, huv]
    exact mem_insert _ _
  have hedge : ∀ y ∈ k, edge y = (u, v) := fun y hy => by
    classical
    refine decide_eq_true_iff.1 ((hkp.constant (f := fun y => decide (edge y = (u, v)))
      (fun a ha => ?_) hy hx₀k).trans (decide_eq_true huv))
    obtain ⟨O, hO, A, B, -, -, -, he⟩ := h.halves a ha.1
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with b hbk hbO
    exact decide_eq_decide.2 (by rw [he b ⟨hbO, hbk.1⟩])
  -- a half at a point of the edge
  let IsHalf (c : V) (y : W) (H : Set W) : Prop :=
    IsPreconnected H ∧ H ⊆ Sᶜ ∧ y ∈ closure H ∧ ∀ q ∈ H, lab q = c
  have hins : ∀ {c y H}, y ∈ k → IsHalf c y H → H ⊆ Cd := fun {c y H} hy ⟨hH, hHS, hyH, _⟩ => by
    have hHC : H ⊆ C := by
      rw [hC, connectedComponentIn_eq (hkC hy)]
      exact (subset_insert _ _).trans ((hH.subset_closure (subset_insert y H)
        (insert_subset hyH subset_closure)).subset_connectedComponentIn (mem_insert y H)
        (insert_subset (connectedComponentIn_subset U z (hkC hy)) fun q hq => hsub (hHS hq)))
    exact fun q hq => ⟨hHC hq, fun e => hHS hq e.1⟩
  have habsorb : ∀ {w c y H}, y ∈ k → IsHalf c y H →
      (connectedComponentIn Cd w ∩ H).Nonempty → H ⊆ connectedComponentIn Cd w := by
    rintro w c y H hy hH ⟨q, hqK, hqH⟩
    rw [connectedComponentIn_eq hqK]
    exact hH.1.subset_connectedComponentIn hqH (hins hy hH)
  -- near a point of the edge the halves with one label meet
  classical
  have hnear : ∀ c, c = u ∨ c = v → ∀ y ∈ k, ∃ O ∈ 𝓝 y, ∃ H₀, IsHalf c y H₀ ∧
      ∀ y' ∈ interior O, ∀ H, IsHalf c y' H → (H₀ ∩ H).Nonempty := by
    intro c hc y hy
    obtain ⟨O, hO, A, B, hA, hB, hOs, -⟩ := h.halves y hy.1
    rw [hedge y hy] at hA hB
    refine ⟨O, hO, if c = u then A else B, ?_, fun y' hy' H hH => ?_⟩
    · rcases hc with rfl | rfl
      · rw [if_pos rfl]; exact hA
      · rw [if_neg hadj.ne']; exact hB
    obtain ⟨q, hqO, hqH⟩ := mem_closure_iff_nhds.1 hH.2.2.1 O (mem_interior_iff_mem_nhds.1 hy')
    refine ⟨q, ?_, hqH⟩
    have hl := hH.2.2.2 q hqH
    rcases hOs hqO with (hq | hq) | hq
    · exact absurd hq (hH.2.1 hqH)
    · rwa [if_pos (hl.symm.trans (hA.2.2.2 q hq))]
    · rwa [if_neg]
      exact fun e => hadj.ne ((e.symm.trans hl.symm).trans (hB.2.2.2 q hq))
  -- so a component with one such half has one at every point
  have hspread : ∀ c, c = u ∨ c = v → ∀ w, ∀ y ∈ k, ∀ y' ∈ k,
      (∃ H, IsHalf c y H ∧ H ⊆ connectedComponentIn Cd w) →
        ∃ H, IsHalf c y' H ∧ H ⊆ connectedComponentIn Cd w := by
    intro c hc w
    let Q : W → Prop := fun y => ∃ H, IsHalf c y H ∧ H ⊆ connectedComponentIn Cd w
    intro y hy y' hy' hQ
    refine decide_eq_true_iff.1 ((hkp.constant (f := fun a => decide (Q a)) (fun a ha => ?_)
      hy' hy).trans (decide_eq_true hQ))
    refine tendsto_nhds_of_eventually_eq ?_
    obtain ⟨O, hO, H₀, hH₀, hmeet₀⟩ := hnear c hc a ha
    have haO : a ∈ interior O := mem_interior_iff_mem_nhds.2 hO
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds haO)] with b hbk hbO
    have hto : ∀ {a'}, a' ∈ k → a' ∈ interior O → Q a' → H₀ ⊆ connectedComponentIn Cd w :=
      fun {a'} _ ha'O ⟨H, hH, hHK⟩ => by
        obtain ⟨q, hq₀, hqH⟩ := hmeet₀ a' ha'O H hH
        exact habsorb ha hH₀ ⟨q, hHK hqH, hq₀⟩
    refine decide_eq_decide.2 ⟨fun hb => ⟨H₀, hH₀, hto hbk hbO hb⟩, fun hQa => ?_⟩
    obtain ⟨-, -, H₁, hH₁, -⟩ := hnear c hc b hbk
    obtain ⟨q, hq₀, hq₁⟩ := hmeet₀ b hbO H₁ hH₁
    exact ⟨H₁, hH₁, habsorb hbk hH₁ ⟨q, hto ha haO hQa hq₀, hq₁⟩⟩
  have hconst : ∀ w, ∀ q ∈ connectedComponentIn Cd w, ∀ q' ∈ connectedComponentIn Cd w,
      (side q ↔ side q') := fun w q hq q' hq' => by
    classical
    refine decide_eq_decide.1 (isPreconnected_connectedComponentIn.constant
      (f := fun x => decide (side x)) (fun y hy => ?_) hq hq')
    refine ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [hloc y fun hyS e => (connectedComponentIn_subset _ _ hy).2 ⟨hyS, e⟩] with x hx
    exact decide_eq_decide.2 hx
  -- a component reaching the edge has a half of the label of its side
  have hreach : ∀ {w}, w ∈ Cd → w ∉ S → ∀ y ∈ closure (connectedComponentIn Cd w), y ∈ k →
      ∃ H, IsHalf (if side w then u else v) y H ∧
        H ⊆ connectedComponentIn Cd w := by
    intro w hw hwS y hy hyk
    obtain ⟨O, hO, A, B, hA, hB, hOs, he⟩ := h.halves y hyk.1
    rw [hedge y hyk] at hA hB
    obtain ⟨q, hqO, hqK⟩ := mem_closure_iff_nhds.1 hy O hO
    rcases hOs hqO with (hq | hq) | hq
    · exact absurd ⟨hq, by rw [he q ⟨hqO, hq⟩, hedge y hyk]⟩
        (connectedComponentIn_subset _ _ hqK).2
    · have hs : side w := by
        rw [hconst w w (mem_connectedComponentIn hw) q hqK, hside q (hA.2.1 hq), hA.2.2.2 q hq]
        exact onSide_self hadj
      rw [if_pos hs]
      exact ⟨A, hA, habsorb hyk hA ⟨q, hqK, hq⟩⟩
    · have hs : ¬ side w := by
        rw [hconst w w (mem_connectedComponentIn hw) q hqK, hside q (hB.2.1 hq), hB.2.2.2 q hq]
        exact fun hs => not_onSide_symm hs (onSide_self hadj.symm)
      rw [if_neg hs]
      exact ⟨B, hB, habsorb hyk hB ⟨q, hqK, hq⟩⟩
  have hs : side z ↔ side z' := by rw [hside z hz, heq, ← hside z' hz']
  have hc : (if side z then u else v) = u ∨ (if side z then u else v) = v := by
    split_ifs <;> simp
  obtain ⟨H₁, hH₁, hH₁K⟩ :=
    hspread _ hc z y₀ hy₀k y₁ hy₁k (hreach hzd hz y₀ hy₀ hy₀k)
  obtain ⟨H₂, hH₂, hH₂K⟩ := hreach hzd' hz' y₁ hy₁ hy₁k
  rw [if_congr hs.symm rfl rfl] at hH₂
  obtain ⟨O, hO, H₀, hH₀, hmeet₀⟩ := hnear _ hc y₁ hy₁k
  obtain ⟨q₁, hq₁⟩ := hmeet₀ y₁ (mem_interior_iff_mem_nhds.2 hO) H₁ hH₁
  obtain ⟨q₂, hq₂⟩ := hmeet₀ y₁ (mem_interior_iff_mem_nhds.2 hO) H₂ hH₂
  have k₁ := habsorb hy₁k hH₀ ⟨q₁, hH₁K hq₁.2, hq₁.1⟩ hq₁.1
  have k₂ := habsorb hy₁k hH₀ ⟨q₂, hH₂K hq₂.2, hq₂.1⟩ hq₁.1
  refine hlast ?_
  rw [connectedComponentIn_eq k₁, ← connectedComponentIn_eq k₂]
  exact mem_connectedComponentIn hzd'

/-- Regions with equal labels are equal. -/
theorem component_eq [LocallyConnectedSpace W] [PathConnectedSpace W] {z z' : W}
    (hz : z ∉ S) (hz' : z' ∉ S) (heq : lab z = lab z') :
    connectedComponentIn Sᶜ z = connectedComponentIn Sᶜ z' := by
  classical
  obtain ⟨η⟩ := PathConnectedSpace.joined z z'
  -- a path passes finitely many edges
  have hfin : ((fun y => s((edge y).1, (edge y).2)) '' (S ∩ range η)).Finite := by
    refine ((isCompact_range η.continuous).inter_left h.isClosed).induction_on
      (p := fun K => ((fun y => s((edge y).1, (edge y).2)) '' K).Finite) (by simp)
      (fun a b hab hb => hb.subset (image_mono hab))
      (fun a b ha hb => by rw [image_union]; exact ha.union hb) fun x hx => ?_
    obtain ⟨O, hO, A, B, -, -, -, he⟩ := h.halves x hx.1
    refine ⟨O ∩ (S ∩ range η), inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,
      (finite_singleton s((edge x).1, (edge x).2)).subset ?_⟩
    rintro _ ⟨y, ⟨hy, hyS, -⟩, rfl⟩
    simp only [mem_singleton_iff]
    rw [he y ⟨hy, hyS⟩]
  suffices key : ∀ F : Finset (Sym2 V),
      z' ∈ connectedComponentIn {y ∈ S | s((edge y).1, (edge y).2) ∉ (F : Set (Sym2 V))}ᶜ z →
      z' ∈ connectedComponentIn Sᶜ z from by
    refine connectedComponentIn_eq (key hfin.toFinset ?_)
    refine (isPreconnected_range η.continuous).subset_connectedComponentIn ⟨0, η.source⟩
      ?_ ⟨1, η.target⟩
    rintro w hw ⟨hwS, hwF⟩
    exact hwF (hfin.mem_toFinset.2 ⟨w, ⟨hwS, hw⟩, rfl⟩)
  intro F
  induction F using Finset.induction with
  | empty =>
    exact fun hm =>
      connectedComponentIn_mono z (compl_subset_compl.2 fun y (hy : y ∈ S) =>
        show y ∈ S ∧ _ from ⟨hy, by simp⟩) hm
  | @insert e F _ ih =>
    intro hmem
    rw [Finset.coe_insert] at hmem
    by_cases he : ∃ x ∈ S, s((edge x).1, (edge x).2) = e
    · obtain ⟨x, hx, rfl⟩ := he
      exact ih (h.mem_component_insert hx hz hz' heq hmem)
    · push Not at he
      refine ih (connectedComponentIn_mono z (compl_subset_compl.2 ?_) hmem)
      rintro y ⟨hy, hyF⟩
      exact ⟨hy, by simpa using ⟨he y hy, hyF⟩⟩

end IsRegionLabelling

end Canon
