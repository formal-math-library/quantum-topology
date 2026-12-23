import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ChainStep
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Contraction

/-!
# Straight chains may be contracted

If each chain of a graph lies straight on a segment in a box that the rest of the graph avoids and
its picture has the value of a turn, contracting any set of chains keeps the class in the
string-net space.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology

noncomputable section

namespace Canon.StringNet

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
  {G : ColouredGraph o U B} {R : OpenPartialHomeomorph ℂ S} {δ : ℝ}
  {ι : Type} (D : Chains G ι)

namespace Chains

variable [DecidableEq ι] (T : Finset ι) {x : ι}

/-- A kept edge that is none of the edges of the chain `x` is kept when `x` is contracted too. -/
theorem keptEdge_insert (e : D.KeptEdge T) (h₁ : e.1 ≠ D.mid x) (h₂ : e.1 ≠ D.last x) :
    ∀ y ∈ insert x T, e.1 ≠ D.mid y ∧ e.1 ≠ D.last y := by
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact ⟨h₁, h₂⟩
  · exact e.2 y hy

theorem path_insert_of_ne {e : Fin G.numEdges} (h : e ≠ D.first x) :
    D.path (insert x T) e = D.path T e := by
  rcases D.path_cases T e with ⟨y, hy, rfl⟩ | hne
  · rw [D.path_first T hy, D.path_first _ (Finset.mem_insert_of_mem hy)]
  · rw [D.path_of_ne T hne, D.path_of_ne]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h
    · exact hne y hy

variable {K : Set S}

/-- What occurs outside a set containing the middle edge of `x` occurs after contracting `x`. -/
theorem occursOutside_insert (hx : x ∉ T) (hmid : ∀ t ∈ Icc (0 : ℝ) 1, G.edge (D.mid x) t ∈ K) :
    (D.contractData T).OccursOutside (D.contractData (insert x T)) K := by
  have hfirst : ∀ y ∈ T, D.first x ≠ D.first y := fun y hy h => hx (D.first_injective h ▸ hy)
  have hlast : ∀ y ∈ T, D.last x ≠ D.first y := fun y _ h => D.first_ne_last y x h.symm
  have hkeep : ∀ y ∈ insert x T, D.first x ≠ D.mid y ∧ D.first x ≠ D.last y :=
    fun y _ => ⟨D.first_ne_mid' x y, D.first_ne_last x y⟩
  refine ⟨fun e a ha b hb hab hav => ?_, fun v hv => ?_⟩
  · obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    simp only [edge_arc, colour_arc] at hav ⊢
    by_cases h₁ : e.1 = D.mid x
    · exact absurd (hmid a ha) (by
        have := hav a (left_mem_Icc.2 hab.le)
        rwa [h₁, D.path_of_ne T fun y _ h => D.first_ne_mid' y x h.symm] at this)
    by_cases h₂ : e.1 = D.last x
    · refine ⟨D.arc _ ⟨D.first x, hkeep⟩, fun t => (t + 3) / 4, ?_, fun s _ t _ hst => by
        show (s + 3) / 4 < (t + 3) / 4; linarith, by fun_prop, fun t ht => ?_, fun t ht => ?_⟩
      · rw [colour_arc, h₂, D.colour_eq]
      · exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩
      · rw [edge_arc, h₂, D.path_of_ne T hlast, D.path_first _ (Finset.mem_insert_self x T)]
        rcases eq_or_lt_of_le (show (3 : ℝ) / 4 ≤ (t + 3) / 4 by linarith [ht.1, ha.1]) with h | h
        · have h0 : t = 0 := by linarith
          rw [chainPath_mid _ _ _ (by linarith) h.symm.le, h0, G.edge_zero, D.source_last,
            show (3 : ℝ) - 4 * ((0 + 3) / 4) = 0 by norm_num, G.edge_zero, D.source_mid]
        · rw [chainPath_of_gt _ _ _ h]
          congr 1
          ring
    by_cases h₃ : e.1 = D.first x
    · refine ⟨D.arc _ ⟨D.first x, hkeep⟩, fun t => t / 2, ?_, fun s _ t _ hst => by
        show s / 2 < t / 2; linarith, by fun_prop, fun t ht => ?_, fun t ht => ?_⟩
      · rw [colour_arc, h₃]
      · exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩
      · rw [edge_arc, h₃, D.path_of_ne T hfirst, D.path_first _ (Finset.mem_insert_self x T),
          chainPath_of_le _ _ _ (by linarith [ht.2, hb.2])]
        congr 1
        ring
    · exact ⟨D.arc _ ⟨e.1, D.keptEdge_insert T e h₁ h₂⟩, id, colour_arc _ _ _, strictMonoOn_id,
        continuousOn_id, fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
        fun t _ => by rw [edge_arc, D.path_insert_of_ne T h₃]; rfl⟩
  · obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
    simp only [vertex_vtx] at hv ⊢
    have hnear : v.1 ≠ D.near x := fun h => hv (by
      have := hmid 1 (right_mem_Icc.2 zero_le_one)
      rwa [G.edge_one, D.target_mid, Sum.elim_inl, ← h] at this)
    have hfar : v.1 ≠ D.far x := fun h => hv (by
      have := hmid 0 (left_mem_Icc.2 zero_le_one)
      rwa [G.edge_zero, D.source_mid, ← h] at this)
    let v' : D.Kept (insert x T) := ⟨v.1, fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [⟨hnear, hfar⟩, v.2 y hy]⟩
    obtain ⟨he, hc⟩ := D.vertexColour_vtx T v
    obtain ⟨he', hc'⟩ := D.vertexColour_vtx (insert x T) v'
    refine ⟨D.vtx _ v', vertex_vtx _ _ _, he.symm.trans he', ?_, fun i a ha => ?_⟩
    · rw [← hc, ← hc', Category.assoc, eqToHom_trans]
    · rw [halfEdges_vtx, List.getElem?_pmap, Option.pmap_eq_some_iff] at ha
      obtain ⟨⟨e, d⟩, hm, hi, rfl⟩ := ha
      have hmem := List.mem_of_getElem? hi
      refine ⟨(D.arc _ ⟨e, D.halfEdge_mem _ (v := v') hmem⟩, d), ?_, ?_⟩
      · rw [halfEdges_vtx, List.getElem?_pmap, Option.pmap_eq_some_iff]
        exact ⟨_, D.halfEdge_mem _ (v := v') hmem, hi, rfl⟩
      by_cases h₃ : e = D.first x
      · subst h₃
        obtain rfl : d = true := by
          cases d
          · exact absurd (Sum.inl_injective ((D.target_first x).symm.trans
              ((G.mem_halfEdges v.1 _).1 hmem))).symm hnear
          · rfl
        refine ⟨1, by simp, fun t => t / 2, by simp, fun s _ t _ hst => by
          show s / 2 < t / 2; linarith, by fun_prop, fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, edge_arc, cond_true]
        rw [D.path_of_ne T hfirst, D.path_first _ (Finset.mem_insert_self x T),
          chainPath_of_le _ _ _ (by linarith [ht.2])]
        congr 1
        ring
      · refine ⟨1, by simp, id, rfl, strictMonoOn_id, continuousOn_id, fun t ht => ht,
          fun t _ => ?_⟩
        simp only [GraphData.germ, edge_arc, id]
        rw [D.path_insert_of_ne T h₃]

/-- What occurs outside such a set after contracting `x` occurred before. -/
theorem occursOutside_of_insert (hx : x ∉ T) (hmid : ∀ t ∈ Icc (0 : ℝ) 1, G.edge (D.mid x) t ∈ K) :
    (D.contractData (insert x T)).OccursOutside (D.contractData T) K := by
  have hfirst : ∀ y ∈ T, D.first x ≠ D.first y := fun y hy h => hx (D.first_injective h ▸ hy)
  have hlast : ∀ y ∈ T, D.last x ≠ D.first y := fun y _ h => D.first_ne_last y x h.symm
  have hkf : ∀ y ∈ T, D.first x ≠ D.mid y ∧ D.first x ≠ D.last y :=
    fun y _ => ⟨D.first_ne_mid' x y, D.first_ne_last x y⟩
  have hkl : ∀ y ∈ T, D.last x ≠ D.mid y ∧ D.last x ≠ D.last y :=
    fun y hy => ⟨fun h => D.mid_ne_last y x h.symm, fun h => hx (D.last_injective h ▸ hy)⟩
  have hsub : ∀ e : D.KeptEdge (insert x T), ∀ y ∈ T, e.1 ≠ D.mid y ∧ e.1 ≠ D.last y :=
    fun e y hy => e.2 y (Finset.mem_insert_of_mem hy)
  refine ⟨fun e a ha b hb hab hav => ?_, fun v hv => ?_⟩
  · obtain ⟨e, rfl⟩ := (D.arc _).surjective e
    simp only [edge_arc, colour_arc] at hav ⊢
    by_cases h₃ : e.1 = D.first x
    · rw [h₃, D.path_first _ (Finset.mem_insert_self x T)] at hav ⊢
      rcases lt_or_ge b (1 / 2) with hb2 | hb2
      · refine ⟨D.arc _ ⟨D.first x, hkf⟩, fun t => 2 * t, colour_arc _ _ _, fun s _ t _ hst => by
          show 2 * s < 2 * t; linarith, by fun_prop, fun t ht =>
            ⟨by linarith [ht.1, ha.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        rw [edge_arc, D.path_of_ne T hfirst, chainPath_of_le _ _ _ (by linarith [ht.2])]
      have ha2 : 3 / 4 < a := by
        by_contra hcon
        rw [not_lt] at hcon
        refine hav (max a (1 / 2)) ⟨le_max_left _ _, max_le hab.le hb2⟩ ?_
        rcases eq_or_lt_of_le (le_max_right a (1 / 2)) with he | hlt
        · rw [chainPath_of_le _ _ _ he.symm.le, ← he, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            G.edge_one, D.target_first]
          have := hmid 1 (right_mem_Icc.2 zero_le_one)
          rwa [G.edge_one, D.target_mid] at this
        · have hm : max a (1 / 2) ≤ 3 / 4 := max_le hcon (by norm_num)
          rw [chainPath_mid _ _ _ hlt hm]
          exact hmid _ ⟨by linarith, by linarith [le_max_right a (1 / 2)]⟩
      refine ⟨D.arc _ ⟨D.last x, hkl⟩, fun t => 4 * t - 3, ?_, fun s _ t _ hst => by
          show 4 * s - 3 < 4 * t - 3; linarith, by fun_prop, fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩, fun t ht => ?_⟩
      · rw [colour_arc]; exact (D.colour_eq x).symm
      · rw [edge_arc, D.path_of_ne T hlast, chainPath_of_gt _ _ _ (by linarith [ht.1])]
    · exact ⟨D.arc _ ⟨e.1, hsub e⟩, id, colour_arc _ _ _, strictMonoOn_id,
        continuousOn_id, fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
        fun t _ => by rw [edge_arc, D.path_insert_of_ne T h₃]; rfl⟩
  · obtain ⟨v, rfl⟩ := (D.vtx _).surjective v
    simp only [vertex_vtx] at hv ⊢
    let v' : D.Kept T := ⟨v.1, fun y hy => v.2 y (Finset.mem_insert_of_mem hy)⟩
    obtain ⟨he, hc⟩ := D.vertexColour_vtx (insert x T) v
    obtain ⟨he', hc'⟩ := D.vertexColour_vtx T v'
    refine ⟨D.vtx _ v', vertex_vtx _ _ _, he.symm.trans he', ?_, fun i a ha => ?_⟩
    · rw [← hc, ← hc', Category.assoc, eqToHom_trans]
    · rw [halfEdges_vtx, List.getElem?_pmap, Option.pmap_eq_some_iff] at ha
      obtain ⟨⟨e, d⟩, hm, hi, rfl⟩ := ha
      have hmem := List.mem_of_getElem? hi
      refine ⟨(D.arc _ ⟨e, D.halfEdge_mem _ (v := v') hmem⟩, d), ?_, ?_⟩
      · rw [halfEdges_vtx, List.getElem?_pmap, Option.pmap_eq_some_iff]
        exact ⟨_, D.halfEdge_mem _ (v := v') hmem, hi, rfl⟩
      by_cases h₃ : e = D.first x
      · subst h₃
        obtain rfl : d = true := by
          cases d
          · exact absurd (Sum.inl_injective ((D.target_first x).symm.trans
              ((G.mem_halfEdges v.1 _).1 hmem))).symm (v.2 x (Finset.mem_insert_self x T)).1
          · rfl
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun t => 2 * t, by simp, fun s _ t _ hst => by
          show 2 * s < 2 * t; linarith, by fun_prop, fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, edge_arc, cond_true]
        rw [D.path_of_ne T hfirst, D.path_first _ (Finset.mem_insert_self x T),
          chainPath_of_le _ _ _ ht.2]
      · refine ⟨1, by simp, id, rfl, strictMonoOn_id, continuousOn_id, fun t ht => ht,
          fun t _ => ?_⟩
        simp only [GraphData.germ, edge_arc, id]
        rw [D.path_insert_of_ne T h₃]

/-- Contracting no chain is renumbering. -/
def contractEmpty : G.toGraphData.Reindexing (D.contractData ∅) where
  vertexEquiv := (Equiv.subtypeUnivEquiv fun v y hy => by simp at hy).symm.trans (D.vtx ∅)
  edgeEquiv := (Equiv.subtypeUnivEquiv fun e y hy => by simp at hy).symm.trans (D.arc ∅)
  vertex_eq v := by simp [Equiv.trans_apply]
  edge_eq e := fun t _ => by
    rw [Equiv.trans_apply, edge_arc, D.path_of_ne _ fun y hy => by simp at hy]
    rfl
  colour_eq e := by simp [Equiv.trans_apply]
  halfEdges_eq v := by
    rw [Equiv.trans_apply, halfEdges_vtx]
    apply List.ext_getElem <;> simp
  vertexColour_eq v := D.vertexColour_vtx ∅
    ((Equiv.subtypeUnivEquiv fun v y hy => by simp at hy).symm v)

end Chains

/-- The chain `x` of the family lies straight in the frame, in a box that the rest of the graph
avoids, and may be replaced by a turn. -/
structure IsStraightChain [PivotalCategory C] (x : ι) (R : OpenPartialHomeomorph ℂ S) (δ : ℝ) :
    Prop where
  /-- The chart carries the box into the interior. -/
  chart : IsChainChart o (U \ range B.point) R δ
  /-- The graph stays on the line in the box. -/
  stays : StaysOnLine G.toGraphData R δ
  /-- The middle edge is on the segment. -/
  mid_mem : ∀ t ∈ Icc (0 : ℝ) 1,
    G.edge (D.mid x) t ∈ (fun r : ℝ => R r) '' Icc (-(1 / 6)) (1 / 6)
  /-- The vertices and edges form a chain from left to right with the value of a turn, and with
  the three edges joined they form one straight piece. -/
  chain : ∃ (α β : TangleEnd C) (φ : 𝟙_ C ⟶ endsObject id [α, β])
    (ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]) (P Q : Fin G.numVertices)
    (e₁ e₃ : Fin G.numEdges),
    ((P = D.near x ∧ Q = D.far x ∧ e₁ = D.first x ∧ e₃ = D.last x) ∨
      (P = D.far x ∧ Q = D.near x ∧ e₁ = D.last x ∧ e₃ = D.first x)) ∧
    IsChain G R α β φ ψ P Q e₁ (D.mid x) e₃ ∧
    (SlicedNet.chainPicture α β φ ψ).value = (SlicedNet.turnPicture α).value ∧
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc (-(1 / 6)) (1 / 6)) ∧
      cond (!α.2) (StrictMonoOn p (Icc (-(1 / 6)) (1 / 6)))
        (StrictAntiOn p (Icc (-(1 / 6)) (1 / 6))) ∧
      MapsTo p (Icc (-(1 / 6)) (1 / 6)) (Icc 0 1) ∧ ∀ r ∈ Icc (-(1 / 6) : ℝ) (1 / 6),
        chainPath (G.edge (D.first x)) (G.edge (D.mid x)) (G.edge (D.last x)) (p r) =
          R r

/-- The vertices of a straight chain are inner points of the surface in `U`, off the boundary
points. -/
theorem IsStraightChain.vertex_mem [PivotalCategory C] {x : ι} (h : IsStraightChain D x R δ) :
    G.vertex (D.near x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point ∧
      G.vertex (D.far x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point := by
  have key : ∀ r : ℝ, |r| ≤ 1 / 6 → R r ∈ (U ∩ manifoldInterior 2 S) \ range B.point :=
    fun r hr => by
      have hm := ofReal_mem_chainBox h.chart.pos.le hr
      exact ⟨⟨(h.chart.mapsTo hm).1, (h.chart.positive _ (h.chart.subset_source hm)).1⟩,
        (h.chart.mapsTo hm).2⟩
  obtain ⟨α, β, φ, ψ, P, Q, e₁, e₃, hor, hch, -⟩ := h.chain
  have hP := key (-(1 / 9)) (by norm_num)
  have hQ := key (7 / 120) (by norm_num)
  rw [← hch.vertex_left] at hP
  rw [← hch.vertex_right] at hQ
  rcases hor with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  exacts [⟨hP, hQ⟩, ⟨hQ, hP⟩]

namespace Chains

variable [DecidableEq ι] [T2Space S] (T : Finset ι)
    (k : Type w) [Field k] [PivotalCategory C] [Preadditive C]
  [Linear k C]

omit [DecidableEq ι] [T2Space S] [PivotalCategory C] [Preadditive C] in
/-- In the box a contracted graph stays on the line. -/
theorem staysOnLine_contract (h : StaysOnLine G.toGraphData R δ) :
    StaysOnLine (D.contractData T) R δ := by
  refine ⟨fun e t ht w hw hw' he => ?_, fun v w hw hw' he => ?_⟩
  · obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    obtain ⟨e', s, hs, h'⟩ := D.path_mem T e ht
    rw [edge_arc, h'] at he
    exact h.1 e' s hs w hw hw' he
  · obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
    rw [vertex_vtx] at he
    exact h.2 v.1 w hw hw' he

theorem toSpace_contract_insert
    (hU : ∀ x, G.vertex (D.near x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point ∧
      G.vertex (D.far x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point)
    {x : ι} (hx : x ∉ T) (h : IsStraightChain D x R δ) :
    toSpace k _ _ _ (D.contract T hU) = toSpace k _ _ _ (D.contract (insert x T) hU) := by
  obtain ⟨α, β, φ, ψ, P, Q, e₁, e₃, hor, hch, hval, p, hpc, hpm, hp, hpe⟩ := h.chain
  have hne : ∀ y ∈ T, x ≠ y := fun y hy e => hx (e ▸ hy)
  have hP : ∀ v, v = D.near x ∨ v = D.far x → ∀ y ∈ T, v ≠ D.near y ∧ v ≠ D.far y := by
    rintro v (rfl | rfl) y hy
    · exact ⟨fun e => hne y hy (D.near_injective e), D.near_ne_far x y⟩
    · exact ⟨fun e => D.near_ne_far y x e.symm, fun e => hne y hy (D.far_injective e)⟩
  have hE : ∀ e, e = D.first x ∨ e = D.mid x ∨ e = D.last x → ∀ y ∈ T,
      (e ≠ D.mid y ∧ e ≠ D.last y) ∧ e ≠ D.first y := by
    rintro e (rfl | rfl | rfl) y hy
    · exact ⟨⟨D.first_ne_mid' x y, D.first_ne_last x y⟩,
        fun e => hne y hy (D.first_injective e)⟩
    · exact ⟨⟨fun e => hne y hy (D.mid_injective e), D.mid_ne_last x y⟩,
        fun e => D.first_ne_mid' y x e.symm⟩
    · exact ⟨⟨fun e => D.mid_ne_last y x e.symm, fun e => hne y hy (D.last_injective e)⟩,
        fun e => D.first_ne_last y x e.symm⟩
  have hPk : ∀ y ∈ T, P ≠ D.near y ∧ P ≠ D.far y := hP P (by rcases hor with h | h <;> simp [h.1])
  have hQk : ∀ y ∈ T, Q ≠ D.near y ∧ Q ≠ D.far y :=
    hP Q (by rcases hor with h | h <;> simp [h.2.1])
  have h₁k : ∀ y ∈ T, (e₁ ≠ D.mid y ∧ e₁ ≠ D.last y) ∧ e₁ ≠ D.first y :=
    hE e₁ (by rcases hor with h | h <;> simp [h.2.2.1])
  have h₂k := hE (D.mid x) (.inr (.inl rfl))
  have h₃k : ∀ y ∈ T, (e₃ ≠ D.mid y ∧ e₃ ≠ D.last y) ∧ e₃ ≠ D.first y :=
    hE e₃ (by rcases hor with h | h <;> simp [h.2.2.2])
  have hpiece : ∀ (e : Fin G.numEdges) (hk : ∀ y ∈ T, (e ≠ D.mid y ∧ e ≠ D.last y) ∧ e ≠ D.first y)
      {fwd : Bool} {l r : ℝ}, IsStraightPiece G.toGraphData R e fwd l r →
      IsStraightPiece (D.contractData T) R (D.arc T ⟨e, fun y hy => (hk y hy).1⟩) fwd l r := by
    rintro e hk fwd l r ⟨q, h1, h2, h3, h4⟩
    exact ⟨q, h1, h2, h3, fun s hs => by
      rw [edge_arc, D.path_of_ne T fun y hy => (hk y hy).2]; exact h4 s hs⟩
  obtain ⟨hc1, hl⟩ := D.vertexColour_vtx T ⟨P, hPk⟩
  obtain ⟨hc2, hr⟩ := D.vertexColour_vtx T ⟨Q, hQk⟩
  obtain ⟨he₁, hφ⟩ := hch.colour_left
  obtain ⟨he₂, hψ⟩ := hch.colour_right
  have hchain : IsChain (D.contract T hU) R α β φ ψ (D.vtx T ⟨P, hPk⟩) (D.vtx T ⟨Q, hQk⟩)
      (D.arc T ⟨e₁, fun y hy => (h₁k y hy).1⟩) (D.arc T ⟨D.mid x, fun y hy => (h₂k y hy).1⟩)
      (D.arc T ⟨e₃, fun y hy => (h₃k y hy).1⟩) := by
    refine ⟨?_, ?_, (colour_arc _ _ _).trans hch.colour₁, (colour_arc _ _ _).trans hch.colour₂,
      (colour_arc _ _ _).trans hch.colour₃, ⟨hc1.symm.trans he₁, ?_⟩, ⟨hc2.symm.trans he₂, ?_⟩,
      (vertex_vtx _ _ _).trans hch.vertex_left, (vertex_vtx _ _ _).trans hch.vertex_right,
      hpiece _ h₁k hch.piece₁, hpiece _ h₂k hch.piece₂, hpiece _ h₃k hch.piece₃,
      fun v r hr hv => ?_⟩
    · show (D.contractData T).halfEdges _ = _
      rw [halfEdges_vtx]
      simp [hch.halfEdges_left]
      rfl
    · show (D.contractData T).halfEdges _ = _
      rw [halfEdges_vtx]
      simp [hch.halfEdges_right]
      rfl
    · show (D.contractData T).vertexColour _ ≫ _ = _
      rw [← hl]
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (G.vertexColour P ≫ ·) (eqToHom_trans _ _)).trans hφ
    · show (D.contractData T).vertexColour _ ≫ _ = _
      rw [← hr]
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (G.vertexColour Q ≫ ·) (eqToHom_trans _ _)).trans hψ
    · obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
      rcases hch.vertex_mem v.1 r hr ((vertex_vtx _ _ _).symm.trans hv) with e | e
      · exact .inl (congrArg _ (Subtype.ext e))
      · exact .inr (congrArg _ (Subtype.ext e))
  have hfirstk : ∀ y ∈ insert x T, D.first x ≠ D.mid y ∧ D.first x ≠ D.last y :=
    fun y _ => ⟨D.first_ne_mid' x y, D.first_ne_last x y⟩
  refine toSpace_eq_of_chain (G' := D.contract (insert x T) hU) k h.chart hchain
    (e := D.arc (insert x T) ⟨D.first x, hfirstk⟩) ?_ ?_ ?_
    (D.staysOnLine_contract T h.stays) (D.staysOnLine_contract _ h.stays)
    ⟨D.occursOutside_insert T hx h.mid_mem, D.occursOutside_of_insert T hx h.mid_mem⟩ hval
  · refine (colour_arc _ _ _).trans ?_
    rcases hor with ⟨-, -, h1, -⟩ | ⟨-, -, -, h3⟩
    · exact (congrArg G.colour h1).symm.trans hch.colour₁
    · exact (congrArg G.colour h3).symm.trans hch.colour₃
  · exact ⟨p, hpc, hpm, hp, fun r hr => by
      show (D.contractData _).edge _ _ = _
      rw [edge_arc, D.path_first _ (Finset.mem_insert_self x T)]; exact hpe r hr⟩
  · intro v r hr hv
    obtain ⟨v, rfl⟩ := (D.vtx _).surjective v
    have hk := v.2 x (Finset.mem_insert_self x T)
    rcases hch.vertex_mem v.1 r hr ((vertex_vtx _ _ _).symm.trans hv) with e | e <;>
      rcases hor with ⟨hP', hQ', -⟩ | ⟨hP', hQ', -⟩
    exacts [hk.1 (e.trans hP'), hk.2 (e.trans hP'), hk.2 (e.trans hQ'), hk.1 (e.trans hQ')]

/-- Contracting straight chains keeps the class. -/
theorem toSpace_contract
    (hU : ∀ x, G.vertex (D.near x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point ∧
      G.vertex (D.far x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point)
    (h : ∀ x, ∃ R δ, IsStraightChain D x R δ) :
    toSpace k _ _ _ G = toSpace k _ _ _ (D.contract T hU) := by
  induction T using Finset.induction with
  | empty => exact toSpace_eq_of_reindexing k G _ D.contractEmpty
  | insert x T hx ih =>
    obtain ⟨R, δ, hs⟩ := h x
    exact ih.trans (D.toSpace_contract_insert T k hU hx hs)

/-- A graph whose chains are straight has the class of any graph that is, up to the numbering, what
remains when all of them are contracted. -/
theorem toSpace_eq_of_contract [Fintype ι] {H : ColouredGraph o U B}
    (hD : ∀ x, ∃ R δ, IsStraightChain D x R δ)
    (vi : Fin H.numVertices → Fin G.numVertices) (ei : Fin H.numEdges → Fin G.numEdges)
    (hvi : Injective vi) (hei : Injective ei)
    (hvk : ∀ v x, vi v ≠ D.near x ∧ vi v ≠ D.far x)
    (hek : ∀ e x, ei e ≠ D.mid x ∧ ei e ≠ D.last x)
    (hvs : ∀ w, (∃ v, vi v = w) ∨ ∃ x, w = D.near x ∨ w = D.far x)
    (hes : ∀ f, (∃ e, ei e = f) ∨ ∃ x, f = D.mid x ∨ f = D.last x)
    (hv : ∀ v, G.vertex (vi v) = H.vertex v) (hcol : ∀ e, G.colour (ei e) = H.colour e)
    (hhe : ∀ v, G.halfEdges (vi v) = (H.halfEdges v).map fun a => (ei a.1, a.2))
    (hvc : ∀ v, ∃ he : H.ends v = G.ends (vi v),
      H.vertexColour v ≫ eqToHom (congrArg (endsObject id) he) = G.vertexColour (vi v))
    (hedge : ∀ e, EqOn (D.path Finset.univ (ei e)) (H.edge e) (Icc 0 1)) :
    toSpace k _ _ _ G = toSpace k _ _ _ H := by
  have hU := fun x => let ⟨_, _, hx⟩ := hD x; hx.vertex_mem
  rw [D.toSpace_contract Finset.univ k hU hD]
  let fv : Fin H.numVertices → D.Kept Finset.univ := fun v => ⟨vi v, fun x _ => hvk v x⟩
  let fe : Fin H.numEdges → D.KeptEdge Finset.univ := fun e => ⟨ei e, fun x _ => hek e x⟩
  have bv : Bijective fv := ⟨fun a b e => hvi (congrArg Subtype.val e), fun w => by
    rcases hvs w.1 with ⟨v, hv'⟩ | ⟨x, hx | hx⟩
    exacts [⟨v, Subtype.ext hv'⟩, absurd hx (w.2 x (Finset.mem_univ x)).1,
      absurd hx (w.2 x (Finset.mem_univ x)).2]⟩
  have be : Bijective fe := ⟨fun a b e => hei (congrArg Subtype.val e), fun f => by
    rcases hes f.1 with ⟨e, he⟩ | ⟨x, hx | hx⟩
    exacts [⟨e, Subtype.ext he⟩, absurd hx (f.2 x (Finset.mem_univ x)).1,
      absurd hx (f.2 x (Finset.mem_univ x)).2]⟩
  refine (toSpace_eq_of_reindexing k H _
    ⟨(Equiv.ofBijective fv bv).trans (D.vtx _), (Equiv.ofBijective fe be).trans (D.arc _),
      fun v => (D.vertex_vtx _ (fv v)).trans (hv v), fun e t ht => ?_,
      fun e => (D.colour_arc _ (fe e)).trans (hcol e), fun v => ?_, fun v => ?_⟩).symm
  · show (D.contractData _).edge (D.arc _ (fe e)) t = _
    rw [D.edge_arc]
    exact hedge e ht
  · show (D.contractData _).halfEdges (D.vtx _ (fv v)) = _
    rw [D.halfEdges_vtx]
    simp only [fv, hhe, List.pmap_map]
    exact (List.pmap_congr_left (q := fun _ => True)
      (g := fun (a : TangleEnd (Fin H.numEdges)) _ =>
        ((Equiv.ofBijective fe be).trans (D.arc _) a.1, a.2))
      _ fun a _ _ _ => rfl).trans (List.pmap_eq_map fun _ _ => trivial)
  · obtain ⟨he, hc⟩ := hvc v
    obtain ⟨he', hc'⟩ := D.vertexColour_vtx Finset.univ (fv v)
    refine ⟨he.trans he', ?_⟩
    show H.vertexColour v ≫ _ = (D.contractData _).vertexColour (D.vtx _ (fv v))
    rw [← hc', ← hc, Category.assoc, eqToHom_trans]
    rfl

end Chains

end Canon.StringNet
