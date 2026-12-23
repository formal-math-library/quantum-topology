import Canon.Other.Proofs.Lemmas.Skein.HomotopicArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FanArcs
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.MullerLead

/-!
# The stated colouring of a diagram of Müller's basis

In normal position the signed crossing numbers of a diagram of Müller's basis are the exponent of
a stated colouring: the chains of a fan are its parallel corner arcs, all with one sign. So these
numbers determine the colouring and the signs of the arcs up to homotopy.

## Main results

* `Canon.SurfaceGluing.SideCoordinates.exists_statedColouring`
* `Canon.SurfaceGluing.IsNormal.negArcs_eq_of_signedCrossingCount_eq`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

open Skein TriangleGluing

/-- In a diagram of Müller's basis an arc has the sign `-` if it and a negative arc are homotopic
to one arc of some diagram. -/
lemma Skein.StatedTangle.IsMullerDiagram.negArcs_of_homotopic {S : MarkedSurface}
    {α α' : StatedTangle S.punctured} (hα : α.IsMullerDiagram) {i j : Fin α.numArcs}
    {i' : Fin α'.numArcs} (h : α.toTangle.AreHomotopicArcs i α'.toTangle i')
    (h' : α.toTangle.AreHomotopicArcs j α'.toTangle i') (hj : α.negArcs j = true) :
    α.negArcs i = true := by
  obtain ⟨p, hp⟩ := hα.exists_isParallelToCorner hj
  obtain ⟨ε, hε⟩ := hα.2.2.2 p
  have e := hε i (hp.of_areHomotopicArcs (h.trans h'.symm)) false
  rw [← hε j hp false] at e
  simpa [StatedTangle.negArcs, e] using hj

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {c : Fin T.numFaces × Fin 3 → ℕ}

namespace SideCoordinates

variable {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  (P : SideCoordinates G T Tp π β c) {i : Fin α.numArcs}

/-- An arc that turns one way runs through no cycle of corners. -/
theorem not_cycle_of_isSegmentAt (hn : G.IsNormal Tp α β) (hc : T.IsNormalWithColour α c)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hi : G.TurnsOneWay Tp α β i)
    {k : Fin T.numFaces × Fin 3} {p : ℕ} (hk : P.IsSegmentAt α i k p) :
    ¬Relation.TransGen T.gluing.NextCorner k k := by
  obtain ⟨d, hd⟩ := hi
  -- along the corners the times move one way
  suffices key : ∀ b, Relation.TransGen T.gluing.NextCorner k b → P.IsSegmentAt α i b p ∧
      ∀ hp hq t t', G.IsTimeAt α i (P.lowEnd k (p := p) hp) t →
        G.IsTimeAt α i (P.lowEnd b (p := p) hq) t' → if d then t' < t else t < t' by
    intro h
    obtain ⟨hp, t, ht⟩ := hk
    have := (key k h).2 hp hp t t ht ht
    cases d <;> simp at this
  have step : ∀ a b, T.gluing.NextCorner a b → P.IsSegmentAt α i a p →
      P.IsSegmentAt α i b p ∧ ∀ hp hq t t', G.IsTimeAt α i (P.lowEnd a (p := p) hp) t →
        G.IsTimeAt α i (P.lowEnd b (p := p) hq) t' → if d then t' < t else t < t' := by
    intro a b h ha
    refine ⟨(P.isSegmentAt_iff_of_nextCorner hn hc hpiece ⟨d, hd⟩ h).1 ha,
      fun hp hq t t' ht ht' => ?_⟩
    have hs := sideCount_eq_of_nextCorner hc h
    have hsb := sideCount_nextSide (c := c) b
    have h₁ := (P.isTimeAt_of_nextCorner (i := i) h ⟨p, hp.trans_le (Nat.le_add_right _ _)⟩
      ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)).1 ht
    rw [← P.flipEnd_lowEnd hq ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)] at h₁
    have hiff := P.lt_iff_of_turnsOneWay hpiece hn hd hq ht' h₁
    have hne := hn.time_flip_ne ht' h₁
    cases d
    · simp only [Bool.false_eq_true, iff_false, not_lt, if_false] at hiff ⊢
      exact lt_of_le_of_ne hiff hne.symm
    · simpa using hiff
  intro b h
  induction h with
  | single h => exact step _ _ h hk
  | @tail a b _ h ih =>
    refine ⟨(step a b h ih.1).1, fun hp hq t t' ht ht' => ?_⟩
    obtain ⟨ha, s, hs⟩ := ih.1
    have h₁ := ih.2 hp ha t s ht hs
    have h₂ := (step a b h ih.1).2 ha hq s t' hs ht'
    cases d
    · simp only [Bool.false_eq_true, if_false] at h₁ h₂ ⊢
      linarith
    · simp only [if_true] at h₁ h₂ ⊢
      linarith

open Classical in
/-- The number of chains at a fan that is not a cycle. -/
def fanChains (c : Fin T.numFaces × Fin 3 → ℕ) (F : T.gluing.Fan) : ℕ :=
  if Relation.TransGen T.gluing.NextCorner F.out F.out then 0 else
    (Finset.univ.filter fun a => (Quot.mk _ a : T.gluing.Fan) = F).inf'
      ⟨F.out, by simp [Quot.out_eq]⟩ c

lemma lt_fanChains_iff {k : Fin T.numFaces × Fin 3} {p : ℕ}
    (hk : ¬Relation.TransGen T.gluing.NextCorner k k) :
    p < fanChains c (Quot.mk _ k) ↔ IsChain c k p := by
  classical
  rw [fanChains, if_neg fun h => hk ((cycle_iff_of_fan_eq (Quot.out_eq _)).1 h)]
  refine (Finset.lt_inf'_iff _).trans ?_
  simp [IsChain]

lemma fanChains_le (c : Fin T.numFaces × Fin 3 → ℕ) (k : Fin T.numFaces × Fin 3) :
    fanChains c (Quot.mk _ k) ≤ c k := by
  classical
  rw [fanChains]
  split_ifs
  · exact Nat.zero_le _
  · exact Finset.inf'_le _ (by simp)

lemma fanChains_of_cycle {k : Fin T.numFaces × Fin 3}
    (hk : Relation.TransGen T.gluing.NextCorner k k) : fanChains c (Quot.mk _ k) = 0 := by
  classical
  rw [fanChains, if_pos ((cycle_iff_of_fan_eq (Quot.out_eq _)).2 hk)]

lemma exists_eq_fanChains {k : Fin T.numFaces × Fin 3}
    (hk : ¬Relation.TransGen T.gluing.NextCorner k k) :
    ∃ a, (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k ∧ c a = fanChains c (Quot.mk _ k) := by
  classical
  rw [fanChains, if_neg fun h => hk ((cycle_iff_of_fan_eq (Quot.out_eq _)).1 h)]
  obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_inf'
    (⟨(Quot.mk T.gluing.NextCorner k).out, by simp [Quot.out_eq]⟩ :
      (Finset.univ.filter fun a => (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k).Nonempty) c
  exact ⟨a, (Finset.mem_filter.1 ha).2, e.symm⟩

end SideCoordinates

open SideCoordinates

variable {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- **The signed crossing numbers of a diagram of Müller's basis are the exponent of a stated
colouring**, whose negative fans are those of the chains over negative arcs. -/
theorem SideCoordinates.exists_statedColouring (P : SideCoordinates G T Tp π β c)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hn : G.IsNormal Tp α.toTangle β) (hc : T.IsNormalWithColour α.toTangle c)
    (hα : α.IsMullerDiagram)
    (hhom : ∀ {k : Fin T.numFaces × Fin 3} {p q : ℕ}, IsChain c k p → IsChain c k q →
      ∀ {i j}, P.IsSegmentAt α.toTangle i k p → P.IsSegmentAt α.toTangle j k q →
        α.toTangle.AreHomotopicArcs i α.toTangle j) :
    ∃ C : T.gluing.StatedColouring, C.exponent = T.signedCrossingCount α.toTangle α.negArcs ∧
      (∀ k, c k = C.arcs k + (C.twist (Quot.mk _ k)).natAbs) ∧
      (∀ i, α.negArcs i = true → ∃ k p, IsChain c k p ∧ P.IsSegmentAt α.toTangle i k p ∧
        ¬Relation.TransGen T.gluing.NextCorner k k ∧ C.twist (Quot.mk _ k) < 0) ∧
      ∀ {k p i}, IsChain c k p → P.IsSegmentAt α.toTangle i k p →
        C.twist (Quot.mk _ k) < 0 → α.negArcs i = true := by
  classical
  let neg : T.gluing.Fan → Prop := fun F => ∃ a p i, (Quot.mk _ a : T.gluing.Fan) = F ∧
    IsChain c a p ∧ P.IsSegmentAt α.toTangle i a p ∧ α.negArcs i = true
  -- all chains at one fan have one sign
  have hsame : ∀ {k p i}, IsChain c k p → P.IsSegmentAt α.toTangle i k p →
      neg (Quot.mk _ k) → α.negArcs i = true := fun {k p i} hk hi ⟨a, q, j, ha, haq, hj, hneg⟩ => by
    have hkq : IsChain c k q := fun b hb => haq b (hb.trans ha.symm)
    have hj' : P.IsSegmentAt α.toTangle j k q :=
      (P.isSegmentAt_iff_of_isChain hn hc haq ha.symm).2 hj
    exact hα.negArcs_of_homotopic (hhom hk hkq hi hj') (hhom hkq hkq hj' hj') hneg
  -- a negative arc is a chain
  have hchain : ∀ i, α.negArcs i = true → ∃ k p, IsChain c k p ∧
      P.IsSegmentAt α.toTangle i k p ∧ ¬Relation.TransGen T.gluing.NextCorner k k := fun i hi => by
    obtain ⟨x, hx⟩ := hα.exists_isParallelToCorner hi
    have hone : G.TurnsOneWay Tp α.toTangle β i :=
      hn.exists_turns_of_isParallelToCorner hpiece hG hx
    obtain ⟨k, p, hk, hs⟩ := P.exists_isChain hn hc hpiece hone
    exact ⟨k, p, hk, hs, P.not_cycle_of_isSegmentAt hn hc hpiece hone hs⟩
  let M : T.gluing.Fan → ℕ := fanChains c
  let tw : T.gluing.Fan → ℤ := fun F => if neg F then -(M F : ℤ) else M F
  have hnegM : ∀ k, tw (Quot.mk _ k) < 0 ↔ neg (Quot.mk _ k) ∧ 0 < M (Quot.mk _ k) := fun k => by
    by_cases h : neg (Quot.mk _ k) <;> simp [tw, h]
  let C : T.gluing.StatedColouring :=
    { arcs := fun k => c k - M (Quot.mk _ k)
      isCornerData := fun a b e => by
        have h₁ := hc.isCornerData a b e
        have h₂ := T.gluing.isCornerData_comp_fan (fun F => (M F : ℤ)) a b e
        dsimp only at h₁ h₂ ⊢
        have := fanChains_le c a
        have := fanChains_le c b
        have := fanChains_le c (prevSide a)
        have := fanChains_le c (prevSide b)
        simp only [M] at h₂ ⊢
        omega
      exists_arcs_eq_zero := fun k hk => by
        obtain ⟨a, ha, e⟩ := exists_eq_fanChains (c := c) hk
        refine ⟨a, ha, ?_⟩
        show c a - M (Quot.mk _ a) = 0
        rw [ha]
        simp [M, e]
      twist := tw
      twist_eq_zero := fun k hk => by
        by_cases h : neg (Quot.mk _ k) <;> simp [tw, h, M, fanChains_of_cycle hk] }
  -- the negative segments
  let n : Fin T.numFaces × Fin 3 → ℕ := fun k =>
    if neg (Quot.mk _ k) then M (Quot.mk _ k) else 0
  have hn_le : ∀ k, n k ≤ c k := fun k => by
    by_cases h : neg (Quot.mk _ k) <;> simp [n, M, h, fanChains_le]
  have hlow : ∀ k q, (∃ i, α.negArcs i = true ∧ P.IsSegmentAt α.toTangle i k q) ↔ q < n k := by
    intro k q
    constructor
    · rintro ⟨i, hi, hs⟩
      obtain ⟨a, p, hap, has, hcyc⟩ := hchain i hi
      obtain ⟨hka, rfl⟩ := (P.isSegmentAt_iff hn hc hpiece hG hap has k q).1 hs
      simp only [n]
      rw [hka, if_pos (⟨a, q, i, rfl, hap, has, hi⟩ : neg (Quot.mk _ a))]
      exact (lt_fanChains_iff hcyc).2 hap
    · intro hq
      by_cases hneg : neg (Quot.mk _ k)
      swap
      · simp [n, hneg] at hq
      simp only [n, if_pos hneg] at hq
      have hcyc : ¬Relation.TransGen T.gluing.NextCorner k k := fun h => by
        simp [M, fanChains_of_cycle h] at hq
      have hkq := (lt_fanChains_iff hcyc).1 hq
      obtain ⟨i, hi⟩ := P.exists_arc_of_isChain hn hc hG hkq hcyc
      exact ⟨i, hsame hkq hi hneg, hi⟩
  refine ⟨C, funext fun e => ?_, fun k => ?_, fun i hi => ?_, fun {k p i} hk hs ht => ?_⟩
  rotate_left
  · have := fanChains_le c k
    show c k = c k - M (Quot.mk _ k) + (tw (Quot.mk _ k)).natAbs
    by_cases h : neg (Quot.mk _ k) <;> simp [tw, h, M] <;> omega
  · obtain ⟨k, p, hk, hs, hcyc⟩ := hchain i hi
    exact ⟨k, p, hk, hs, hcyc, (hnegM k).2 ⟨⟨k, p, i, rfl, hk, hs, hi⟩,
      Nat.zero_lt_of_lt ((lt_fanChains_iff hcyc).2 hk)⟩⟩
  · exact hsame hk hs ((hnegM k).1 ht).1
  obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
  rw [StatedColouring.exponent_side, IdealTriangulation.signedCrossingCount,
    hc.crossingCount_side l]
  -- the crossings of the negative arcs with the edge of the side
  set A : Set S.carrier := Subtype.val '' α.toTangle.arcsShadow α.negArcs with hA
  have hmem : ∀ e : Σ k, (β k).End,
      ((G.proj e.1 ((β e.1).endPoint e.2).proj.1 : S.carrier) ∈ A ↔
        ∃ i, α.negArcs i = true ∧ ∃ t, G.IsTimeAt α.toTangle i e t) := fun e => by
    rw [hA, Subtype.val_injective.mem_set_image]
    exact ⟨fun ⟨i, hi, t, ht, e⟩ => ⟨i, hi, t, ht, e⟩,
      fun ⟨i, hi, t, ht, e⟩ => ⟨i, hi, t, ht, e⟩⟩
  have hplace : ∀ q : Fin (sideCount c l),
      ((G.proj (P.endAt l q).1 ((β (P.endAt l q).1).endPoint (P.endAt l q).2).proj.1 :
        S.carrier) ∈ A
        ↔ (q : ℕ) < n l ∨ sideCount c l ≤ n (prevSide l) + q) := by
    intro q
    rw [hmem]
    have := q.isLt
    have := hn_le l
    have := hn_le (prevSide l)
    have hsc : sideCount c l = c l + c (prevSide l) := rfl
    by_cases hq : (q : ℕ) < c l
    · rw [or_iff_left (by omega), ← hlow]
      exact ⟨fun ⟨i, hi, t, ht⟩ => ⟨i, hi, hq, t, ht⟩, fun ⟨i, hi, _, t, ht⟩ => ⟨i, hi, t, ht⟩⟩
    · rw [or_iff_right (by omega), show (sideCount c l ≤ n (prevSide l) + q) ↔
        sideCount c l - 1 - q < n (prevSide l) by omega, ← hlow]
      have hp : sideCount c l - 1 - q < c (prevSide l) := by omega
      have hns : nextSide (prevSide l) = l := nextSide_prevSide l
      have hflip : flipEnd (P.lowEnd (prevSide l) hp) = P.endAt l q := by
        rw [P.flipEnd_lowEnd hp (q.cast (congrArg (sideCount c) hns.symm))
          (by have := congrArg (sideCount c) hns; simp only [Fin.val_cast]; omega)]
        have key : ∀ {l l' : Fin T.numFaces × Fin 3} (e : l' = l) (x : Fin (sideCount c l)),
            P.endAt l' (x.cast (congrArg _ e.symm)) = P.endAt l x := fun e x => by subst e; rfl
        exact key hns q
      constructor
      · rintro ⟨i, hi, t, ht⟩
        obtain ⟨t', ht'⟩ := hn.exists_time_flip (hflip ▸ ht)
        exact ⟨i, hi, hp, t', by rwa [flipEnd_flipEnd] at ht'⟩
      · rintro ⟨i, hi, _, t, ht⟩
        obtain ⟨t', ht'⟩ := hn.exists_time_flip ht
        exact ⟨i, hi, t', hflip ▸ ht'⟩
  have hb : ∀ k e, ((Tp k).edge e).IsBoundary := fun k e =>
    (Tp k).isBoundary_of_isIdealTriangle (hpiece k) e
  have hcount : ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.toTangle.image ∩
      (T.edge (T.gluing.side l.1 l.2)).inner ∩ A).ncard = n l + n (prevSide l) := by
    rw [show T.gluing.side l.1 l.2 = π (P.piece l.1) (P.edge l.1 l.2) from (P.π_edge _ _).symm,
      hn.ncard_crossings_inter hb hG]
    have e₁ : (Finset.univ.filter fun p : (β (P.piece l.1)).End =>
        (Tp (P.piece l.1)).endEdge (β (P.piece l.1)) p = P.edge l.1 l.2 ∧
          (G.proj (P.piece l.1) ((β (P.piece l.1)).endPoint p).proj.1 : S.carrier) ∈ A).card =
        (Finset.univ.filter fun q : Fin (sideCount c l) =>
          (q : ℕ) < n l ∨ sideCount c l ≤ n (prevSide l) + q).card := by
      refine Finset.card_bij' (fun p hp => (P.place l).symm ⟨p, (Finset.mem_filter.1 hp).2.1⟩)
        (fun q _ => (P.place l q).1) (fun p hp => ?_) (fun q hq => ?_) (fun p hp => by simp)
        (fun q hq => by simp)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hplace _).1 ?_⟩
        have := (Finset.mem_filter.1 hp).2.2
        simp only [endAt, Equiv.apply_symm_apply]
        exact this
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (P.place l q).2,
          (hplace q).2 (Finset.mem_filter.1 hq).2⟩
    rw [e₁]
    have := hn_le l
    have := hn_le (prevSide l)
    have hsc : sideCount c l = c l + c (prevSide l) := rfl
    rw [← Finset.card_map Fin.valEmbedding,
      show (Finset.univ.filter fun q : Fin (sideCount c l) =>
        (q : ℕ) < n l ∨ sideCount c l ≤ n (prevSide l) + q).map Fin.valEmbedding =
        Finset.range (n l) ∪ Finset.Ico (sideCount c l - n (prevSide l)) (sideCount c l) from ?_,
      Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x hx hx' => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'; omega),
      Finset.card_range, Nat.card_Ico]
    · omega
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have := q.isLt
      omega
    · intro hx
      exact ⟨⟨x, by omega⟩, by simp only; omega, rfl⟩
  rw [hcount]
  have key : ∀ k, ((c k - M (Quot.mk _ k) : ℕ) : ℤ) + tw (Quot.mk _ k) = c k - 2 * n k :=
    fun k => by
    have := fanChains_le c k
    by_cases h : neg (Quot.mk _ k) <;> simp [tw, n, h, M] at * <;> omega
  have h₁ := key l
  have h₂ := key (prevSide l)
  simp only [sideTotal, C, Nat.cast_add]
  linarith

/-- **The signed crossing numbers of two diagrams of Müller's basis determine their colouring and
the signs of homotopic arcs**, if chains at one fan are homotopic. -/
theorem IsNormal.negArcs_eq_of_signedCrossingCount_eq (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hhom : ∀ {γ γ' : Tangle S.punctured} {δ δ' : ∀ k, Tangle (G.piece k).punctured}
      {e e' : Fin T.numFaces × Fin 3 → ℕ}, G.IsNormal Tp γ δ → G.IsNormal Tp γ' δ' →
      T.IsNormalWithColour γ e → T.IsNormalWithColour γ' e' →
      ∀ (P : SideCoordinates G T Tp π δ e) (P' : SideCoordinates G T Tp π δ' e') {k p p'},
        IsChain e k p → IsChain e' k p' → ∀ {i i'}, P.IsSegmentAt γ i k p →
        P'.IsSegmentAt γ' i' k p' → γ.AreHomotopicArcs i γ' i')
    {α' : StatedTangle S.punctured} {β' : ∀ k, Tangle (G.piece k).punctured}
    {c' : Fin T.numFaces × Fin 3 → ℕ}
    (hn : G.IsNormal Tp α.toTangle β) (hn' : G.IsNormal Tp α'.toTangle β')
    (hc : T.IsNormalWithColour α.toTangle c) (hc' : T.IsNormalWithColour α'.toTangle c')
    (hα : α.IsMullerDiagram) (hα' : α'.IsMullerDiagram)
    (heq : T.signedCrossingCount α.toTangle α.negArcs =
      T.signedCrossingCount α'.toTangle α'.negArcs) :
    c = c' ∧ ∀ i i', α.toTangle.AreHomotopicArcs i α'.toTangle i' →
      α.negArcs i = α'.negArcs i' := by
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates hpiece hG hc
  obtain ⟨P'⟩ := hn'.nonempty_sideCoordinates hpiece hG hc'
  obtain ⟨C, hC, hcC, hnC, hCn⟩ :=
    P.exists_statedColouring hpiece hG hn hc hα (hhom hn hn hc hc P P)
  obtain ⟨C', hC', hcC', hnC', hCn'⟩ :=
    P'.exists_statedColouring hpiece hG hn' hc' hα' (hhom hn' hn' hc' hc' P' P')
  obtain rfl : C = C' := StatedColouring.exponent_injective (hC.trans (heq.trans hC'.symm))
  obtain rfl : c = c' := funext fun k => (hcC k).trans (hcC' k).symm
  refine ⟨rfl, fun i i' hii' => Bool.eq_iff_iff.2 ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain ⟨k, p, hk, hs, hcyc, ht⟩ := hnC i hi
    obtain ⟨j, hj⟩ := P'.exists_arc_of_isChain hn' hc' hG hk hcyc
    exact hα'.negArcs_of_homotopic hii'.symm (hhom hn' hn hc' hc P' P hk hk hj hs)
      (hCn' hk hj ht)
  · obtain ⟨k, p, hk, hs, hcyc, ht⟩ := hnC' i' hi
    obtain ⟨j, hj⟩ := P.exists_arc_of_isChain hn hc hG hk hcyc
    exact hα.negArcs_of_homotopic hii' (hhom hn hn' hc hc' P P' hk hk hj hs) (hCn hk hj ht)

end SurfaceGluing

end Canon

end
