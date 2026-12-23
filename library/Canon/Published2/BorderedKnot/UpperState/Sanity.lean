import Canon.BorderedKnot.KauffmanState.Sanity
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Links2.BorderedKnot.Diagrams
import Canon.Published2.BorderedKnot.MarkedEdge.Sanity
import Canon.Published2.BorderedKnot.UpperState

/-!
# Tests of upper Kauffman states
-/

namespace Published2.BorderedKnotUpperStateTests

open _root_.Published2.BorderedKnot _root_.BorderedKnot
open _root_.BorderedKnot.KauffmanStateSanity Diagram

/-! ### Rows -/

/-- The ends of a row with one piece, and the place of this piece. -/
theorem row_data : ∀ {s : List Elementary}, s.countP (fun e => e ≠ Elementary.id) = 1 →
    1 ≤ pieceIndex s ∧ match pieceKind s with
      | .id => False
      | .max => simpleEnds s false = simpleEnds s true + 2 ∧ pieceIndex s ≤ simpleEnds s true + 1
      | .min => simpleEnds s true = simpleEnds s false + 2 ∧ pieceIndex s + 1 ≤ simpleEnds s true
      | _ => simpleEnds s true = simpleEnds s false ∧ pieceIndex s + 1 ≤ simpleEnds s true := by
  intro s
  have hid : ∀ s : List Elementary, s.countP (fun e => e ≠ Elementary.id) = 0 → ∀ b,
      simpleEnds s b = s.length := by
    intro s h b
    induction s with
    | nil => rfl
    | cons e s ih =>
      cases e <;> simp_all [simpleEnds, Elementary.ends]
      omega
  induction s with
  | nil => simp
  | cons e s ih =>
    intro h
    refine ⟨Nat.le_add_left 1 _, ?_⟩
    by_cases he : e = .id
    · subst he
      have h' : s.countP (fun e => e ≠ Elementary.id) = 1 := by simpa using h
      have hk : pieceKind (Elementary.id :: s) = pieceKind s := by simp [pieceKind]
      have hi : pieceIndex (Elementary.id :: s) = pieceIndex s + 1 := by
        simp [pieceIndex, List.findIdx_cons]
      have ht : ∀ b, simpleEnds (Elementary.id :: s) b = simpleEnds s b + 1 := fun b => by
        simp [simpleEnds, Elementary.ends]; omega
      rw [hk, hi, ht, ht]
      have := (ih h').2
      revert this
      split <;> intro h <;> first | exact h | omega
    · have h' : s.countP (fun e => e ≠ Elementary.id) = 0 := by
        simpa [List.countP_cons, he] using h
      have hk : pieceKind (e :: s) = e := by simp [pieceKind, he]
      have hi : pieceIndex (e :: s) = 1 := by simp [pieceIndex, List.findIdx_cons, he]
      have ht : ∀ b, simpleEnds (e :: s) b = e.ends b + s.length := fun b => by
        rw [← hid s h' b]; simp [simpleEnds]
      rw [hk, hi, ht, ht]
      cases e <;> simp_all [Elementary.ends] <;> omega

variable {D : MarkedSlicedDiagram} {j : ℕ}

theorem row_count {i : ℕ} (hi : i < D.word.length) :
    (Sliced.layer D.word i).countP (fun e => e ≠ Elementary.id) = 1 :=
  D.closed.2 _ (by
    unfold Sliced.layer
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi)

theorem ends_succ {i : ℕ} (hi : i < D.word.length) :
    simpleEnds (Sliced.layer D.word (i + 1)) true = simpleEnds (Sliced.layer D.word i) false := by
  rcases Nat.lt_or_ge (i + 1) D.word.length with h | h
  · exact (Sliced.simpleEnds_layer_succ D.closed.1 h).symm
  · rw [Sliced.simpleEnds_layer_last D.closed.1 (by omega : i + 1 = D.word.length)]
    unfold Sliced.layer
    rw [List.getD_eq_default _ _ h]
    rfl

/-! ### Regions -/

theorem upperRegionOf_pos {p : ℕ × ℕ}
    (h : p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true) (hj : p.1 ≤ j) :
    upperRegionOf D j p = Quot.mk _ ⟨⟨p, h⟩, hj⟩ :=
  dif_pos ⟨h, hj⟩

theorem mk_eq_upperRegionOf (p : {p : D.LineInterval // p.1.1 ≤ j}) :
    (Quot.mk _ p : UpperRegion D j) = upperRegionOf D j p.1.1 :=
  (upperRegionOf_pos p.1.2 p.2).symm

theorem upperRegionOf_neg {p : ℕ × ℕ}
    (h : ¬ ((p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true) ∧ p.1 ≤ j)) :
    upperRegionOf D j p = upperRegionOf D j (0, 0) :=
  (dif_neg h).trans (upperRegionOf_pos ⟨Nat.zero_le _, Nat.zero_le _⟩ (Nat.zero_le _)).symm

/-- Glued intervals of the upper diagram lie in one region. -/
theorem upperRegionOf_eq {p q : D.LineInterval} (h : D.IsGlued p q) (hq : q.1.1 ≤ j) :
    upperRegionOf D j p.1 = upperRegionOf D j q.1 := by
  have hp : p.1.1 ≤ j := by have := h.2.1; omega
  rw [upperRegionOf_pos p.2 hp, upperRegionOf_pos q.2 hq]
  exact Quot.sound h

/-- The two unbounded intervals of every line of the upper diagram lie in its unbounded region. -/
theorem upperRegionOf_outer : ∀ i ≤ j, i ≤ D.word.length →
    upperRegionOf D j (i, 0) = upperRegionOf D j (0, 0) ∧
      upperRegionOf D j (i, simpleEnds (Sliced.layer D.word i) true) = upperRegionOf D j (0, 0)
  | 0, _, _ => ⟨rfl, by rw [Sliced.simpleEnds_layer_zero D.closed.1]⟩
  | i + 1, hj, hi => by
    obtain ⟨h0, h1⟩ := upperRegionOf_outer i (by omega) (by omega)
    obtain ⟨hc, h⟩ := row_data (row_count (D := D) hi)
    have he := ends_succ (D := D) hi
    have key : ∀ t ≤ simpleEnds (Sliced.layer D.word i) true,
        ∀ t' ≤ simpleEnds (Sliced.layer D.word (i + 1)) true,
        (∃ u, u ≠ pieceIndex (Sliced.layer D.word i) ∧
        match pieceKind (Sliced.layer D.word i) with
        | .max => t' = u ∧ t = mergeInterval (pieceIndex (Sliced.layer D.word i)) u
        | .min => t = u ∧ t' = mergeInterval (pieceIndex (Sliced.layer D.word i)) u
        | _ => t = u ∧ t' = u) → upperRegionOf D j (i, t) = upperRegionOf D j (i + 1, t') :=
      fun t ht t' ht' hu => upperRegionOf_eq (p := ⟨(i, t), ⟨by omega, ht⟩⟩)
        (q := ⟨(i + 1, t'), ⟨hi, ht'⟩⟩) ⟨hi, rfl, hu⟩ hj
    rw [he] at key ⊢
    revert h key h1
    generalize simpleEnds (Sliced.layer D.word i) true = m,
      simpleEnds (Sliced.layer D.word i) false = m', pieceKind (Sliced.layer D.word i) = e
    revert hc
    generalize pieceIndex (Sliced.layer D.word i) = c
    intro hc h1 h key
    constructor
    · refine (key 0 (Nat.zero_le _) 0 (Nat.zero_le _) ⟨0, by omega, ?_⟩).symm.trans h0
      have hm : mergeInterval c 0 = 0 := by unfold mergeInterval; split_ifs <;> omega
      cases e <;> simp [hm]
    · refine (key m le_rfl m' le_rfl ?_).symm.trans h1
      cases e <;> simp only at h ⊢
      · exact ⟨m, by omega, rfl, h.1.symm⟩
      · exact ⟨m, by omega, rfl, h.1.symm⟩
      · exact ⟨m', by omega, rfl, by unfold mergeInterval; split_ifs <;> omega⟩
      · exact ⟨m, by omega, rfl, by unfold mergeInterval; split_ifs <;> omega⟩

/-- The region of the whole diagram that contains a region of the upper diagram. -/
def toRegion (D : MarkedSlicedDiagram) (j : ℕ) : UpperRegion D j → D.Region :=
  Quot.lift (fun p => Quot.mk _ p.1) fun _ _ h => Quot.sound h

theorem toRegion_regionOf {p : ℕ × ℕ} (hp : p.1 ≤ j) :
    toRegion D j (upperRegionOf D j p) = D.regionOf p := by
  by_cases h : p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true
  · rw [upperRegionOf_pos h hp, regionOf_pos h]; rfl
  · rw [upperRegionOf_neg fun h' => h h'.1, upperRegionOf_pos ⟨Nat.zero_le _, Nat.zero_le _⟩
      (Nat.zero_le _)]
    exact (dif_neg h : D.regionOf p = _).symm

/-! ### The line above the global minimum -/

theorem layer_last : Sliced.layer D.word (D.word.length - 1) = [.min] := by
  have h := (bridge_position D).2
  rw [List.getLast?_eq_getElem?] at h
  unfold Sliced.layer
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem upperRegionOf_last {p q : D.LineInterval} (h : D.IsGlued p q) :
    upperRegionOf D (D.word.length - 1) p.1 = upperRegionOf D (D.word.length - 1) q.1 := by
  rcases Nat.lt_or_ge (D.word.length - 1) q.1.1 with hq | hq
  · obtain ⟨hj, hq', t, ht, h⟩ := h
    have hp : p.1.1 = D.word.length - 1 := by omega
    have h2 : upperRegionOf D (D.word.length - 1) q.1 =
        upperRegionOf D (D.word.length - 1) (0, 0) := upperRegionOf_neg (by omega)
    obtain ⟨h0, h1⟩ := upperRegionOf_outer (D := D) (D.word.length - 1) le_rfl (Nat.sub_le _ _)
    have hb := p.2.2
    rw [hp, layer_last] at h hb ht
    rw [layer_last] at h1
    have ht' : p.1.2 = t ∧ t ≠ 1 := ⟨h.1, ht⟩
    have hb' : p.1.2 ≤ 2 := hb
    have hp' : p.1 = (D.word.length - 1, p.1.2) := Prod.ext hp rfl
    rw [h2, hp']
    obtain h | h : p.1.2 = 0 ∨ p.1.2 = 2 := by omega
    · rw [h, h0]
    · rw [h]; exact h1
  · exact upperRegionOf_eq h hq

theorem toRegion_bijective : Function.Bijective (toRegion D (D.word.length - 1)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨Quot.lift (fun p => upperRegionOf D _ p.1) fun _ _ h => upperRegionOf_last h, ?_, ?_⟩ <;>
    intro r <;> induction r using Quot.ind with | mk p => ?_
  · exact upperRegionOf_pos p.1.2 p.2
  · show toRegion D _ (upperRegionOf D _ p.1) = _
    rw [mk_eq_regionOf]
    rcases Nat.lt_or_ge (D.word.length - 1) p.1.1 with hq | hq
    · have hp : p.1 = (D.word.length, 0) := by
        have h1 := p.2.1
        have h2 := p.2.2
        have h3 : p.1.1 = D.word.length := by omega
        have h4 : Sliced.layer D.word D.word.length = [] := by
          unfold Sliced.layer; rw [List.getD_eq_default _ _ le_rfl]
        rw [h3, h4] at h2
        exact Prod.ext h3 (Nat.le_zero.1 h2)
      rw [upperRegionOf_neg (by omega), toRegion_regionOf (Nat.zero_le _), hp,
        ← toRegion_regionOf (j := D.word.length) (p := (D.word.length, 0)) le_rfl,
        (upperRegionOf_outer D.word.length le_rfl le_rfl).1, toRegion_regionOf (Nat.zero_le _)]
    · exact toRegion_regionOf hq

theorem toRegion_corner {i : ℕ} (hi : i < j) (q : Corner) :
    toRegion D j (upperCornerRegion D j i q) = D.cornerRegion i q := by
  cases q <;> exact toRegion_regionOf (by simp only; omega)

theorem crossingRows_lt {i : ℕ} (hi : i ∈ D.crossingRows) : i < D.word.length - 1 := by
  obtain ⟨h, h'⟩ := List.mem_filter.1 hi
  have := List.mem_range.1 h
  refine lt_of_le_of_ne (by omega) fun e => ?_
  rw [e, layer_last] at h'
  exact absurd h' (by decide)

theorem crossingRows_getD_lt (i : Fin D.numCrossings) :
    D.crossingRows.getD i 0 < D.word.length - 1 := by
  rw [List.getD_eq_getElem _ _ i.2]
  exact crossingRows_lt (List.getElem_mem _)

/-- Property. The conditions one by one: distinct crossings have their corners in distinct bounded
regions, the unbounded region meets no interval of `I`, and a bounded region either holds a corner
and meets no interval of `I`, or holds none and meets exactly one. -/
theorem isUpperKauffmanState_iff {κ : Fin (D.crossingRows.countP (· < j)) → Corner}
    {I : IdemState (simpleEnds (Sliced.layer D.word j) true)
      (simpleEnds (Sliced.layer D.word j) true / 2)} :
    IsUpperKauffmanState D j κ I ↔
      ((Function.Injective fun i : Fin _ => upperCornerRegion D j (D.crossingRows.getD i 0) (κ i)) ∧
        ∀ i : Fin _, upperCornerRegion D j (D.crossingRows.getD i 0) (κ i) ≠
          upperRegionOf D j (0, 0)) ∧
      (∀ t ∈ I.1, upperRegionOf D j (j, t) ≠ upperRegionOf D j (0, 0)) ∧
      ∀ r ≠ upperRegionOf D j (0, 0),
        ((∃ i : Fin _, upperCornerRegion D j (D.crossingRows.getD i 0) (κ i) = r) ∧
          ∀ t ∈ I.1, upperRegionOf D j (j, t) ≠ r) ∨
        ((∀ i : Fin _, upperCornerRegion D j (D.crossingRows.getD i 0) (κ i) ≠ r) ∧
          ∃! t, t ∈ I.1 ∧ upperRegionOf D j (j, t) = r) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2' := Set.injOn_univ.1 h2
    refine ⟨⟨fun i i' e => Sum.inl_injective (h2' e), fun i => h1 (Set.mem_univ (Sum.inl i))⟩,
      fun t ht => ?_, fun r hr => ?_⟩
    · exact h1 (Set.mem_univ (Sum.inr (⟨t, ht⟩ : I.1)))
    obtain ⟨i | t, -, rfl⟩ := h3 hr
    · exact .inl ⟨⟨i, rfl⟩, fun t ht e => Sum.inr_ne_inl (h2' (a₁ := .inr ⟨t, ht⟩) e)⟩
    · exact .inr ⟨fun i e => Sum.inl_ne_inr (h2' (a₁ := .inl i) e), t, ⟨t.2, rfl⟩, fun t' h' =>
        congrArg Subtype.val (Sum.inr_injective (h2' (a₁ := .inr ⟨t', h'.1⟩) (a₂ := .inr t) h'.2))⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, Set.injOn_univ.2 ?_, fun r hr => ?_⟩
    · rintro (i | t) -
      · exact h2 i
      · exact h3 t t.2
    · rintro (i | t) (i' | t') e
      · exact congrArg _ (h1 e)
      · rcases h4 _ (h3 t' t'.2) with h | h
        · exact (h.2 t' t'.2 rfl).elim
        · exact (h.1 i e).elim
      · rcases h4 _ (h3 t t.2) with h | h
        · exact (h.2 t t.2 rfl).elim
        · exact (h.1 i' e.symm).elim
      · rcases h4 _ (h3 t t.2) with h | h
        · exact (h.2 t t.2 rfl).elim
        · exact congrArg _ (Subtype.ext (h.2.unique ⟨t.2, rfl⟩ ⟨t'.2, e.symm⟩))
    · rcases h4 r hr with ⟨⟨i, hi⟩, -⟩ | ⟨-, t, ⟨ht, ht'⟩, -⟩
      · exact ⟨.inl i, Set.mem_univ _, hi⟩
      · exact ⟨.inr ⟨t, ht⟩, Set.mem_univ _, ht'⟩

/-- Link. On the line above the global minimum only one interval is bounded. The upper Kauffman
states there are the Kauffman states of the knot diagram together with this interval. -/
theorem isUpperKauffmanState_last {κ : Fin (D.crossingRows.countP (· < D.word.length - 1)) → Corner}
    {I : IdemState (simpleEnds (Sliced.layer D.word (D.word.length - 1)) true)
      (simpleEnds (Sliced.layer D.word (D.word.length - 1)) true / 2)} :
    IsUpperKauffmanState D (D.word.length - 1) κ I ↔
      I.1 = {1} ∧ D.IsKauffmanState (List.ofFn κ) := by
  have hcount : D.crossingRows.countP (· < D.word.length - 1) = D.numCrossings :=
    List.countP_eq_length.2 fun i hi => decide_eq_true (crossingRows_lt hi)
  have h0 : toRegion D (D.word.length - 1) (upperRegionOf D _ (0, 0)) = D.regionOf (0, 0) :=
    toRegion_regionOf (Nat.zero_le _)
  have h1 : toRegion D (D.word.length - 1) (upperRegionOf D _ (D.word.length - 1, 1)) =
    D.regionOf (D.word.length - 1, 1) := toRegion_regionOf le_rfl
  have hinj := (toRegion_bijective (D := D)).1
  have hsurj := (toRegion_bijective (D := D)).2
  have hq : ∀ i : Fin (D.crossingRows.countP (· < D.word.length - 1)),
      toRegion D _ (upperCornerRegion D (D.word.length - 1) (D.crossingRows.getD i 0) (κ i)) =
        D.cornerRegion (D.crossingRows.getD i 0) ((List.ofFn κ).getD i .north) := fun i => by
    rw [List.getD_eq_getElem _ _ (i.2.trans_eq List.length_ofFn.symm), List.getElem_ofFn]
    exact toRegion_corner (crossingRows_getD_lt (i.cast hcount)) _
  have hI : (∀ t ∈ I.1, upperRegionOf D (D.word.length - 1) (D.word.length - 1, t) ≠
      upperRegionOf D _ (0, 0)) ↔ I.1 = {1} := by
    obtain ⟨I, hI⟩ := I
    have hm : simpleEnds (Sliced.layer D.word (D.word.length - 1)) true = 2 := by
      rw [layer_last]; rfl
    obtain ⟨h0', h2⟩ := upperRegionOf_outer (D := D) (D.word.length - 1) le_rfl (Nat.sub_le _ _)
    rw [hm] at hI h2
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hI
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hc
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
      have := Finset.mem_range.1 (hs (Finset.mem_singleton_self t)); omega
    simp only [Finset.mem_singleton, forall_eq, Finset.singleton_inj]
    rcases ht with rfl | rfl | rfl
    · simp [h0']
    · refine iff_of_true (fun e => ?_) rfl
      exact BorderedKnotMarkedEdgeTests.outerRegion_ne_innerRegion
        (h0.symm.trans ((congrArg _ e.symm).trans h1))
    · simp [h2]
  rw [isUpperKauffmanState_iff, hI]
  constructor
  · rintro ⟨⟨h2, h3⟩, e, h4⟩
    rw [e] at h4
    refine ⟨e, (List.length_ofFn).trans hcount, fun i => ?_, fun r hr => ?_⟩
    · have hi := hq (i.cast hcount.symm)
      simp only [Fin.val_cast] at hi
      rw [← hi]
      rintro (e' | e')
      · exact h3 _ (hinj (e'.trans h0.symm))
      · rcases h4 _ (hI.2 e 1 (e ▸ Finset.mem_singleton_self 1)) with h' | h'
        · exact h'.2 1 (Finset.mem_singleton_self 1) rfl
        · exact h'.1 _ (hinj (e'.trans h1.symm))
    · obtain ⟨r, rfl⟩ := hsurj r
      have hr0 : r ≠ upperRegionOf D _ (0, 0) := fun e => hr (.inl (e ▸ h0))
      rcases h4 r hr0 with ⟨⟨i, hi⟩, -⟩ | ⟨-, t, ⟨ht, ht'⟩, -⟩
      · refine ⟨i.cast hcount, ?_, fun i' h' => ?_⟩
        · simp only [Fin.val_cast]
          rw [← hq, hi]
        · have := hq (i'.cast hcount.symm)
          simp only [Fin.val_cast] at this
          have := h2 (a₁ := i'.cast hcount.symm) (a₂ := i)
            (hinj (this.trans (h'.trans (congrArg _ hi.symm))))
          rw [← this]; rfl
      · rw [Finset.mem_singleton.1 ht] at ht'
        exact (hr (.inr (ht' ▸ h1))).elim
  · rintro ⟨e, hl, h2, h3⟩
    have hc : ∀ i : Fin _, toRegion D _ (upperCornerRegion D (D.word.length - 1)
        (D.crossingRows.getD i 0) (κ i)) ∉ D.markedRegions := fun i => by
      rw [hq i]; exact h2 (i.cast hcount)
    refine ⟨⟨fun i i' e => ?_, fun i e => ?_⟩, e, fun r hr => ?_⟩
    · obtain ⟨_, -, hu⟩ := h3 _ (hc i)
      have e1 := hu (i.cast hcount) (hq i).symm
      have e2 := hu (i'.cast hcount) ((hq i').symm.trans (congrArg _ e.symm))
      exact Fin.ext (congrArg (fun a : Fin D.numCrossings => a.val) (e1.trans e2.symm))
    · exact hc i (.inl ((congrArg _ e).trans h0))
    · rw [e]
      by_cases hr' : r = upperRegionOf D _ (D.word.length - 1, 1)
      · refine .inr ⟨fun i e => hc i (.inr ((congrArg _ (e.trans hr')).trans h1)), 1,
          ⟨Finset.mem_singleton_self 1, hr'.symm⟩, fun t ht => Finset.mem_singleton.1 ht.1⟩
      · refine .inl ⟨?_, fun t ht e => hr' ?_⟩
        · obtain ⟨i, hi, -⟩ := h3 (toRegion D _ r) (by
            rintro (e | e)
            · exact hr (hinj (e.trans h0.symm))
            · exact hr' (hinj (e.trans h1.symm)))
          exact ⟨i.cast hcount.symm, hinj ((hq _).trans hi)⟩
        · rw [← e, Finset.mem_singleton.1 ht]

/-! ### An upper diagram of the trefoil -/

theorem upperRegionOf_eq_of_glueCheck {p q : ℕ × ℕ} (h : glueCheck D.word p q = true)
    (hq : q.1 ≤ j) : upperRegionOf D j p = upperRegionOf D j q := by
  simp only [glueCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj, hq', hp', hq''⟩, hm⟩ := h
  refine upperRegionOf_eq (p := ⟨p, hj.le, hp'⟩) (q := ⟨q, by omega, hq''⟩) ⟨hj, hq', ?_⟩ hq
  revert hm
  split <;> intro hm <;> simp only [decide_eq_true_eq] at hm
  · next e => exact ⟨q.2, hm.1, by simp [e, hm.2]⟩
  · next e => exact ⟨p.2, hm.1, by simp [e, hm.2]⟩
  · next e e' =>
    refine ⟨p.2, hm.1, ?_⟩
    revert e e'
    cases pieceKind (Sliced.layer D.word p.1) <;> simp [hm.2]

/-- The number of a region of the part of the closure of `σ₁³` above its second crossing. -/
noncomputable def number (r : UpperRegion trefoil 3) : Fin 5 := regionEquiv (toRegion trefoil 3 r)

theorem number_regionOf {p : ℕ × ℕ} (h : p ∈ intervals trefoil.word) (hp : p.1 ≤ 3) :
    number (upperRegionOf trefoil 3 p) = label p := by
  rw [number, toRegion_regionOf hp, regionEquiv_regionOf p h]

theorem upperRegionOf_top {p : ℕ × ℕ} (h : p ∈ intervals trefoil.word) (hp : p.1 ≤ 3) :
    upperRegionOf trefoil 3 p = upperRegionOf trefoil 3 (top (label p)) := by
  have step : ∀ p ∈ intervals trefoil.word, p.1 ≤ 3 → (parent p).1 ≤ 3 := by decide +kernel
  rw [← (parent_step _ h).2.2]
  suffices ∀ n, (parent^[n] p ∈ intervals trefoil.word ∧ (parent^[n] p).1 ≤ 3) ∧
      upperRegionOf trefoil 3 p = upperRegionOf trefoil 3 (parent^[n] p) from (this 8).2
  intro n
  induction n with
  | zero => exact ⟨⟨h, hp⟩, rfl⟩
  | succ n ih =>
    obtain ⟨e, hm, -⟩ := parent_step _ ih.1.1
    rw [Function.iterate_succ_apply']
    refine ⟨⟨hm, step _ ih.1.1 ih.1.2⟩, ih.2.trans ?_⟩
    rcases e with e | e | e
    · rw [e]
    · exact upperRegionOf_eq_of_glueCheck e (step _ ih.1.1 ih.1.2)
    · exact (upperRegionOf_eq_of_glueCheck e ih.1.2).symm

theorem number_injective : Function.Injective number := by
  intro r r' h
  induction r using Quot.ind with | mk p => ?_
  induction r' using Quot.ind with | mk p' => ?_
  rw [mk_eq_upperRegionOf p, mk_eq_upperRegionOf p', number_regionOf (mem_intervals _) p.2,
    number_regionOf (mem_intervals _) p'.2] at h
  rw [mk_eq_upperRegionOf p, mk_eq_upperRegionOf p', upperRegionOf_top (mem_intervals _) p.2,
    upperRegionOf_top (mem_intervals _) p'.2, h]

/-- The number of the region at a corner of the first crossing. -/
def cornerNumber : Corner → Fin 5
  | .north => label (2, 1)
  | .south => label (3, 1)
  | .west => label (2, 0)
  | .east => label (2, 2)

theorem number_corner (q : Corner) : number (upperCornerRegion trefoil 3 2 q) = cornerNumber q := by
  cases q <;> exact number_regionOf (by decide) (by decide)

/-- Value. The part of the closure of `σ₁³` above its second crossing has one crossing and exactly
three upper Kauffman states. -/
theorem isUpperKauffmanState_trefoil (q : Corner) (I : IdemState 4 2) :
    IsUpperKauffmanState BorderedKnotExamples.trefoil 3 (fun _ => q) I ↔
      (q = .north ∧ I.1 = {1, 2}) ∨ (q = .south ∧ I.1 = {2, 3}) ∨ (q = .east ∧ I.1 = {1, 3}) := by
  have key : ∀ a : Corner, ∀ I ∈ (Finset.range 5).powersetCard 2,
      (cornerNumber a ≠ 0 ∧ (∀ t ∈ I, label (3, t) ≠ 0) ∧ ∀ r : Fin 5, r ≠ 0 → r ≠ 4 →
        (cornerNumber a = r ∧ ∀ t ∈ I, label (3, t) ≠ r) ∨
        (cornerNumber a ≠ r ∧ ∃ t ∈ I, label (3, t) = r ∧ ∀ t' ∈ I, label (3, t') = r → t' = t)) ↔
      (a = .north ∧ I = {1, 2}) ∨ (a = .south ∧ I = {2, 3}) ∨ (a = .east ∧ I = {1, 3}) := by
    decide +kernel
  have h0 : number (upperRegionOf trefoil 3 (0, 0)) = 0 := number_regionOf (by decide) (by decide)
  have hI : ∀ t ∈ I.1, number (upperRegionOf trefoil 3 (3, t)) = label (3, t) := fun t ht => by
    have h1 : ∀ t ∈ Finset.range 5, (3, t) ∈ intervals trefoil.word := by decide
    exact number_regionOf (h1 t ((Finset.mem_powersetCard.1 I.2).1 ht)) le_rfl
  have hr4 : ∀ r, number r ≠ 4 := fun r => by
    induction r using Quot.ind with | mk p => ?_
    have h1 : ∀ p ∈ intervals trefoil.word, p.1 ≤ 3 → label p ≠ 4 := by decide +kernel
    rw [mk_eq_upperRegionOf p, number_regionOf (mem_intervals _) p.2]
    exact h1 _ (mem_intervals _) p.2
  have hs : ∀ n : Fin 5, n ≠ 4 → ∃ r, number r = n := fun n hn =>
    ⟨upperRegionOf trefoil 3 (top n), by revert n; decide⟩
  have hc : ∀ i : Fin 1, number (upperCornerRegion trefoil 3 (trefoil.crossingRows.getD i 0) q) =
      cornerNumber q := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact number_corner q
  refine Iff.trans (isUpperKauffmanState_iff (D := trefoil) (j := 3) (κ := fun _ => q) (I := I)) ?_
  rw [← key q I.1 I.2]
  constructor
  · rintro ⟨⟨-, h2⟩, h3, h4⟩
    refine ⟨fun e => h2 (0 : Fin 1) (number_injective ((hc 0).trans (e.trans h0.symm))), fun t ht e => h3 t ht
      (number_injective ((hI t ht).trans (e.trans h0.symm))), fun n hn hn' => ?_⟩
    obtain ⟨r, rfl⟩ := hs n hn'
    rcases h4 r (fun e => hn (e ▸ h0)) with ⟨⟨i, hi⟩, h'⟩ | ⟨h', t, ⟨ht, ht'⟩, hu⟩
    · exact .inl ⟨(hc i).symm.trans (congrArg _ hi), fun t ht e => h' t ht (number_injective
        ((hI t ht).trans e))⟩
    · exact .inr ⟨fun e => h' (0 : Fin 1) (number_injective ((hc 0).trans e)), t, ht,
        (hI t ht).symm.trans (congrArg _ ht'), fun t' h1 h2 => hu t' ⟨h1,
        number_injective ((hI t' h1).trans h2)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i i' _ => Subsingleton.elim (α := Fin 1) _ _, fun i e => ?_⟩, fun t ht e => ?_,
      fun r hr => ?_⟩
    · exact h1 ((hc i).symm.trans ((congrArg _ e).trans h0))
    · exact h2 t ht ((hI t ht).symm.trans ((congrArg _ e).trans h0))
    · rcases h3 (number r) (fun e => hr (number_injective (e.trans h0.symm))) (hr4 r) with
        ⟨e, h'⟩ | ⟨e, t, ht, ht', hu⟩
      · exact .inl ⟨⟨(0 : Fin 1), number_injective ((hc 0).trans e)⟩,
          fun t ht e' => h' t ht ((hI t ht).symm.trans (congrArg _ e'))⟩
      · exact .inr ⟨fun i e' => e ((hc i).symm.trans (congrArg _ e')), t,
          ⟨ht, number_injective ((hI t ht).trans ht')⟩,
          fun t' h' => hu t' h'.1 ((hI t' h'.1).symm.trans (congrArg _ h'.2))⟩

end Published2.BorderedKnotUpperStateTests
