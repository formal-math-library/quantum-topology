import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Steps

/-!
# Distant slices commute in the bead calculus

A crossing, a minimum or a maximum changes a state only at its own points, so two slices that
share no point may be carried out in either order.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (μ : H →ₗ[k] k) {κ : Type u}

/-- The changes of a state at one slice, by the points below and above it. -/
inductive IsLocalStep : NamedLine → NamedLine → (BeadState k H → BeadState k H) → Prop
  /-- Beads on two points, which change places. -/
  | crossing (x y : ℕ × Bool) (g h : H) :
      IsLocalStep [x, y] [y, x] fun st => (st.put x g).put y h
  /-- A new arc. -/
  | cup {S' : NamedLine} {i j : ℕ} (c : H) (hS : S'.Perm [(i, true), (j, false)]) :
      IsLocalStep [] S' fun st => st.cup i j c
  /-- Two arcs joined. -/
  | join {S : NamedLine} {i j : ℕ} (c : H) (hS : S.Perm [(i, true), (j, false)]) :
      IsLocalStep S [] fun st => st.join μ i j c

variable {μ} {S S' K K' C : NamedLine} {T U : BeadState k H → BeadState k H} {st : BeadState k H}

lemma IsLocalStep.isWellFormed (hT : IsLocalStep μ S S' T) (hw : IsWellFormed (S ++ C) st)
    (hn : ((S' ++ C).map Prod.fst).Nodup) : IsWellFormed (S' ++ C) (T st) := by
  cases hT with
  | crossing x y g h => exact ((hw.put x g).put y h).of_perm (List.Perm.swap _ _ _)
  | @cup _ i j c hS =>
    have hn' := ((hS.append_right C).map Prod.fst).nodup_iff.1 hn
    simp only [List.cons_append, List.nil_append, List.map_cons, List.nodup_cons,
      List.mem_cons, not_or] at hn'
    exact (hw.cup hn'.1.2 hn'.2.1 hn'.1.1 c).of_perm (hS.append_right C).symm
  | @join _ i j c hS => exact (hw.of_perm (hS.append_right C)).join c

private lemma mem_fresh {i j : ℕ} {S' C : NamedLine} (hS : S'.Perm [(i, true), (j, false)])
    (hn : ((S' ++ C).map Prod.fst).Nodup) :
    i ∉ C.map Prod.fst ∧ j ∉ C.map Prod.fst ∧ i ≠ j := by
  have hn' := ((hS.append_right C).map Prod.fst).nodup_iff.1 hn
  simp only [List.cons_append, List.nil_append, List.map_cons, List.nodup_cons,
    List.mem_cons, not_or] at hn'
  exact ⟨hn'.1.2, hn'.2.1, hn'.1.1⟩

/-- Steps at separate places commute on the points above both. -/
theorem IsLocalStep.comm (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) (hT : IsLocalStep μ S S' T)
    (hU : IsLocalStep μ K K' U) (hw : IsWellFormed (S ++ (K ++ C)) st)
    (h₁ : ((S' ++ (K ++ C)).map Prod.fst).Nodup) (h₂ : ((K' ++ (S ++ C)).map Prod.fst).Nodup)
    (h₃ : ((S' ++ (K' ++ C)).map Prod.fst).Nodup) :
    AgreesOn (S' ++ (K' ++ C)) (U (T st)) (T (U st)) := by
  have hd := hw.nodup
  cases hT with
  | crossing x y g h =>
    have hx : x ∈ [x, y] ++ (K ++ C) := by simp
    have hy : y ∈ [x, y] ++ (K ++ C) := by simp
    cases hU with
    | crossing x' y' g' h' =>
      simp only [List.cons_append, List.nil_append, List.map_cons, List.nodup_cons,
        List.mem_cons, not_or] at hd
      refine AgreesOn.of_eq ?_
      change (((st.put x g).put y h).put x' g').put y' h' =
        (((st.put x' g').put y' h').put x g).put y h
      have hx' : x' ∈ [x, y] ++ ([x', y'] ++ C) := by simp
      have hy' : y' ∈ [x, y] ++ ([x', y'] ++ C) := by simp
      have e : ∀ {p q : ℕ × Bool}, p.1 ≠ q.1 → p ≠ q := fun h e => h (congrArg Prod.fst e)
      obtain ⟨⟨-, hxx', hxy', -⟩, ⟨hyx', hyy', -⟩, -⟩ := hd
      rw [put_comm ((hw.put x g)) hy hx' (e hyx'), put_comm hw hx hx' (e hxx'),
        put_comm (((hw.put x' g').put x g)) hy hy' (e hyy'),
        put_comm (hw.put x' g') hx hy' (e hxy')]
    | @cup _ i j c hS =>
      obtain ⟨hi, hj, -⟩ := mem_fresh hS h₂
      refine AgreesOn.of_eq ?_
      simp only [put, bead_cup hw hi hj hx, bead_cup (hw.bead x _) hi hj hy]
    | @join _ i j c hS =>
      have hp : ([x, y] ++ (K ++ C)).Perm ((i, true) :: (j, false) :: ([x, y] ++ C)) :=
        (List.perm_append_comm_assoc _ _ _).trans (hS.append_right _)
      have hw' := hw.of_perm hp
      have hperm : ([x, y] ++ C).Perm ([y, x] ++ ([] ++ C)) := List.Perm.swap _ _ _
      refine (AgreesOn.trans (st' := ((st.put x g).join μ i j c).put y h) ?_ ?_).symm.of_perm hperm
      · exact ((agreesOn_join_bead μ hw' (p := x) (by simp) c _).put
          ((hw'.join c).bead _ _) (p := y) (by simp) h)
      · exact agreesOn_join_bead μ (hw'.bead _ _) (by simp) c _
  | @cup _ i j c hS =>
    obtain ⟨hi, hj, -⟩ := mem_fresh hS h₁
    cases hU with
    | crossing x' y' g' h' =>
      refine AgreesOn.of_eq ?_
      simp only [put, bead_cup hw hi hj (p := x') (by simp),
        bead_cup (hw.bead x' _) hi hj (p := y') (by simp)]
    | @cup _ i' j' c' hS' =>
      have hp : (S' ++ (K' ++ C)).Perm ((i, true) :: (j, false) :: (i', true) :: (j',
          false) :: C) :=
        hS.append (hS'.append_right C)
      have hn := (hp.map Prod.fst).nodup_iff.1 h₃
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
      obtain ⟨⟨-, hii', hij', -⟩, ⟨hji', hjj', -⟩, -⟩ := hn
      exact AgreesOn.of_eq (cup_comm hii' hij' hji' hjj' c c')
    | @join _ i' j' c' hS' =>
      have hp : (K ++ C).Perm ((i', true) :: (j', false) :: C) := hS'.append_right C
      exact (agreesOn_join_cup μ (hw.of_perm hp) (fun e => hi ((hp.map _).mem_iff.2 e))
        (fun e => hj ((hp.map _).mem_iff.2 e)) c' c _).symm
  | @join _ i j c hS =>
    cases hU with
    | crossing x' y' g' h' =>
      have hw' := hw.of_perm (hS.append_right _)
      have hperm : ([x', y'] ++ C).Perm ([] ++ ([y', x'] ++ C)) := List.Perm.swap _ _ _
      refine (AgreesOn.trans (st' := ((st.put x' g').join μ i j c).put y' h') ?_ ?_).of_perm hperm
      · exact ((agreesOn_join_bead μ hw' (p := x') (by simp) c _).put
          ((hw'.join c).bead _ _) (p := y') (by simp) h')
      · exact agreesOn_join_bead μ (hw'.bead _ _) (by simp) c _
    | @cup _ i' j' c' hS' =>
      obtain ⟨hi, hj, -⟩ := mem_fresh hS' h₂
      have hp : (S ++ C).Perm ((i, true) :: (j, false) :: C) := hS.append_right C
      exact agreesOn_join_cup μ (hw.of_perm hp) (fun e => hi ((hp.map _).mem_iff.2 e))
        (fun e => hj ((hp.map _).mem_iff.2 e)) c c' _
    | @join _ i' j' c' hS' =>
      have hp : (S ++ (K ++ C)).Perm ((i, true) :: (j, false) :: (i', true) :: (j', false) :: C) :=
        hS.append (hS'.append_right C)
      exact agreesOn_join_join μ hμ (hw.of_perm hp) c c'

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) (μ)

/-- A slice is a sum of local steps, with any fresh names for the new points. -/
lemma exists_isLocalStep (g : Generator κ (NoCoupon κ)) (S : NamedLine)
    (hS : S.map Prod.snd = g.src.map Prod.snd) (p q : ℕ) (hpq : p ≠ q) :
    ∃ (S' : NamedLine) (s : Finset (H × H)) (T : H × H → BeadState k H → BeadState k H),
      S'.map Prod.snd = g.tgt.map Prod.snd ∧ (∀ e, IsLocalStep μ S S' (T e)) ∧
      (∀ C : NamedLine, ((S ++ C).map Prod.fst).Nodup → p ∉ C.map Prod.fst →
        q ∉ C.map Prod.fst → ((S' ++ C).map Prod.fst).Nodup) ∧
      (∀ n ∈ S'.map Prod.fst, n ∈ S.map Prod.fst ∨ n = p ∨ n = q) ∧
      ∀ (l r : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) (A B : NamedLine)
        (st : BeadState k H), A.length = l.length → IsWellFormed (A ++ (S ++ B)) st →
        p ∉ (A ++ (S ++ B)).map Prod.fst → q ∉ (A ++ (S ++ B)).map Prod.fst →
        value hv μ (⟨l, g, r⟩ :: w) (A ++ (S ++ B)) st =
          ∑ e ∈ s, value hv μ w (A ++ (S' ++ B)) (T e st) := by
  cases g with
  | crossing a b o =>
    simp only [Generator.src, List.map_cons, List.map_nil, List.map_eq_cons_iff,
      List.map_eq_nil_iff] at hS
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hS
    refine ⟨[y, x], crossingLegs hv o,
      fun e st => if o then (st.put x e.2).put y e.1 else (st.put x e.1).put y e.2,
      by simp [Generator.tgt, hx, hy], fun e => ?_, fun C hC _ _ => ?_, fun n hn => ?_,
      fun l r w A B st hA hw _ _ => ?_⟩
    · cases o <;> exact .crossing x y _ _
    · exact ((List.Perm.swap y x C).map _).nodup_iff.1 hC
    · exact Or.inl (by simpa [or_comm] using hn)
    · have hne : x ≠ y := fun e => by
        have h := hw.nodup
        simp [e, List.nodup_append] at h
      simp only [List.cons_append, List.nil_append, value_crossing hv μ a b o w hA]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [crossState_eq_put]
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [put_comm hw (p := y) (q := x) (by simp) (by simp) hne.symm]
      · rfl
  | cup a =>
    simp only [Generator.src, List.map_nil, List.map_eq_nil_iff] at hS
    subst hS
    refine ⟨[(p, a.2), (q, !a.2)], {(1, 1)}, fun _ => cupState hv a.2 p q,
      by simp [Generator.tgt, TangleEnd.flip], fun _ => ?_, fun C hC hp hq => ?_, fun n hn => ?_,
      fun l r w A B st hA hw hp hq => ?_⟩
    · unfold cupState
      cases a.2
      · exact .cup _ (List.Perm.swap _ _ _)
      · exact .cup _ (List.Perm.refl _)
    · simp only [List.nil_append] at hC
      simp only [List.cons_append, List.nil_append, List.map_cons, List.nodup_cons, List.mem_cons,
        not_or]
      exact ⟨⟨hpq, hp⟩, hq, hC⟩
    · exact Or.inr (by simpa using hn)
    · simp only [List.nil_append] at hw hp hq ⊢
      rw [value_cup hv μ a w hA hw hp hq hpq]
      simp
  | cap a =>
    simp only [Generator.src, List.map_cons, List.map_nil, List.map_eq_cons_iff,
      List.map_eq_nil_iff] at hS
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hS
    have hxy : y.2 = !x.2 := by simp [hx, hy, TangleEnd.flip]
    refine ⟨[], {(1, 1)}, fun _ => capState hv μ x y, rfl, fun _ => ?_,
      fun C hC _ _ => (List.nodup_cons.1 (List.nodup_cons.1 hC).2).2, fun n hn => by simp at hn,
      fun l r w A B st hA _ _ _ => ?_⟩
    · obtain ⟨x, xu⟩ := x
      obtain ⟨y, yu⟩ := y
      simp only at hxy
      subst hxy
      unfold capState
      cases xu
      · exact .join _ (List.Perm.swap _ _ _)
      · exact .join _ (List.Perm.refl _)
    · simp only [List.cons_append, List.nil_append, value_cap hv μ a w hA hxy]
      simp
  | coupon box => exact nomatch box

/-- Distant slices commute, the functional on the circles being cyclic. -/
theorem value_interchange (hμ : ∀ a b : H, μ (a * b) = μ (b * a))
    (g h : Generator κ (NoCoupon κ)) {l l₁ l₂ r r' r₁ r₂ : List (TangleEnd κ)}
    (w : List (Slice κ (NoCoupon κ))) {A M B S K : NamedLine} {st : BeadState k H}
    (hA : A.length = l.length) (hS : S.map Prod.snd = g.src.map Prod.snd)
    (hK : K.map Prod.snd = h.src.map Prod.snd)
    (e₁ : l₁.length = l.length + g.tgt.length + M.length)
    (e₂ : l₂.length = l.length + g.src.length + M.length)
    (hw : IsWellFormed (A ++ (S ++ (M ++ (K ++ B)))) st) :
    value hv μ (⟨l, g, r⟩ :: ⟨l₁, h, r₁⟩ :: w) (A ++ (S ++ (M ++ (K ++ B)))) st =
      value hv μ (⟨l₂, h, r₂⟩ :: ⟨l, g, r'⟩ :: w) (A ++ (S ++ (M ++ (K ++ B)))) st := by
  set L := A ++ (S ++ (M ++ (K ++ B))) with hL
  set n := freshName L with hn
  have hlt : ∀ {i : ℕ}, i ∈ L.map Prod.fst → i < n := fun hi => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    exact lt_freshName hp
  obtain ⟨S', s, T, hS', hT, hTn, hTm, hTv⟩ := exists_isLocalStep μ hv g S hS n (n + 1) (by omega)
  obtain ⟨K', s', U, hK', hU, hUn, hUm, hUv⟩ :=
    exists_isLocalStep μ hv h K hK (n + 2) (n + 3) (by omega)
  set C := A ++ (M ++ B) with hC
  have perm : ∀ X Y : NamedLine, (A ++ (X ++ (M ++ (Y ++ B)))).Perm (X ++ (Y ++ C)) := fun X Y =>
    (((List.perm_append_comm_assoc M Y B).append_left X).append_left A).trans
      ((List.perm_append_comm_assoc A X _).trans
        ((List.perm_append_comm_assoc A Y _).append_left X))
  have permSK : ∀ X Y : NamedLine, (X ++ (Y ++ C)).Perm (Y ++ (X ++ C)) := fun X Y =>
    List.perm_append_comm_assoc X Y C
  -- the names on the lines in between are below the fresh ones
  have hbound : ∀ {X : NamedLine}, (∀ i ∈ X.map Prod.fst, i ∈ L.map Prod.fst) →
      ∀ j, n ≤ j → j ∉ X.map Prod.fst := fun hX j hj hm => by
    have := hlt (hX j hm)
    omega
  have hmemC : ∀ i ∈ C.map Prod.fst, i ∈ L.map Prod.fst := fun i hi => by
    simp [hC, hL] at hi ⊢
    tauto
  have hnd₀ : ((S ++ (K ++ C)).map Prod.fst).Nodup := (hw.of_perm (perm S K)).nodup
  have hKC : ∀ j, n ≤ j → j ∉ (K ++ C).map Prod.fst := hbound fun i hi => by
    simp [hC, hL] at hi ⊢
    tauto
  have hSC : ∀ j, n ≤ j → j ∉ (S ++ C).map Prod.fst := hbound fun i hi => by
    simp [hC, hL] at hi ⊢
    tauto
  have h₁ := hTn (K ++ C) hnd₀ (hKC n le_rfl) (hKC (n + 1) (by omega))
  have h₂ := hUn (S ++ C) (((permSK S K).map _).nodup_iff.1 hnd₀) (hSC (n + 2) (by omega))
    (hSC (n + 3) (by omega))
  have hS'C : ∀ j, n + 2 ≤ j → j ∉ (S' ++ C).map Prod.fst := fun j hj hm => by
    rw [List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · rcases hTm j hm with hm | hm | hm
      · exact hSC j (by omega) (by simp [hm] at * )
      all_goals omega
    · exact hbound hmemC j (by omega) hm
  have h₃ : ((S' ++ (K' ++ C)).map Prod.fst).Nodup :=
    ((permSK S' K').map _).nodup_iff.2
      (hUn (S' ++ C) (((permSK S' K).map _).nodup_iff.1 h₁) (hS'C (n + 2) le_rfl)
        (hS'C (n + 3) (by omega)))
  have len : ∀ {X : NamedLine} {x : List (TangleEnd κ)}, X.map Prod.snd = x.map Prod.snd →
      X.length = x.length := fun e => by simpa using congrArg List.length e
  have hwT : ∀ e, IsWellFormed (A ++ (S' ++ (M ++ (K ++ B)))) (T e st) := fun e =>
    ((hT e).isWellFormed (hw.of_perm (perm S K)) h₁).of_perm (perm S' K).symm
  have hwU : ∀ e, IsWellFormed (A ++ (S ++ (M ++ (K' ++ B)))) (U e st) := fun e =>
    ((hU e).isWellFormed ((hw.of_perm (perm S K)).of_perm (permSK S K)) h₂).of_perm
      ((permSK K' S).trans (perm S K').symm)
  have hfresh : ∀ j, n ≤ j → j ∉ L.map Prod.fst := hbound fun i hi => hi
  have assoc : ∀ X Y : NamedLine, A ++ (X ++ (M ++ (Y ++ B))) = (A ++ (X ++ M)) ++ (Y ++ B) :=
    fun X Y => by simp
  have hlhs : value hv μ (⟨l, g, r⟩ :: ⟨l₁, h, r₁⟩ :: w) L st =
      ∑ e ∈ s, ∑ e' ∈ s', value hv μ w (A ++ (S' ++ (M ++ (K' ++ B)))) (U e' (T e st)) := by
    rw [hTv l r _ A _ st hA hw (hfresh n le_rfl) (hfresh (n + 1) (by omega))]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hj : ∀ j, n + 2 ≤ j → j ∉ (A ++ (S' ++ (M ++ (K ++ B)))).map Prod.fst := fun j hj hm => by
      have hm' := ((perm S' K).map Prod.fst).mem_iff.1 hm
      simp only [List.map_append, List.mem_append] at hm'
      rcases hm' with hm' | hm' | hm'
      · exact hS'C j hj (by simp [hm'])
      · exact hKC j (by omega) (by simp [hm'])
      · exact hS'C j hj (by simp [hm'])
    rw [assoc] at hj ⊢
    rw [hUv l₁ r₁ w _ B _ (by simp [e₁, hA, len hS', add_assoc]) (assoc S' K ▸ hwT e) (hj _ le_rfl)
      (hj _ (by omega))]
    simp only [List.append_assoc]
  have hrhs : value hv μ (⟨l₂, h, r₂⟩ :: ⟨l, g, r'⟩ :: w) L st =
      ∑ e' ∈ s', ∑ e ∈ s, value hv μ w (A ++ (S' ++ (M ++ (K' ++ B)))) (T e (U e' st)) := by
    have hf := hfresh
    rw [hL, assoc] at hf ⊢
    rw [hUv l₂ r₂ _ _ B st (by simp [e₂, hA, len hS, add_assoc]) (assoc S K ▸ hw) (hf _ (by omega))
      (hf _ (by omega))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [List.append_assoc]
    have hj : ∀ j, n ≤ j → j < n + 2 → j ∉ (A ++ (S ++ (M ++ (K' ++ B)))).map Prod.fst := by
      intro j hj hj' hm
      have hm' := ((perm S K').map Prod.fst).mem_iff.1 hm
      simp only [List.map_append, List.mem_append] at hm'
      rcases hm' with hm' | hm' | hm'
      · exact hSC j hj (by simp [hm'])
      · rcases hUm j hm' with hm' | hm' | hm'
        · exact hKC j hj (by simp [hm'])
        all_goals omega
      · exact hbound hmemC j hj hm'
    exact hTv l r' w A _ _ hA (hwU e) (hj _ le_rfl (by omega)) (hj _ (by omega) (by omega))
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => ?_
  have hUT := (hU e').isWellFormed
    (((hT e).isWellFormed (hw.of_perm (perm S K)) h₁).of_perm (permSK S' K))
    (((permSK S' K').map _).nodup_iff.1 h₃)
  exact (value_eq_of_agreesOn hv μ w (hUT.of_perm ((permSK K' S').trans (perm S' K').symm))
    (((hT e).comm hμ (hU e') (hw.of_perm (perm S K)) h₁ h₂ h₃).of_perm (perm S' K').symm)).symm

end Canon.BeadCalculus

end
