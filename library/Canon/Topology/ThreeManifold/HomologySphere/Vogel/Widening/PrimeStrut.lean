import Canon.Topology.ThreeManifold.HomologySphere.Vogel


noncomputable section

open JacobiDiagram (HalfEdge)

namespace VogelWidening.PrimeStrut

def vtx : HalfEdge (.twist 0) Empty → ℕ
  | .inner v _ => v
  | _ => 0

theorem vacuum_inner (e : HalfEdge (.twist 0) Empty) : ∃ v k, e = .inner v k := by
  rcases e with ⟨v, k⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩
  · exact ⟨v, k, rfl⟩
  · exact j.elim (fun i => i.elim0) (fun i => i.elim0)

theorem inner_ne_of_slot {a b : ℕ} {i j : Fin 3} (hij : i ≠ j) :
    (HalfEdge.inner a i : HalfEdge (.twist 0) Empty) ≠ .inner b j :=
  fun h => hij (HalfEdge.inner.inj h).2

theorem inner_ne_of_vertex {a b : ℕ} {i j : Fin 3} (hab : a ≠ b) :
    (HalfEdge.inner a i : HalfEdge (.twist 0) Empty) ≠ .inner b j :=
  fun h => hab (HalfEdge.inner.inj h).1

open Classical in
def thetaShape (D : JacobiDiagram (.twist 0) Empty) : ZMod 2 :=
  if D.ends.card = 6 ∧ ∀ e ∈ D.ends, vtx (D.pair e) ≠ vtx e then 1 else 0

theorem thetaShape_of_card_ne {D : JacobiDiagram (.twist 0) Empty} (hc : D.ends.card ≠ 6) :
    thetaShape D = 0 :=
  if_neg fun h => hc h.1

theorem pair_eq_comm (D : JacobiDiagram (.twist 0) Empty) {a b : HalfEdge (.twist 0) Empty} :
    D.pair a = b ↔ D.pair b = a :=
  ⟨fun h => by rw [← h, D.pair_pair], fun h => by rw [← h, D.pair_pair]⟩

theorem pair_mem (D : JacobiDiagram (.twist 0) Empty) {e : HalfEdge (.twist 0) Empty}
    (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  have h' := (D.pair_eq_self _).2 hn
  rw [D.pair_pair] at h'
  exact (D.pair_eq_self e).1 h'.symm he

theorem pair_ne (D : JacobiDiagram (.twist 0) Empty) {e : HalfEdge (.twist 0) Empty}
    (he : e ∈ D.ends) : D.pair e ≠ e :=
  fun h => (D.pair_eq_self e).1 h he

theorem pair_inj (D : JacobiDiagram (.twist 0) Empty) {a b : HalfEdge (.twist 0) Empty}
    (h : D.pair a = D.pair b) : a = b := by
  rw [← D.pair_pair a, h, D.pair_pair]

theorem mem_iff_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) Empty)}
    {D D' : JacobiDiagram (.twist 0) Empty} (h : JacobiDiagram.IsRelabel σ D D')
    (e : HalfEdge (.twist 0) Empty) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.injective.eq_iff]

theorem card_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) Empty)}
    {D D' : JacobiDiagram (.twist 0) Empty} (h : JacobiDiagram.IsRelabel σ D D') :
    D'.ends.card = D.ends.card := by
  have : D'.ends = D.ends.map σ.toEmbedding := by
    ext e
    rw [Finset.mem_map_equiv, ← mem_iff_of_isRelabel h, Equiv.apply_symm_apply]
  rw [this, Finset.card_map]

theorem thetaShape_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) Empty)}
    {D D' : JacobiDiagram (.twist 0) Empty} (h : JacobiDiagram.IsRelabel σ D D') {g : ℕ → ℕ}
    (hg : g.Injective) (hv : ∀ e, vtx (σ e) = g (vtx e)) : thetaShape D' = thetaShape D := by
  have hl : (∀ e ∈ D'.ends, vtx (D'.pair e) ≠ vtx e) ↔ ∀ e ∈ D.ends, vtx (D.pair e) ≠ vtx e := by
    rw [← σ.forall_congr_right]
    refine forall_congr' fun e => ?_
    rw [mem_iff_of_isRelabel h, h, hv, hv, hg.ne_iff]
  simp only [thetaShape, card_eq_of_isRelabel h, hl]

theorem thetaShape_eq_of_isIso {D D' : JacobiDiagram (.twist 0) Empty}
    (h : JacobiDiagram.IsIso D D') : thetaShape D' = thetaShape D := by
  obtain ⟨σ, hr, hvx, -⟩ := h
  choose g r hgr using hvx
  refine thetaShape_eq_of_isRelabel hr (g := g) (fun v v' hvv => ?_) fun e => ?_
  · have h1 := hgr v 0
    have h2 := hgr v' (r v - r v')
    rw [zero_add] at h1
    rw [sub_add_cancel, ← hvv, ← h1] at h2
    exact (HalfEdge.inner.inj (σ.injective h2)).1.symm
  · obtain ⟨v, k, rfl⟩ := vacuum_inner e
    rw [hgr]
    rfl

theorem vtx_swap {inst : DecidableEq (HalfEdge (.twist 0) Empty)} (v : ℕ)
    (e : HalfEdge (.twist 0) Empty) :
    vtx (Equiv.swap (HalfEdge.inner v 1) (HalfEdge.inner v 2) e) = vtx e := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rfl

theorem thetaShape_eq_of_isAS {D D' : JacobiDiagram (.twist 0) Empty}
    (h : JacobiDiagram.IsAS D D') : thetaShape D' = thetaShape D := by
  obtain ⟨v, -, hr⟩ := h
  exact thetaShape_eq_of_isRelabel hr (g := id) Function.injective_id (vtx_swap v)

theorem six_cases {D : JacobiDiagram (.twist 0) Empty} {u w : ℕ} (huw : u ≠ w)
    (h0 : D.pair (.inner u 0) = .inner w 0) (hc : D.ends.card = 6) :
    (∀ e ∈ D.ends, e = .inner u 0 ∨ e = .inner u 1 ∨ e = .inner u 2 ∨
      e = .inner w 0 ∨ e = .inner w 1 ∨ e = .inner w 2) ∧
    (D.pair (.inner u 1) = .inner u 2 ∨
      D.pair (.inner u 1) = .inner w 1 ∧ D.pair (.inner u 2) = .inner w 2 ∨
      D.pair (.inner u 1) = .inner w 2 ∧ D.pair (.inner u 2) = .inner w 1) := by
  have hu0 : HalfEdge.inner u 0 ∈ D.ends := by
    by_contra hn
    have h' := (D.pair_eq_self _).2 hn
    rw [h0] at h'
    exact huw (HalfEdge.inner.inj h').1.symm
  have hu : ∀ k, HalfEdge.inner u k ∈ D.ends := fun k => D.inner_mem u 0 k hu0
  have hw : ∀ k, HalfEdge.inner w k ∈ D.ends := fun k =>
    D.inner_mem w 0 k (h0 ▸ pair_mem D hu0)
  have hw0 : D.pair (.inner w 0) = .inner u 0 := by rw [← h0, D.pair_pair]
  have hS : ∀ e ∈ D.ends, e = .inner u 0 ∨ e = .inner u 1 ∨ e = .inner u 2 ∨
      e = .inner w 0 ∨ e = .inner w 1 ∨ e = .inner w 2 := by
    have hsub : ({.inner u 0, .inner u 1, .inner u 2, .inner w 0, .inner w 1, .inner w 2} :
        Finset (HalfEdge (.twist 0) Empty)) ⊆ D.ends := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hu _ | exact hw _
    have hcard : ({.inner u 0, .inner u 1, .inner u 2, .inner w 0, .inner w 1, .inner w 2} :
        Finset (HalfEdge (.twist 0) Empty)).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq,
          Fin.reduceEq, zero_ne_one, one_ne_zero, huw, and_false, and_true, and_self, or_self,
          not_false_eq_true]
    intro e he
    rw [← Finset.eq_of_subset_of_card_le hsub (hc.trans hcard.symm).le] at he
    simpa only [Finset.mem_insert, Finset.mem_singleton] using he
  refine ⟨hS, ?_⟩
  have nu0 : ∀ x, x ≠ HalfEdge.inner w 0 → D.pair x ≠ .inner u 0 := fun x hx h =>
    hx (by rw [← D.pair_pair x, h, h0])
  have nw0 : ∀ x, x ≠ HalfEdge.inner u 0 → D.pair x ≠ .inner w 0 := fun x hx h =>
    hx (by rw [← D.pair_pair x, h, hw0])
  rcases hS _ (pair_mem D (hu 1)) with h | h | h | h | h | h
  · exact absurd h (nu0 _ (inner_ne_of_vertex huw))
  · exact absurd h (pair_ne D (hu 1))
  · exact .inl h
  · exact absurd h (nw0 _ (inner_ne_of_slot (by decide)))
  · refine .inr (.inl ⟨h, ?_⟩)
    rcases hS _ (pair_mem D (hu 2)) with h' | h' | h' | h' | h' | h'
    · exact absurd h' (nu0 _ (inner_ne_of_vertex huw))
    · exact absurd (((pair_eq_comm D).1 h').symm.trans h) (inner_ne_of_vertex huw)
    · exact absurd h' (pair_ne D (hu 2))
    · exact absurd h' (nw0 _ (inner_ne_of_slot (by decide)))
    · exact absurd (pair_inj D (h.trans h'.symm)) (inner_ne_of_slot (by decide))
    · exact h'
  · refine .inr (.inr ⟨h, ?_⟩)
    rcases hS _ (pair_mem D (hu 2)) with h' | h' | h' | h' | h' | h'
    · exact absurd h' (nu0 _ (inner_ne_of_vertex huw))
    · exact absurd (((pair_eq_comm D).1 h').symm.trans h) (inner_ne_of_vertex huw)
    · exact absurd h' (pair_ne D (hu 2))
    · exact absurd h' (nw0 _ (inner_ne_of_slot (by decide)))
    · exact h'
    · exact absurd (pair_inj D (h.trans h'.symm)) (inner_ne_of_slot (by decide))

theorem thetaShape_of_six {D : JacobiDiagram (.twist 0) Empty} {u w : ℕ} (huw : u ≠ w)
    (h0 : D.pair (.inner u 0) = .inner w 0) (hc : D.ends.card = 6) :
    thetaShape D = if D.pair (.inner u 1) = .inner u 2 then 0 else 1 := by
  obtain ⟨hS, hcase⟩ := six_cases huw h0 hc
  have hw0 : D.pair (.inner w 0) = .inner u 0 := by rw [← h0, D.pair_pair]
  by_cases h12 : D.pair (.inner u 1) = .inner u 2
  · have hu1 : HalfEdge.inner u 1 ∈ D.ends := by
      by_contra hn
      have h' := (D.pair_eq_self _).2 hn
      rw [h12] at h'
      exact inner_ne_of_slot (by decide) h'
    rw [if_pos h12]
    unfold thetaShape
    exact if_neg fun h => h.2 _ hu1 (by rw [h12]; rfl)
  · rw [if_neg h12]
    unfold thetaShape
    refine if_pos ⟨hc, fun e he => ?_⟩
    have hcase' : D.pair (.inner u 1) = .inner w 1 ∧ D.pair (.inner u 2) = .inner w 2 ∨
        D.pair (.inner u 1) = .inner w 2 ∧ D.pair (.inner u 2) = .inner w 1 :=
      hcase.resolve_left h12
    rcases hS e he with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0]; exact huw.symm
    · rcases hcase' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact huw.symm
    · rcases hcase' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact huw.symm
    · rw [hw0]; exact huw
    · rcases hcase' with ⟨h, -⟩ | ⟨-, h⟩ <;> rw [(pair_eq_comm D).1 h] <;> exact huw
    · rcases hcase' with ⟨-, h⟩ | ⟨h, -⟩ <;> rw [(pair_eq_comm D).1 h] <;> exact huw

theorem ihx_step {inst : DecidableEq (HalfEdge (.twist 0) Empty)} {u w : ℕ} (huw : u ≠ w)
    {D D' : JacobiDiagram (.twist 0) Empty}
    (h : JacobiDiagram.IsRelabel (Equiv.swap (HalfEdge.inner u 1) (HalfEdge.inner u 2) *
      Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1)) D D')
    (h0 : D.pair (.inner u 0) = .inner w 0) :
    D'.pair (.inner u 0) = .inner w 0 ∧
      (D'.pair (.inner u 1) = .inner u 2 ↔ D.pair (.inner u 1) = .inner w 1) ∧
      (D'.pair (.inner u 1) = .inner w 1 ↔ D.pair (.inner u 2) = .inner w 1) := by
  set σ : Equiv.Perm (HalfEdge (.twist 0) Empty) :=
    Equiv.swap (HalfEdge.inner u 1) (HalfEdge.inner u 2) *
      Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) with hσ
  have s0 : σ (.inner u 0) = .inner u 0 := by
    rw [hσ]
    simp only [Fin.isValue, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      HalfEdge.inner.injEq, Fin.reduceEq, and_false, ↓reduceIte, huw, zero_ne_one, and_self]
  have sw0 : σ (.inner w 0) = .inner w 0 := by
    rw [hσ]
    simp only [Fin.isValue, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      HalfEdge.inner.injEq, huw.symm, Fin.reduceEq, and_self, ↓reduceIte, zero_ne_one, and_false]
  have s1 : σ (.inner u 1) = .inner u 2 := by
    rw [hσ]
    simp only [Fin.isValue, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      HalfEdge.inner.injEq, Fin.reduceEq, and_false, ↓reduceIte, huw, and_true]
  have s2 : σ (.inner u 2) = .inner w 1 := by
    rw [hσ]
    simp only [Fin.isValue, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_def, HalfEdge.inner.injEq, huw.symm, and_true, ↓reduceIte, Fin.reduceEq,
      and_self]
  have sw1 : σ (.inner w 1) = .inner u 1 := by
    rw [hσ]
    simp only [Fin.isValue, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
  have e0 := h (.inner u 0)
  rw [s0, h0, sw0] at e0
  have e1 := h (.inner w 1)
  rw [sw1] at e1
  refine ⟨e0, ?_, ?_⟩
  · rw [e1, pair_eq_comm D (a := .inner u 1)]
    exact ⟨fun hx => σ.injective (hx.trans s1.symm), fun hx => by rw [hx, s1]⟩
  · rw [e1, pair_eq_comm D (a := .inner u 2)]
    exact ⟨fun hx => σ.injective (hx.trans s2.symm), fun hx => by rw [hx, s2]⟩

theorem thetaShape_ihx {D₁ D₂ D₃ : JacobiDiagram (.twist 0) Empty}
    (h : JacobiDiagram.IsIHX D₁ D₂ D₃) :
    thetaShape D₁ + thetaShape D₂ + thetaShape D₃ = 0 := by
  obtain ⟨u, w, huw, h0, h12, h23⟩ := h
  obtain ⟨h0₂, a₂, b₂⟩ := ihx_step huw h12 h0
  obtain ⟨h0₃, a₃, -⟩ := ihx_step huw h23 h0₂
  have c₂ := card_eq_of_isRelabel h12
  have c₃ := card_eq_of_isRelabel h23
  by_cases hc : D₁.ends.card = 6
  · rw [thetaShape_of_six huw h0 hc, thetaShape_of_six huw h0₂ (c₂.trans hc),
      thetaShape_of_six huw h0₃ (c₃.trans (c₂.trans hc))]
    obtain ⟨-, hcase⟩ := six_cases huw h0 hc
    rcases hcase with hA | ⟨hB, hB'⟩ | ⟨hC', hC⟩
    · have nB : ¬ D₁.pair (.inner u 1) = .inner w 1 := fun h =>
        inner_ne_of_slot (by decide) (hA.symm.trans h)
      have nC : ¬ D₁.pair (.inner u 2) = .inner w 1 := fun h =>
        inner_ne_of_vertex huw (((pair_eq_comm D₁).1 hA).symm.trans h)
      rw [if_pos hA, if_neg (fun h => nB (a₂.1 h)), if_neg (fun h => nC (b₂.1 (a₃.1 h)))]
      decide
    · have nA : ¬ D₁.pair (.inner u 1) = .inner u 2 := fun h =>
        inner_ne_of_vertex huw (h.symm.trans hB)
      have nC : ¬ D₁.pair (.inner u 2) = .inner w 1 := fun h =>
        inner_ne_of_slot (by decide) (hB'.symm.trans h)
      rw [if_neg nA, if_pos (a₂.2 hB), if_neg (fun h => nC (b₂.1 (a₃.1 h)))]
      decide
    · have nA : ¬ D₁.pair (.inner u 1) = .inner u 2 := fun h =>
        inner_ne_of_vertex huw (h.symm.trans hC')
      have nB : ¬ D₁.pair (.inner u 1) = .inner w 1 := fun h =>
        inner_ne_of_slot (by decide) (h.symm.trans hC')
      rw [if_neg nA, if_neg (fun h => nB (a₂.1 h)), if_pos (a₃.2 (b₂.2 hC))]
      decide
  · rw [thetaShape_of_card_ne hc, thetaShape_of_card_ne (c₂.trans_ne hc),
      thetaShape_of_card_ne (c₃.trans_ne (c₂.trans_ne hc))]
    decide

theorem linearCombination_relator {g : JacobiDiagram (.twist 0) Empty →₀ ℤ}
    (h : JacobiDiagram.Relator ℤ true g) : Finsupp.linearCombination ℤ thetaShape g = 0 := by
  cases h with
  | @iso D D' h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, thetaShape_eq_of_isIso h, sub_self]
  | @as D D' _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, thetaShape_eq_of_isAS h]
    generalize thetaShape D = x
    revert x
    decide
  | @ihx D₁ D₂ D₃ _ h =>
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul]
    exact thetaShape_ihx h
  | @stu S T U h =>
    obtain ⟨v, j, -⟩ := h
    exact j.elim (fun i => i.elim0) (fun i => i.elim0)

theorem four_le_card {E : JacobiDiagram (.twist 0) Empty} (hE : E.ends.Nonempty) :
    4 ≤ E.ends.card := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨v, k, rfl⟩ := vacuum_inner e
  have hv : ∀ j, HalfEdge.inner v j ∈ E.ends := fun j => E.inner_mem v k j he
  by_contra hlt
  have hT : ∀ x ∈ E.ends, x = .inner v 0 ∨ x = .inner v 1 ∨ x = .inner v 2 := by
    have hsub : ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge (.twist 0) Empty)) ⊆
        E.ends := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hv _
    have hcard : ({.inner v 0, .inner v 1, .inner v 2} :
        Finset (HalfEdge (.twist 0) Empty)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq,
          zero_ne_one, Fin.reduceEq, and_false, or_self, not_false_eq_true]
    intro x hx
    rw [← Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; omega)] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases hT _ (pair_mem E (hv 0)) with h0 | h0 | h0
  · exact pair_ne E (hv 0) h0
  · rcases hT _ (pair_mem E (hv 2)) with h2 | h2 | h2
    · exact inner_ne_of_slot (by decide)
        (pair_inj E (h2.trans ((pair_eq_comm E).1 h0).symm))
    · exact inner_ne_of_slot (by decide) (pair_inj E (h2.trans h0.symm))
    · exact pair_ne E (hv 2) h2
  · rcases hT _ (pair_mem E (hv 1)) with h1 | h1 | h1
    · exact inner_ne_of_slot (by decide)
        (pair_inj E (h1.trans ((pair_eq_comm E).1 h0).symm))
    · exact pair_ne E (hv 1) h1
    · exact inner_ne_of_slot (by decide) (pair_inj E (h1.trans h0.symm))

theorem reach_vertex {Y : Type*} (D : JacobiDiagram (.twist 0) Y) (v : ℕ) (k k' : Fin 3) :
    Relation.ReflTransGen (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k')
      (.inner v k) (.inner v k') :=
  .single (Or.inr ⟨v, k, k', rfl, rfl⟩)

theorem reach_pair {Y : Type*} (D : JacobiDiagram (.twist 0) Y) (a : HalfEdge (.twist 0) Y) :
    Relation.ReflTransGen (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k')
      a (D.pair a) :=
  .single (Or.inl rfl)

theorem isConnected_of_reach {Y : Type*} (D : JacobiDiagram (.twist 0) Y)
    (b : HalfEdge (.twist 0) Y) (hb : b ∈ D.ends) (h : ∀ e ∈ D.ends, Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') b e) :
    D.IsConnected := by
  have hs : ∀ a c, Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') a c →
      Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') c a := by
    intro a c hac
    induction hac with
    | refl => exact .refl
    | tail _ hbc ih =>
      refine Relation.ReflTransGen.trans (.single ?_) ih
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · exact Or.inl (D.pair_pair _).symm
      · exact Or.inr ⟨v, k', k, rfl, rfl⟩
  exact ⟨⟨b, hb⟩, fun e he e' he' => (hs _ _ (h e he)).trans (h e' he')⟩

theorem theta_isConnected : JacobiDiagram.theta.IsConnected :=
  isConnected_of_reach _ (.inner 0 0)
    (by simp only [JacobiDiagram.theta, Fin.isValue, Finset.mem_insert, HalfEdge.inner.injEq,
      zero_ne_one, and_false, Fin.reduceEq, and_true, and_self, Finset.mem_singleton, or_self,
      or_false])
    fun e he => by
    simp only [JacobiDiagram.theta, Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact reach_vertex _ 0 0 _
      | exact (reach_pair _ (.inner 0 0)).trans (reach_vertex _ 1 0 _)

theorem thetaShape_theta : thetaShape JacobiDiagram.theta = 1 :=
  if_pos ⟨by decide, by decide⟩

theorem not_nonempty_algebra_rat_int : ¬ Nonempty (Algebra ℚ ℤ) := by
  rintro ⟨_⟩
  have h : algebraMap ℚ ℤ (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ ℤ) 2, ← map_mul]
    norm_num
  omega
