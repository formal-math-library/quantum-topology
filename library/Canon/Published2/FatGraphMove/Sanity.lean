import Canon.Lemmas.Links2.FatGraph.Move
import Canon.Lemmas.Perm.CycleCount
import Canon.Published2.FatGraphMove

/-!
# Tests for the moves on fat graphs

* Contracting an edge keeps the plaquettes with their marks, and the Euler characteristic.
* Contracting the new edge of an expansion gives the old fat graph back.
* Sliding keeps the Euler characteristic, and the marks of the links that slide. A single link can
  slide.
* The cyclic orders after a contraction and a slide of three edges between two vertices in the
  plane.
-/

namespace Published2.FatGraphMoveSanity

open Equiv Equiv.Perm FatGraphMove
open scoped Classical

variable {V L : Type*} (Γ : FatGraph V L)

section Contract

variable {e : L} (he : Γ.source e ≠ Γ.target e)

private theorem facePerm_contract (i : {i : L // ¬ (i = e ∨ i = Γ.reverse e)}) :
    ((contract Γ e he).facePerm i : L) = Γ.reverse (Γ.joinNext e i) := rfl

private theorem sameCycle_contract_iff (i j : {i : L // ¬ (i = e ∨ i = Γ.reverse e)}) :
    (contract Γ e he).facePerm.SameCycle i j ↔ Γ.facePerm.SameCycle i.1 j.1 := by
  have := Γ.finite_links
  refine CombinatorialMapB.sameCycle_iff_of_firstReturn Γ.facePerm (contract Γ e he).facePerm
    Subtype.val Subtype.val_injective (fun i => ?_) i j
  rw [facePerm_contract]
  have hr (j) : Γ.facePerm j = Γ.reverse (Γ.next j) := rfl
  by_cases h : Γ.next i = e
  · rw [Γ.joinNext_apply_of_next_eq i.2 h]
    split_ifs with h'
    · refine ⟨2, ?_, fun m hm => ?_⟩
      · simp [hr, h, h', Γ.reverse_reverse]
      · interval_cases m <;> simp [hr, h, h', Γ.reverse_reverse]
    · refine ⟨1, ?_, fun m hm => ?_⟩
      · simp [hr, h]
      · interval_cases m; simp [hr, h]
  · by_cases h2 : Γ.next i = Γ.reverse e
    · rw [Γ.joinNext_apply_of_next_eq_reverse i.2 h2]
      split_ifs with h'
      · refine ⟨2, ?_, fun m hm => ?_⟩
        · simp [hr, h2, h', Γ.reverse_reverse]
        · interval_cases m <;> simp [hr, h2, h', Γ.reverse_reverse]
      · refine ⟨1, ?_, fun m hm => ?_⟩
        · simp [hr, h2, Γ.reverse_reverse]
        · interval_cases m; simp [hr, h2, Γ.reverse_reverse]
    · rw [Γ.joinNext_apply_of_ne i.2 h h2]
      exact ⟨0, by simp [hr], by simp⟩

private theorem mem_marked_iff_of_sameCycle {V L : Type*} (Γ : FatGraph V L) {i j : L}
    (h : Γ.facePerm.SameCycle i j) : i ∈ Γ.marked ↔ j ∈ Γ.marked :=
  h.rel_of_forall_rel_apply (r := fun i j => i ∈ Γ.marked ↔ j ∈ Γ.marked)
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ fun i => (Γ.marked_face i).symm

private theorem plaquetteOf_mem_iff {V L : Type*} (Γ : FatGraph V L) (i : L) :
    Γ.plaquetteOf i ∈ Γ.markedPlaquette ↔ i ∈ Γ.marked :=
  ⟨fun ⟨_, hj, h⟩ => (mem_marked_iff_of_sameCycle Γ (Quotient.exact h)).1 hj,
    fun h => ⟨i, h, rfl⟩⟩

private theorem forall_target_contract_ne_iff {x : {x : V // x ≠ Γ.source e}}
    (hx : x.1 = Γ.target e) : (∀ i, (contract Γ e he).target i ≠ x) ↔
      Γ.next e = e ∧ Γ.next (Γ.reverse e) = Γ.reverse e := by
  rw [← Γ.forall_ite_target_ne_iff he, Subtype.forall]
  exact forall₂_congr fun i hi => not_congr (Subtype.ext_iff.trans (by rw [hx]; rfl))

/-- **Contraction keeps the plaquettes** and their marks. -/
theorem exists_plaquette_equiv :
    ∃ f : (contract Γ e he).Plaquette ≃ Γ.Plaquette,
      (∀ i, f ((contract Γ e he).plaquetteOf i) = Γ.plaquetteOf i.1) ∧
        ∀ p, f p ∈ Γ.markedPlaquette ↔ p ∈ (contract Γ e he).markedPlaquette := by
  have hx (x : {x // ∀ i, (contract Γ e he).target i ≠ x}) (h : x.1.1 ≠ Γ.target e) (i : L) :
      Γ.target i ≠ x.1.1 := by
    intro hi
    refine x.2 ⟨i, ?_⟩ (Subtype.ext ((if_neg fun h' => x.1.2 (hi.symm.trans h')).trans hi))
    rintro (rfl | rfl)
    exacts [h hi.symm, x.1.2 hi.symm]
  let F : (contract Γ e he).Plaquette → Γ.Plaquette :=
    Sum.elim (Quotient.lift (fun i => Γ.plaquetteOf i.1) fun i j h => congrArg Sum.inl
      (Quotient.sound ((sameCycle_contract_iff Γ he i j).1 h)))
      fun x => if h : x.1.1 = Γ.target e then Γ.plaquetteOf e else .inr ⟨x.1.1, hx x h⟩
  have halone {x : {x // ∀ i, (contract Γ e he).target i ≠ x}} (h : x.1.1 = Γ.target e) (i : L)
      (hi : Γ.plaquetteOf i = Γ.plaquetteOf e) : i = e ∨ i = Γ.reverse e := by
    obtain ⟨h1, h2⟩ := (forall_target_contract_ne_iff Γ he h).1 x.2
    refine (SameCycle.rel_of_forall_rel_apply
      (r := fun i j => (i = e ∨ i = Γ.reverse e) ↔ (j = e ∨ j = Γ.reverse e))
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun j => ?_)
      (Quotient.exact (Sum.inl.inj hi))).2 (.inl rfl)
    change _ ↔ Γ.reverse (Γ.next j) = e ∨ Γ.reverse (Γ.next j) = Γ.reverse e
    rw [Γ.reverse_eq_or_eq_iff, ← Γ.next.injective.eq_iff (b := e), h1,
      ← Γ.next.injective.eq_iff (b := Γ.reverse e), h2]
  have hφ (k : L) : Γ.plaquetteOf (Γ.reverse (Γ.next k)) = Γ.plaquetteOf k :=
    congrArg Sum.inl (Quotient.sound (sameCycle_apply_left.2 (.refl _ _)))
  have hS {k : L} (hk : k = e ∨ k = Γ.reverse e) (h : Γ.next k ≠ k) :
      ¬ (Γ.reverse (Γ.next k) = e ∨ Γ.reverse (Γ.next k) = Γ.reverse e) := by
    rw [Γ.reverse_eq_or_eq_iff]
    rintro (h' | h') <;> rcases hk with rfl | rfl
    exacts [h h', he ((Γ.target_next _).symm.trans (congrArg Γ.target h')),
      he ((congrArg Γ.target h').symm.trans (Γ.target_next _)), h h']
  have hF1 (x : {x // ∀ i, (contract Γ e he).target i ≠ x}) (h : x.1.1 = Γ.target e) :
      F (.inr x) = Γ.plaquetteOf e := dif_pos h
  have hF2 (x : {x // ∀ i, (contract Γ e he).target i ≠ x}) (h : x.1.1 ≠ Γ.target e) :
      F (.inr x) = .inr ⟨x.1.1, hx x h⟩ := dif_neg h
  have hF3 (i) (x) : F ((contract Γ e he).plaquetteOf i) ≠ F (.inr x) := fun h => by
    by_cases hx' : x.1.1 = Γ.target e
    · exact i.2 (halone hx' _ (h.trans (hF1 x hx')))
    · exact Sum.inl_ne_inr (h.trans (hF2 x hx'))
  have hF : Function.Bijective F := by
    constructor
    · rintro (p | x) (q | y) h
      · induction p using Quotient.inductionOn with
        | _ i =>
        induction q using Quotient.inductionOn with
        | _ j =>
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_contract_iff Γ he i j).2
          (Quotient.exact (Sum.inl.inj h))))
      · induction p using Quotient.inductionOn with
        | _ i => exact (hF3 i y h).elim
      · induction q using Quotient.inductionOn with
        | _ i => exact (hF3 i x h.symm).elim
      · by_cases hx' : x.1.1 = Γ.target e
        · by_cases hy : y.1.1 = Γ.target e
          · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (hx'.trans hy.symm)))
          · exact (Sum.inl_ne_inr ((hF1 x hx').symm.trans (h.trans (hF2 y hy)))).elim
        · by_cases hy : y.1.1 = Γ.target e
          · exact (Sum.inl_ne_inr ((hF1 y hy).symm.trans (h.symm.trans (hF2 x hx')))).elim
          · have h' := Sum.inr.inj ((hF2 x hx').symm.trans (h.trans (hF2 y hy)))
            exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Subtype.mk.inj h')))
    · rintro (p | x)
      · induction p using Quotient.inductionOn with
        | _ k =>
        by_cases hk : k = e ∨ k = Γ.reverse e
        · by_cases h1 : Γ.next k = k
          · by_cases h2 : Γ.next (Γ.reverse k) = Γ.reverse k
            · have h3 : Γ.next e = e ∧ Γ.next (Γ.reverse e) = Γ.reverse e := by
                rcases hk with rfl | rfl
                exacts [⟨h1, h2⟩, ⟨by rwa [Γ.reverse_reverse] at h2, h1⟩]
              refine ⟨.inr ⟨⟨Γ.target e, he.symm⟩, (forall_target_contract_ne_iff Γ he rfl).2 h3⟩,
                (hF1 _ rfl).trans ?_⟩
              rcases hk with rfl | rfl
              exacts [rfl, (hφ e).symm.trans (congrArg (fun i => Γ.plaquetteOf (Γ.reverse i)) h3.1)]
            · have hk' : Γ.reverse k = e ∨ Γ.reverse k = Γ.reverse e :=
                Γ.reverse_eq_or_eq_iff.2 hk
              refine ⟨(contract Γ e he).plaquetteOf ⟨_, hS hk' h2⟩, (hφ _).trans ?_⟩
              exact (congrArg (fun i => Γ.plaquetteOf (Γ.reverse i)) h1).symm.trans (hφ k)
          · exact ⟨(contract Γ e he).plaquetteOf ⟨_, hS hk h1⟩, hφ k⟩
        · exact ⟨(contract Γ e he).plaquetteOf ⟨k, hk⟩, rfl⟩
      · have h1 : x.1 ≠ Γ.source e := fun h => x.2 _ h.symm
        have h2 : x.1 ≠ Γ.target e := fun h => x.2 _ h.symm
        refine ⟨.inr ⟨⟨x.1, h1⟩, fun i h => ?_⟩, hF2 ⟨⟨x.1, h1⟩, _⟩ h2⟩
        have h3 : (if Γ.target i = Γ.source e then Γ.target e else Γ.target i) = x.1 :=
          congrArg Subtype.val h
        split_ifs at h3
        exacts [h2 h3.symm, x.2 _ h3]
  refine ⟨Equiv.ofBijective F hF, fun i => rfl, ?_⟩
  rintro (p | x)
  · induction p using Quotient.inductionOn with
    | _ i => exact (plaquetteOf_mem_iff Γ i.1).trans (plaquetteOf_mem_iff (contract Γ e he) i).symm
  · change F (.inr x) ∈ _ ↔ x.1 ∈ (contract Γ e he).markedVertices
    by_cases h : x.1.1 = Γ.target e
    · rw [hF1 x h, plaquetteOf_mem_iff]
      have h1 : x.1.1 ∉ Γ.markedVertices := fun h1 => Γ.target_ne_markedVertices e _ h1 h.symm
      exact ⟨fun h2 => .inr ⟨h, h2, (forall_target_contract_ne_iff Γ he h).1 x.2⟩,
        fun h2 => (h2.resolve_left h1).2.1⟩
    · rw [hF2 x h]
      exact ⟨.inl, fun h1 => h1.resolve_right fun h2 => h h2.1⟩

/-- **Contraction keeps the surface.** -/
theorem eulerChar_contract : (contract Γ e he).eulerChar = Γ.eulerChar := by
  have := Γ.finite_links
  have := Γ.finite_vertices
  obtain ⟨f, -⟩ := exists_plaquette_equiv Γ he
  have h1 : Nat.card {x : V // x ≠ Γ.source e} + 1 = Nat.card V := by
    have h := Set.ncard_add_ncard_compl {Γ.source e}
    rwa [Set.ncard_singleton, add_comm] at h
  have h2 : Nat.card {i : L // ¬ (i = e ∨ i = Γ.reverse e)} + 2 = Nat.card L := by
    have h := Set.ncard_add_ncard_compl {e, Γ.reverse e}
    rwa [Set.ncard_pair (Γ.reverse_ne e).symm, add_comm] at h
  rw [FatGraph.eulerChar, FatGraph.eulerChar, Nat.card_congr f, ← h1, ← h2,
    Nat.add_div_right _ two_pos]
  push_cast
  ring

end Contract

/-- The fat graphs `Γ` and `Δ` differ only in the names of the vertices and links. -/
def IsIso {V W L K : Type*} (Γ : FatGraph V L) (Δ : FatGraph W K) : Prop :=
  ∃ (f : V ≃ W) (g : L ≃ K), (∀ i, g (Γ.reverse i) = Δ.reverse (g i)) ∧
    (∀ i, f (Γ.target i) = Δ.target (g i)) ∧ (∀ i, g (Γ.next i) = Δ.next (g i)) ∧
    (∀ i, i ∈ Γ.marked ↔ g i ∈ Δ.marked) ∧ ∀ x, x ∈ Γ.markedVertices ↔ f x ∈ Δ.markedVertices

/-- **Contraction undoes an expansion.** -/
theorem isIso_contract_expand {a b : L} (hab : Γ.target a = Γ.target b) :
    IsIso Γ (contract (expand Γ a b hab) (.inr true) (Option.some_ne_none _)) := by
  have hsrc : (expand Γ a b hab).source (.inr true) = some (Γ.target a) := rfl
  refine ⟨⟨fun x => ⟨if x = Γ.target a then none else some x, ?_⟩, fun x => x.1.getD (Γ.target a),
    fun x => ?_, fun x => Subtype.ext ?_⟩, Equiv.ofBijective (fun i => ⟨.inl i, by simp [expand]⟩)
    ⟨fun i j h => Sum.inl_injective (congrArg Subtype.val h), ?_⟩, fun i => rfl, fun i => ?_,
    fun i => ?_, fun i => Iff.rfl, fun x => ?_⟩
  · rw [hsrc]
    split_ifs with h <;> simp [h]
  · dsimp only
    split_ifs with h <;> simp [h]
  · rcases x with ⟨_ | x, hx⟩
    · exact if_pos rfl
    · exact if_neg fun h => hx (hsrc ▸ congrArg some h)
  · rintro ⟨i | s | s, hi⟩
    exacts [⟨i, rfl⟩, (hi (.inr rfl)).elim, (hi (.inl rfl)).elim]
  · have := Γ.finite_links
    have ht : (expand Γ a b hab).target (.inl i) =
        if i ∈ Γ.next.arc a b then none else some (Γ.target i) := rfl
    refine Subtype.ext (Eq.trans (b := if Γ.target i = Γ.target a then none else some (Γ.target i))
      rfl ?_)
    by_cases hi : i ∈ Γ.next.arc a b
    · rw [if_pos hi] at ht
      have h := Γ.target_eq_of_sameCycle (sameCycle_of_mem_arc _ (Γ.sameCycle a b hab) hi)
      rw [if_pos (h.symm.trans hab.symm)]
      exact ((if_neg fun h' => Option.some_ne_none _ ((h'.trans hsrc).symm.trans ht)).trans ht).symm
    · rw [if_neg hi] at ht
      split_ifs with h
      · exact (if_pos (ht.trans ((congrArg some h).trans hsrc.symm))).symm
      · exact ((if_neg fun h' => h (Option.some.inj (ht.symm.trans (h'.trans hsrc)))).trans ht).symm
  · refine Subtype.ext (Eq.trans (b := .inl (Γ.next i)) rfl ?_)
    change _ = (expand Γ a b hab).joinNext (.inr true) (.inl i)
    have hi : ¬ (Sum.inl i = Sum.inr true ∨ Sum.inl i = (expand Γ a b hab).reverse (.inr true)) :=
      by simp [expand]
    by_cases hb : i = b
    · subst hb
      rw [FatGraph.joinNext_apply_of_next_eq _ hi Γ.expandNext_inl_right]
      rcases eq_or_ne a i with rfl | ha
      · exact (Γ.expandNext_inr_true.symm).trans (if_pos Γ.expandNext_self_inr_false).symm
      · have h := Γ.expandNext_inr_false ha
        exact h.symm.trans (if_neg fun h' => Sum.inl_ne_inr (h.symm.trans h')).symm
    · by_cases ha : i = a
      · subst ha
        rw [FatGraph.joinNext_apply_of_next_eq_reverse _ hi (Γ.expandNext_inl_left hb)]
        have h : Γ.expandNext i b (.inr true) = _ := Γ.expandNext_inr_true
        exact h.symm.trans (if_neg fun h' => Sum.inl_ne_inr (h.symm.trans h')).symm
      · have h := Γ.expandNext_inl_of_ne ha hb
        exact (FatGraph.joinNext_apply_of_ne _ hi (fun h' => Sum.inl_ne_inr (h.symm.trans h'))
          fun h' => Sum.inl_ne_inr (h.symm.trans h')).trans h |>.symm
  · have h : Γ.expandNext a b (.inr true) = _ := Γ.expandNext_inr_true
    change x ∈ Γ.markedVertices ↔ (if x = Γ.target a then none else some x) ∈
      some '' Γ.markedVertices ∨ _ = none ∧ _ ∧ Γ.expandNext a b (.inr true) = .inr true ∧ _
    rw [h]
    simp only [reduceCtorEq, false_and, and_false, or_false]
    split_ifs with hx
    · simpa using fun h' => Γ.target_ne_markedVertices a x h' hx.symm
    · simp

/-- After an expansion the links after `a` up to `b` end at the new vertex, such as the first of
them and the last. -/
theorem target_expand {a b : L} (hab : Γ.target a = Γ.target b) :
    (expand Γ a b hab).target (.inl (Γ.next a)) = none ∧
      (expand Γ a b hab).target (.inl b) = none :=
  ⟨if_pos (apply_left_mem_arc _), if_pos (right_mem_arc _)⟩

section Slide

variable {a b : L} (hab : Γ.target a = Γ.target b) (h : Γ.next b ∉ Γ.next.arc a b)
  (h' : Γ.reverse (Γ.next b) ∉ Γ.next.arc a b)

/-- **Sliding keeps the surface.** -/
theorem eulerChar_slide : (slide Γ a b hab h h').eulerChar = Γ.eulerChar := by
  have := Γ.finite_links
  have := Γ.finite_vertices
  have hne : a ≠ b := by
    rintro rfl
    exact h (apply_left_mem_arc _)
  have hb : b ≠ Γ.reverse (Γ.next b) := fun hb => h' (hb ▸ right_mem_arc _)
  have hp : (slide Γ a b hab h h').facePerm =
      Γ.facePerm * swap a b * swap b (Γ.reverse (Γ.next b)) := rfl
  have h1 : Γ.facePerm b = Γ.reverse (Γ.next b) := rfl
  have hcard : Nat.card (Quotient (SameCycle.setoid (slide Γ a b hab h h').facePerm)) =
      Nat.card (Quotient (SameCycle.setoid Γ.facePerm)) := by
    have h5 : (Γ.facePerm * swap a b).SameCycle a (Γ.reverse (Γ.next b)) :=
      ⟨1, by rw [zpow_one, mul_apply, swap_apply_left, h1]⟩
    rw [hp]
    by_cases hs : Γ.facePerm.SameCycle a b
    · have h2 := card_cycles_mul_swap_of_sameCycle Γ.facePerm hs hne
      have h3 := card_cycles_mul_swap_of_not_sameCycle (Γ.facePerm * swap a b)
        (x := b) (y := Γ.reverse (Γ.next b)) ?_
      · omega
      · exact fun h4 => not_sameCycle_mul_swap_self_of_sameCycle hne hs (h5.trans h4.symm)
    · have h2 := card_cycles_mul_swap_of_not_sameCycle Γ.facePerm hs
      have h3 := card_cycles_mul_swap_of_sameCycle (Γ.facePerm * swap a b)
        (x := b) (y := Γ.reverse (Γ.next b)) ?_ hb
      · omega
      · exact (sameCycle_mul_swap_self_of_not_sameCycle hs).symm.trans h5
  have hx (x : V) : (∀ i, (slide Γ a b hab h h').target i ≠ x) ↔ ∀ i, Γ.target i ≠ x := by
    have ht (i) : (slide Γ a b hab h h').target i =
      if i ∈ Γ.next.arc a b then Γ.source (Γ.next b) else Γ.target i := rfl
    refine ⟨fun hx i => ?_, fun hx i => ?_⟩
    · by_cases hi : i ∈ Γ.next.arc a b
      · have h6 := hx (Γ.next b)
        rwa [ht, if_neg h, Γ.target_next,
          Γ.target_eq_of_sameCycle (sameCycle_of_mem_arc _ (Γ.sameCycle a b hab) hi)] at h6
      · have h6 := hx i
        rwa [ht, if_neg hi] at h6
    · rw [ht]
      split_ifs
      exacts [hx _, hx _]
  have hpl : Nat.card (slide Γ a b hab h h').Plaquette = Nat.card Γ.Plaquette := by
    rw [FatGraph.Plaquette, FatGraph.Plaquette, Nat.card_sum, Nat.card_sum, hcard,
      Nat.card_congr (Equiv.subtypeEquivRight hx)]
  rw [FatGraph.eulerChar, FatGraph.eulerChar, hpl]

/-- A single link `i` slides along the next one, to the place after its other end. -/
theorem slide_single {i : L} (hi : Γ.target (Γ.next.symm i) = Γ.target i)
    (h : Γ.next i ∉ Γ.next.arc (Γ.next.symm i) i)
    (h' : Γ.reverse (Γ.next i) ∉ Γ.next.arc (Γ.next.symm i) i) :
    (slide Γ _ i hi h h').target i = Γ.source (Γ.next i) ∧
      (slide Γ _ i hi h h').next (Γ.reverse (Γ.next i)) = i ∧
      ∀ j ≠ i, (slide Γ _ i hi h h').target j = Γ.target j := by
  refine ⟨if_pos (right_mem_arc _), ?_, fun j hj => if_neg fun h1 => hj ?_⟩
  · change (Γ.next * swap (Γ.next.symm i) i * swap i (Γ.reverse (Γ.next i))) _ = i
    simp
  · exact (h1.eq_of_left (by simp [Function.IsFixedPt])).symm

/-- Not only the last link slides: the first one after `a` arrives at the same end. -/
theorem target_slide : (slide Γ a b hab h h').target (Γ.next a) = Γ.source (Γ.next b) :=
  if_pos (apply_left_mem_arc _)

/-- The links that slide keep the marks of their plaquettes. -/
theorem mem_marked_slide_iff {i : L} (hi : i ≠ Γ.reverse (Γ.next b)) :
    i ∈ (slide Γ a b hab h h').marked ↔ i ∈ Γ.marked :=
  iff_of_eq (congrArg (· ∈ Γ.marked) (if_neg hi))

/-- The vertices without links stay as they are. -/
theorem markedVertices_slide : (slide Γ a b hab h h').markedVertices = Γ.markedVertices := rfl

end Slide

section Theta

/-- Two vertices in the plane that are joined by three edges. The link `(s, i)` runs along the edge
`i` to the vertex `s`. -/
def theta : FatGraph Bool (Bool × ZMod 3) where
  reverse i := (!i.1, i.2)
  reverse_reverse _ := by simp
  reverse_ne _ := by simp [Prod.ext_iff]
  target := Prod.fst
  next := (Equiv.refl Bool).prodShear fun s => Equiv.addRight (if s then 1 else -1)
  target_next _ := rfl
  sameCycle := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    obtain rfl : s = t := h
    have h (i j : ZMod 3) : j = i ∨ j = i + 1 ∨ j = i + -1 := by revert i j; decide
    cases s <;> rcases h i j with rfl | rfl | rfl
    exacts [.refl _ _, ⟨-1, by simp [Equiv.prodShear]⟩, ⟨1, rfl⟩, .refl _ _, ⟨1, rfl⟩,
      ⟨-1, by simp [Equiv.prodShear]⟩]
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- The contraction of the edge `0` leaves two loops, whose links do not alternate in the cyclic
order. -/
theorem next_contract_theta (i : {i // ¬ (i = (true, 0) ∨ i = theta.reverse (true, 0))}) :
    ((contract theta (true, 0) Bool.false_ne_true).next i : Bool × ZMod 3) =
      [(true, 1), (true, 2), (false, 2), (false, 1)].formPerm i := by
  obtain ⟨i, hi⟩ := i
  change theta.joinNext (true, 0) i = List.formPerm _ i
  have h : i = (true, 1) ∨ i = (true, 2) ∨ i = (false, 2) ∨ i = (false, 1) := by
    revert i; decide
  rcases h with rfl | rfl | rfl | rfl
  · exact (theta.joinNext_apply_of_ne hi (by decide) (by decide)).trans (by decide)
  · exact (theta.joinNext_apply_of_next_eq hi (by decide)).trans ((if_neg (by decide)).trans
      (by decide))
  · exact (theta.joinNext_apply_of_ne hi (by decide) (by decide)).trans (by decide)
  · exact (theta.joinNext_apply_of_next_eq_reverse hi (by decide)).trans
      ((if_neg (by decide)).trans (by decide))

private theorem eq_of_mem_arc {V L : Type*} (Γ : FatGraph V L) {a i : L}
    (h : i ∈ Γ.next.arc a (Γ.next a)) : i = Γ.next a :=
  (SameCycle.eq_of_left h (by simp [Function.IsFixedPt])).symm

private theorem notMem_arc_theta {i : Bool × ZMod 3} (h : i ≠ theta.next (true, 0)) :
    i ∉ @arc _ (fun _ _ => Classical.propDecidable _) theta.next (true, 0) (true, 1) :=
  fun h' => h (eq_of_mem_arc theta h')

/-- When the link `(true, 1)` slides along the edge `2`, the edge `1` becomes a loop. -/
theorem next_slide_theta :
    (slide theta (true, 0) (true, 1) rfl (notMem_arc_theta (by decide))
      (notMem_arc_theta (by decide))).next =
      [(true, 0), (true, 2)].formPerm *
        [(false, 2), (true, 1), (false, 1), (false, 0)].formPerm := by
  refine Eq.trans (b := theta.next * swap (true, 0) (true, 1) * swap (true, 1) (false, 2)) ?_
    (by decide)
  simp only [slide]
  congr!

end Theta

end Published2.FatGraphMoveSanity
