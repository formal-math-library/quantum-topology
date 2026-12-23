/-
Properties and maps of lists carried across a 2–3 move.
-/
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Boundaries

/-!
# Carried lists and their entries

A property of the entries that does not see the direction holds for lists before a 2–3 move exactly
when it holds for the carried ones, and carrying commutes with maps of the entries.  Lists before
the move are determined by their lengths and their carried lists.

## Main results

* `SpineCalculus.MoveTransport.IsPushed.forall_iff`
* `SpineCalculus.MoveTransport.IsPushed.eq_of_length`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {α β : Type*} {flip : α → α} {flip' : β → β}

/-- Every entry of carried lists comes from the lists before. -/
theorem mem_newList {A : Fin 2 → Fin 5 → Fin 5 → List α} {k : Fin 3} {v w : Fin 5} {p : α}
    (hp : p ∈ newList flip A k v w) : ∃ j v w, ∃ q ∈ A j v w, p = q ∨ p = flip q := by
  unfold newList at hp
  split_ifs at hp with hv hw hw
  · exact absurd hp (List.not_mem_nil)
  · exact ⟨_, _, _, p, hp, Or.inl rfl⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨_, _, _, p, hp, Or.inl rfl⟩
    · simp only [turnList, List.mem_map, List.mem_reverse] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨_, _, _, q, List.mem_of_mem_drop hq, Or.inr rfl⟩
  · exact ⟨_, _, _, p, List.mem_of_mem_take hp, Or.inl rfl⟩

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- A property that does not see the direction holds on crossings when on both lists. -/
theorem forall_mem_fromCorner {P : α → Prop} (hP : ∀ p, P (flip p) ↔ P p)
    (L : T.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet) (a c d : Fin 4) :
    (∀ p ∈ fromCorner flip L t a c d, P p) ↔ (∀ p ∈ L t a c, P p) ∧ ∀ p ∈ L t a d, P p := by
  simp [fromCorner, or_imp, forall_and, hP]

/-- Crossings commute with maps of the entries. -/
theorem fromCorner_map (f : α → β) (hf : ∀ x, f (flip x) = flip' (f x))
    (L : T.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet) (a c d : Fin 4) :
    fromCorner flip' (fun t a c => (L t a c).map f) t a c d =
      (fromCorner flip L t a c d).map f := by
  simp [fromCorner, List.map_reverse, Function.comp_def, hf]

/-- Mapped fitting lists fit. -/
theorem isFitted_map (f : α → β) (hf : ∀ x, f (flip x) = flip' (f x))
    {L : T.Tet → Fin 4 → Fin 4 → List α} (hL : IsFitted flip L) :
    IsFitted flip' fun t a c => (L t a c).map f := fun t b a c d hab hcb hdb hac had hcd => by
  rw [fromCorner_map f hf, fromCorner_map f hf, hL t b a c d hab hcb hdb hac had hcd]

variable {m : TwoThreeMove T T'} {L : T.Tet → Fin 4 → Fin 4 → List α}
  {L' : T'.Tet → Fin 4 → Fin 4 → List α}

/-- Mapped carried lists are carried. -/
theorem IsPushed.map (h : IsPushed flip m L L') (f : α → β)
    (hf : ∀ x, f (flip x) = flip' (f x)) :
    IsPushed flip' m (fun t a c => (L t a c).map f) fun t a c => (L' t a c).map f where
  keep t := funext fun a => funext fun c => by rw [h.keep]
  newTet k a c hac := by
    rw [h.newTet k a c hac]
    exact (newList_map f hf _ _ _ _).symm

/-- The carried lists at two different vertices are determined by the lists before. -/
theorem IsPushed.unique {L₁ : T'.Tet → Fin 4 → Fin 4 → List α} (h : IsPushed flip m L L')
    (h₁ : IsPushed flip m L L₁) (t : T'.Tet) {a c : Fin 4} (hac : a ≠ c) :
    L' t a c = L₁ t a c := by
  by_cases ht : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := ht
    rw [h.newTet k a c hac, h₁.newTet k a c hac]
  · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, ht⟩
    obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
    rw [h.keep, h₁.keep]

variable (m) in
/-- No carried list is used at a pair of equal vertices. -/
theorem pushLists_self (hself : ∀ t a, L t a a = []) (t : T'.Tet) (a : Fin 4) :
    pushLists flip m L t a a = [] := by
  by_cases ht : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := ht
    rw [pushLists, m.newTet_injective.extend_apply, if_pos rfl]
  · rw [pushLists, Function.extend_apply' _ _ _ ht, dif_pos ht]
    exact hself _ a

variable (m) in
/-- At each old corner some side outside the bipyramid ends. -/
theorem exists_sideCorr_corner (t : T.Tet) (a c : Fin 4) :
    ∃ b x' φ, m.SideCorr (t, b) x' φ ∧ a ≠ b ∧ c ≠ b := by
  by_cases ht : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := ht
    have key : ∀ (j : Fin 2) (u v : Fin 5),
        ∃ z, z ≠ missedOld j ∧ z ≠ u ∧ z ≠ v ∧ ¬IsPole z := by
      unfold IsPole
      decide
    obtain ⟨z, hz, hzu, hzv, hzp⟩ := key j (m.oldLabel j a) (m.oldLabel j c)
    obtain ⟨x', φ, h⟩ := m.exists_sideCorr (x := (m.oldTet j, m.oldVertex j z)) fun j' e => by
      obtain rfl := m.oldTet_injective e
      rwa [m.oldLabel_oldVertex hz]
    exact ⟨_, x', φ, h, fun e => hzu (by rw [e, m.oldLabel_oldVertex hz]),
      fun e => hzv (by rw [e, m.oldLabel_oldVertex hz])⟩
  · have hex : ∀ a c : Fin 4, ∃ b, a ≠ b ∧ c ≠ b := by decide
    obtain ⟨b, hb, hb'⟩ := hex a c
    exact ⟨b, _, _, m.sideCorr_keep ht b, hb, hb'⟩

/-- The crossings at an old corner are crossings after the move. -/
theorem IsPushed.exists_fromCorner_eq (h : IsPushed flip m L L')
    (hflip : Function.Involutive flip) (hL : IsFitted flip L) (t : T.Tet) {a c : Fin 4}
    (hac : a ≠ c) : ∃ d x' φ, ∃ b, m.SideCorr (t, b) x' φ ∧ a ≠ b ∧ c ≠ b ∧ d ≠ b ∧ a ≠ d ∧ c ≠ d ∧
      fromCorner flip L' x'.1 (φ a) (φ c) (φ d) = fromCorner flip L t a c d := by
  obtain ⟨b, x', φ, hc, hab, hcb⟩ := exists_sideCorr_corner m t a c
  have hex : ∀ a c b : Fin 4, ∃ d, d ≠ b ∧ a ≠ d ∧ c ≠ d := by decide
  obtain ⟨d, hdb, had, hcd⟩ := hex a c b
  exact ⟨d, x', φ, b, hc, hab, hcb, hdb, had, hcd,
    h.fromCorner_sideCorr hflip (commonAgree_oldList hL) hc hab hcb hdb hac had hcd⟩

/-- Fitting lists of equal lengths carried to the same lists are equal. -/
theorem IsPushed.eq_of_length {L₁ : T.Tet → Fin 4 → Fin 4 → List α} (h : IsPushed flip m L L')
    (h₁ : IsPushed flip m L₁ L') (hflip : Function.Involutive flip) (hL : IsFitted flip L)
    (hL₁ : IsFitted flip L₁) (hlen : ∀ t a c, (L t a c).length = (L₁ t a c).length)
    (hself : ∀ t a, L t a a = []) : L = L₁ := by
  funext t a c
  rcases eq_or_ne a c with rfl | hac
  · exact (hself t a).trans
      (List.eq_nil_of_length_eq_zero (by rw [← hlen, hself]; rfl)).symm
  obtain ⟨d, x', φ, b, hc, hab, hcb, hdb, had, hcd, e⟩ := h.exists_fromCorner_eq hflip hL t hac
  have e₁ := h₁.fromCorner_sideCorr hflip (commonAgree_oldList hL₁) hc hab hcb hdb hac had hcd
  exact (List.append_inj (e.symm.trans e₁) (hlen t a c)).1

/-- A property of entries that does not see the direction holds before the move if and only if it
holds after it. -/
theorem IsPushed.forall_iff (h : IsPushed flip m L L') (hflip : Function.Involutive flip)
    (hL : IsFitted flip L) (hself : ∀ t a, L t a a = []) (hself' : ∀ t a, L' t a a = [])
    {P : α → Prop} (hP : ∀ p, P (flip p) ↔ P p) :
    (∀ t a c, ∀ p ∈ L t a c, P p) ↔ ∀ t a c, ∀ p ∈ L' t a c, P p := by
  constructor
  · intro hp t a c p hmem
    rcases eq_or_ne a c with rfl | hac
    · simp [hself'] at hmem
    by_cases ht : t ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := ht
      rw [h.newTet k a c hac] at hmem
      obtain ⟨j, v, w, q, hq, rfl | rfl⟩ := mem_newList hmem
      · exact hp _ _ _ _ hq
      · exact (hP q).2 (hp _ _ _ _ hq)
    · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, ht⟩
      obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
      rw [h.keep] at hmem
      exact hp _ a c p hmem
  · intro hp t a c p hmem
    rcases eq_or_ne a c with rfl | hac
    · simp [hself] at hmem
    obtain ⟨d, x', φ, b, -, -, -, -, -, -, e⟩ := h.exists_fromCorner_eq hflip hL t hac
    have hall := (forall_mem_fromCorner hP L' x'.1 (φ a) (φ c) (φ d)).2 ⟨hp _ _ _, hp _ _ _⟩
    rw [e] at hall
    exact ((forall_mem_fromCorner hP L t a c d).1 hall).1 p hmem

end SpineCalculus.MoveTransport

end
