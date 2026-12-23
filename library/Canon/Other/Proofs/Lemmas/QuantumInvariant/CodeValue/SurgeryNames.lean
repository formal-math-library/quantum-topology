import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgerySegments

/-!
# Names of the ends on the lines of a surgery picture

Below each letter of a closed braid each position carries one end for each slot. An end is named
by the place at which it was born, the last one before at which its slot is hit, or by its bottom
position if there is none. Then the ends of one line have different names, and the segment of a
name is that of the slot at the place of the end.

## Main definitions

* `Canon.BraidSurgery.nameAt`: the names.
* `Canon.BraidSurgery.segmentOf`: the segment of a name.

## Main results

* `Canon.BraidSurgery.segmentOf_nameAt`, `Canon.BraidSurgery.nameAt_injective`.
-/

namespace Canon.BraidSurgery

variable {n m : ℕ} {v : BraidWord (n + 1)}

/-- The place at a position below a letter, the one below the first after the last. -/
def placeAbove (hv : 0 < v.length) (τ : ℕ) (q : Fin (n + 1)) : Place v :=
  (⟨τ % v.length, Nat.mod_lt _ hv⟩, q)

theorem placeAbove_of_lt (hv : 0 < v.length) {τ : ℕ} (h : τ < v.length) (q : Fin (n + 1)) :
    placeAbove hv τ q = (⟨τ, h⟩, q) := by
  simp [placeAbove, Nat.mod_eq_of_lt h]

theorem placeAbove_length (hv : 0 < v.length) (q : Fin (n + 1)) :
    placeAbove hv v.length q = placeAbove hv 0 q := by
  simp [placeAbove]

/-- The flow goes up one letter. -/
theorem flow_eq_placeAbove (hv : 0 < v.length) (x : Place v) :
    flow v x = placeAbove hv ((x.1 : ℕ) + 1) (exchange v x.1 x.2) := by
  obtain ⟨t, q⟩ := x
  refine Prod.ext (Fin.ext ?_) rfl
  show ((finRotate _ t : Fin v.length) : ℕ) = _
  have := t.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rfl

/-- A letter exchanges its two positions back. -/
theorem exchange_exchange (t : Fin v.length) (q : Fin (n + 1)) :
    exchange v t (exchange v t q) = q :=
  Equiv.swap_apply_self _ _ _

/-- Only the two strands of a letter are hit there. -/
theorem Slot.eq_or_eq_of_isHit {s : Slot} {t : Fin v.length} {q : Fin (n + 1)}
    (h : s.IsHit (t, q)) : q = (v.get t).1.castSucc ∨ q = (v.get t).1.succ := by
  have h' : q = overPos v t ∨ q = underPos v t := by
    cases s with
    | centre => exact .inr h
    | up | down => exact h
  unfold overPos underPos at h'
  cases hb : (v.get t).2 <;> rw [hb] at h' <;> simp at h' <;> tauto

variable (v) in
/-- A name of an end: where it was born, a place or a bottom position, and its slot. -/
abbrev EndName : Type := (Place v ⊕ Fin (n + 1)) × Slot

open Classical in
variable (v) in
/-- The name of the end of a slot at a position above the first `τ` letters.

-/
noncomputable def nameAt : ℕ → Fin (n + 1) → Slot → EndName v
  | 0, q, s => (.inr q, s)
  | τ + 1, q, s =>
    if h : τ < v.length then
      if s.IsHit (⟨τ, h⟩, exchange v ⟨τ, h⟩ q) then (.inl (⟨τ, h⟩, exchange v ⟨τ, h⟩ q), s)
      else nameAt τ (exchange v ⟨τ, h⟩ q) s
    else (.inr q, s)

variable (v) in
/-- The names of the three ends at a position. -/
noncomputable def namesAt (τ : ℕ) (q : Fin (n + 1)) : EndName v × EndName v × EndName v :=
  (nameAt v τ q .up, nameAt v τ q .centre, nameAt v τ q .down)

/-- Above a letter a hit slot has the name born there. -/
theorem nameAt_succ_of_isHit {s : Slot} {x : Place v} (h : s.IsHit x) :
    nameAt v ((x.1 : ℕ) + 1) (exchange v x.1 x.2) s = (.inl x, s) := by
  rw [nameAt, dif_pos x.1.isLt]
  simp [exchange_exchange, h]

/-- Above a letter a slot that is not hit keeps its name. -/
theorem nameAt_succ_of_not_isHit {s : Slot} {x : Place v} (h : ¬s.IsHit x) :
    nameAt v ((x.1 : ℕ) + 1) (exchange v x.1 x.2) s = nameAt v x.1 x.2 s := by
  rw [nameAt, dif_pos x.1.isLt]
  simp [exchange_exchange, h]

/-- Away from the positions of a letter nothing happens. -/
theorem namesAt_succ_of_ne (t : Fin v.length) {q : Fin (n + 1)} (h₁ : q ≠ (v.get t).1.castSucc)
    (h₂ : q ≠ (v.get t).1.succ) : namesAt v ((t : ℕ) + 1) q = namesAt v t q := by
  have hq : exchange v t q = q := Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have h : ∀ s : Slot, nameAt v ((t : ℕ) + 1) q s = nameAt v t q s := fun s => by
    have := nameAt_succ_of_not_isHit (x := (t, q)) (s := s)
      fun hh => (Slot.eq_or_eq_of_isHit hh).elim h₁ h₂
    rwa [hq] at this
  simp only [namesAt, h]

/-- A name has the slot of its end. -/
theorem nameAt_snd (s : Slot) : ∀ (τ : ℕ) (q : Fin (n + 1)), (nameAt v τ q s).2 = s
  | 0, _ => rfl
  | τ + 1, q => by
    rw [nameAt]
    split_ifs with h h'
    exacts [rfl, nameAt_snd s τ _, rfl]

/-- An end was born below. -/
theorem lt_of_nameAt_eq_inl {s : Slot} {x : Place v} : ∀ (τ : ℕ) (q : Fin (n + 1)),
    (nameAt v τ q s).1 = .inl x → (x.1 : ℕ) < τ
  | 0, _, h => by simp [nameAt] at h
  | τ + 1, q, h => by
    rw [nameAt] at h
    split_ifs at h with hτ h'
    · obtain rfl := Sum.inl.inj h
      exact Nat.lt_succ_self τ
    · exact Nat.lt_succ_of_lt (lt_of_nameAt_eq_inl τ _ h)

/-- The ends of one slot on a line have different names. -/
theorem nameAt_injective_pos (s : Slot) :
    ∀ τ ≤ v.length, Function.Injective fun q => nameAt v τ q s
  | 0, _ => fun q q' h => Sum.inr.inj (congrArg Prod.fst h)
  | τ + 1, hτ => fun q q' h => by
    have ih := nameAt_injective_pos s τ (Nat.le_of_succ_le hτ)
    have hne : ∀ (p : Fin (n + 1)) (x : Place v), (x.1 : ℕ) = τ → (.inl x, s) ≠ nameAt v τ p s :=
      fun p x hx e => absurd (lt_of_nameAt_eq_inl τ p (congrArg Prod.fst e).symm) (by omega)
    simp only [nameAt, dif_pos (Nat.lt_of_succ_le hτ)] at h
    refine (exchange v ⟨τ, hτ⟩).injective ?_
    split_ifs at h with h₁ h₂ h₂
    · exact congrArg Prod.snd (Sum.inl.inj (congrArg Prod.fst h))
    · exact absurd h (hne _ _ rfl)
    · exact absurd h.symm (hne _ _ rfl)
    · exact ih h

/-- The ends of one line have different names. -/
theorem nameAt_injective {τ : ℕ} (hτ : τ ≤ v.length) {q q' : Fin (n + 1)} {s s' : Slot}
    (h : nameAt v τ q s = nameAt v τ q' s') : q = q' ∧ s = s' := by
  obtain rfl : s = s' := by
    have := congrArg Prod.snd h
    rwa [nameAt_snd, nameAt_snd] at this
  exact ⟨nameAt_injective_pos s τ hτ h, rfl⟩

/-- An end that has its bottom name has run along the strand from there without a hit. -/
theorem nameAt_eq_inr (hv : 0 < v.length) {s : Slot} {q₀ : Fin (n + 1)} :
    ∀ (τ : ℕ) (q : Fin (n + 1)), τ ≤ v.length → (nameAt v τ q s).1 = .inr q₀ →
      (flow v)^[τ] (placeAbove hv 0 q₀) = placeAbove hv τ q ∧
        ∀ i < τ, ¬s.IsHit ((flow v)^[i] (placeAbove hv 0 q₀))
  | 0, q, _, h => by
    obtain rfl : q = q₀ := Sum.inr.inj h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | τ + 1, q, hτ, h => by
    simp only [nameAt, dif_pos (Nat.lt_of_succ_le hτ)] at h
    split_ifs at h with hh
    obtain ⟨e, hmin⟩ := nameAt_eq_inr hv τ _ (Nat.le_of_succ_le hτ) h
    rw [placeAbove_of_lt hv (Nat.lt_of_succ_le hτ)] at e
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply', e, flow_eq_placeAbove hv, exchange_exchange]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hmin i hi
      · rwa [e]

/-- Every end above all letters was born at one when each strand is under on its way up. -/
theorem exists_nameAt_length (hv : 0 < v.length)
    (hunder : ∀ x : Place v, (x.1 : ℕ) = 0 →
      ∃ t : Fin v.length, (flow v)^[(t : ℕ)] x = (t, underPos v t))
    (q : Fin (n + 1)) (s : Slot) : ∃ x, nameAt v v.length q s = (.inl x, s) := by
  rcases hh : (nameAt v v.length q s).1 with x | q₀
  · exact ⟨x, Prod.ext hh (nameAt_snd s _ q)⟩
  · obtain ⟨t, ht⟩ := hunder (placeAbove hv 0 q₀) (by simp [placeAbove])
    refine absurd ?_ ((nameAt_eq_inr hv _ q le_rfl hh).2 t t.isLt)
    rw [ht]
    cases s with
    | centre => exact rfl
    | up | down => exact .inr rfl

/-- The segment of a name. -/
noncomputable def segmentOf (hv : 0 < v.length) (c : Fin (n + 1) → Fin m) :
    EndName v → Fin (v.length * 5)
  | (.inl x, s) => segmentAt v c s (flow v x)
  | (.inr q, s) => segmentAt v c s (placeAbove hv 0 q)

/-- **The segment of the name of an end is that of its slot at its place.** -/
theorem segmentOf_nameAt (hv : 0 < v.length) {c : Fin (n + 1) → Fin m} (hT : EveryStrandOver v)
    (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
    (hU : ∀ l, ∃ t, colourAt v c (t, underPos v t) = l) (s : Slot) :
    ∀ τ ≤ v.length, ∀ q,
      segmentOf hv c (nameAt v τ q s) = segmentAt v c s (placeAbove hv τ q)
  | 0, _, _ => rfl
  | τ + 1, hτ, q => by
    have e : placeAbove hv (τ + 1) q =
        flow v (⟨τ, hτ⟩, exchange v ⟨τ, hτ⟩ q) := by
      rw [flow_eq_placeAbove hv, exchange_exchange]
    simp only [nameAt, dif_pos (Nat.lt_of_succ_le hτ)]
    split_ifs with h
    · rw [e]; rfl
    · rw [segmentOf_nameAt hv hT hcyc hU s τ (Nat.le_of_succ_le hτ), e,
        segmentAt_of_not_isHit hT hcyc hU h, placeAbove_of_lt hv hτ]

end Canon.BraidSurgery
