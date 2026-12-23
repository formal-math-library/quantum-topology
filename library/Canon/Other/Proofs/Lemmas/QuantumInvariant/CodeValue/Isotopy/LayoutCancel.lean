import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.BigonPlanar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LayoutMoves

/-!
# Cancelling two crossings of a layout

Two crossings of opposite signs with no other between them on either of their circles may be left
out of a layout with a planar code: the code stays planar and the value is the same.

## Main results

* `CodeValue.Layout.value_cancel`: the cancellation.
-/

noncomputable section

open Module Function

namespace Canon.CodeValue

universe u

variable {n m g : ℕ} {c : Fin n → Fin g} {t : Fin n → ℝ} {e : Fin m → Fin n} {p q : Fin n}

/-- Two neighbours on a circle cut the list of the others in two. -/
theorem exists_circleList_split {i : Fin g} (ht : ∀ r r', c r = c r' → t r = t r' → r = r')
    (hp : c p = i) (hq : c q = i) (hlt : t p < t q)
    (hno : ∀ r, c r = i → t r ∉ Set.Ioo (t p) (t q))
    (he : Injective e) (hr : Set.range e = {p, q}ᶜ) :
    ∃ u v, circleList (c ∘ e) (t ∘ e) i = u ++ v ∧
      circleList c t i = u.map e ++ ([p, q] ++ v.map e) ∧
      ∀ i', i' ≠ i → circleList c t i' = (circleList (c ∘ e) (t ∘ e) i').map e := by
  classical
  have hmem : ∀ r, r ≠ p → r ≠ q → ∃ r', e r' = r := fun r h₁ h₂ =>
    Set.mem_range.1 (hr ▸ (by simp [h₁, h₂] : r ∈ ({p, q} : Set (Fin n))ᶜ))
  have hne : ∀ r', e r' ≠ p ∧ e r' ≠ q := fun r' => by
    simpa [hr, not_or] using Set.mem_range_self (f := e) r'
  have hsub : ∀ i', (circleList (c ∘ e) (t ∘ e) i').Pairwise fun r r' => t (e r) < t (e r') :=
    fun i' => ((pairwise_le_circleList (c := c ∘ e) (t := t ∘ e) (i := i')).and
      nodup_circleList).imp_of_mem fun hr₁ hr₂ h => h.1.lt_of_ne fun h' =>
        h.2 (he (ht _ _ ((mem_circleList.1 hr₁).trans (mem_circleList.1 hr₂).symm) h'))
  set l := circleList (c ∘ e) (t ∘ e) i with hl
  set u := l.filter fun r => decide (t (e r) < t p) with hu
  set v := l.filter fun r => !decide (t (e r) < t p) with hv
  have hout : ∀ r, c (e r) = i → ¬t (e r) < t p → t q < t (e r) := fun r hr₁ hr₂ => by
    have hpr : t p < t (e r) := (not_lt.1 hr₂).lt_of_ne fun h =>
      (hne r).1 (ht _ _ (hr₁.trans hp.symm) h.symm)
    exact (not_lt.1 fun h => hno _ hr₁ ⟨hpr, h⟩).lt_of_ne fun h =>
      (hne r).2 (ht _ _ (hr₁.trans hq.symm) h.symm)
  have memu : ∀ {r}, r ∈ u → c (e r) = i ∧ t (e r) < t p := fun {r} h => by
    simpa [hu, hl] using h
  have memv : ∀ {r}, r ∈ v → t q < t (e r) := fun {r} h => by
    obtain ⟨h₁, h₂⟩ : c (e r) = i ∧ t p ≤ t (e r) := by simpa [hv, hl] using h
    exact hout r h₁ h₂.not_gt
  refine ⟨u, v, (eq_circleList (fun r => ?_) (List.pairwise_append.2 ⟨(hsub i).filter _,
    (hsub i).filter _, fun r hr₁ r' hr₂ => ((memu hr₁).2.trans hlt).trans (memv hr₂)⟩)).symm,
    (eq_circleList (fun r => ?_) ?_).symm, fun i' hi' => ?_⟩
  · by_cases h : t (e r) < t p <;> simp [h]
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨r', hr', rfl⟩ | (rfl | rfl) | ⟨r', hr', rfl⟩)
      exacts [(memu hr').1, hp, hq, by simpa [hl] using (List.mem_filter.1 hr').1]
    · intro hri
      by_cases h₁ : r = p
      · exact .inr (.inl (.inl h₁))
      by_cases h₂ : r = q
      · exact .inr (.inl (.inr h₂))
      obtain ⟨r', rfl⟩ := hmem r h₁ h₂
      by_cases h : t (e r') < t p
      · exact .inl ⟨r', by simp [hu, hl, hri, h], rfl⟩
      · exact .inr (.inr ⟨r', by simp [hv, hl, hri, h], rfl⟩)
  · simp only [List.pairwise_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.pairwise_cons, List.Pairwise.nil, and_true, List.pairwise_map]
    refine ⟨(hsub i).filter _, ⟨⟨fun r hr₁ => by rw [hr₁]; exact hlt, fun r hr₁ => hr₁.elim⟩,
      (hsub i).filter _, ?_⟩, ?_⟩
    · rintro r (rfl | rfl) _ ⟨r', hr', rfl⟩
      exacts [hlt.trans (memv hr'), memv hr']
    · rintro _ ⟨r, hr₁, rfl⟩ r' ((rfl | rfl) | ⟨r', hr₂, rfl⟩)
      exacts [(memu hr₁).2, (memu hr₁).2.trans hlt, ((memu hr₁).2.trans hlt).trans (memv hr₂)]
  · refine (eq_circleList (fun r => ?_) (List.pairwise_map.2 (hsub i'))).symm
    simp only [List.mem_map, mem_circleList, comp_apply]
    refine ⟨by rintro ⟨r', h, rfl⟩; exact h, fun h => ?_⟩
    obtain ⟨r', rfl⟩ := hmem r (by rintro rfl; exact hi' (h.symm.trans hp))
      (by rintro rfl; exact hi' (h.symm.trans hq))
    exact ⟨r', h, rfl⟩

namespace Layout

variable {k : Type u} [Field k] {E : CodeValue k} {g' : ℕ} {L : Layout g g' n}

/-- Neighbours of opposite signs on both circles of a planar code cancel. -/
theorem value_cancel (hL : L.IsSimple) (hP : L.code.IsPlanarPair) {p q : Fin n} (hpq : p ≠ q)
    (hu : L.upperCircle p = L.upperCircle q)
    (hut : ∀ r, L.upperCircle r = L.upperCircle p →
      L.upperTime r ∉ Set.uIoo (L.upperTime p) (L.upperTime q))
    (hl : L.lowerCircle p = L.lowerCircle q)
    (hlt : ∀ r, L.lowerCircle r = L.lowerCircle p →
      L.lowerTime r ∉ Set.uIoo (L.lowerTime p) (L.lowerTime q))
    (hs : L.isPositive p ≠ L.isPositive q)
    {e : Fin m → Fin n} (he : Injective e) (hr : Set.range e = {p, q}ᶜ) :
    (L.comap e).value E = L.value E ∧ (L.comap e).code.IsPlanarPair := by
  wlog hord : L.upperTime p < L.upperTime q generalizing p q
  · refine this hpq.symm hu.symm (fun r h => ?_) hl.symm (fun r h => ?_) hs.symm
      (hr.trans (by rw [Set.pair_comm]))
      ((not_lt.1 hord).lt_of_ne fun h => hpq (hL.1 p q hu h.symm))
    · rw [Set.uIoo_comm]
      exact hut r (h.trans hu.symm)
    · rw [Set.uIoo_comm]
      exact hlt r (h.trans hl.symm)
  rw [Set.uIoo_of_lt hord] at hut
  have hb : Bijective (Sum.elim e ![p, q]) := by
    refine ⟨Injective.sumElim he ?_ ?_, fun r => ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    · intro a b h
      have h₀ : e a ≠ p ∧ e a ≠ q := by
        simpa [hr, not_or] using Set.mem_range_self (f := e) a
      fin_cases b <;> simp_all
    · by_cases h₁ : r = p
      · exact ⟨.inr 0, h₁.symm⟩
      by_cases h₂ : r = q
      · exact ⟨.inr 1, h₂.symm⟩
      obtain ⟨a, rfl⟩ : r ∈ Set.range e := by simp [hr, h₁, h₂]
      exact ⟨.inl a, rfl⟩
  obtain ⟨u, v, huv, hU, hU'⟩ :=
    exists_circleList_split (e := e) hL.1 rfl hu.symm hord hut he hr
  obtain ⟨u', v', hl', hLq, hLw⟩ : ∃ u' v', (L.comap e).lowerList (L.lowerCircle p) = u' ++ v' ∧
      (L.lowerList (L.lowerCircle p) = u'.map e ++ ([p, q] ++ v'.map e) ∨
        L.lowerList (L.lowerCircle p) = u'.map e ++ ([q, p] ++ v'.map e)) ∧
      ∀ j, j ≠ L.lowerCircle p → L.lowerList j = ((L.comap e).lowerList j).map e := by
    rcases lt_trichotomy (L.lowerTime p) (L.lowerTime q) with h | h | h
    · rw [Set.uIoo_of_lt h] at hlt
      obtain ⟨u', v', h₁, h₂, h₃⟩ :=
        exists_circleList_split (e := e) hL.2 rfl hl.symm h hlt he hr
      exact ⟨u', v', h₁, .inl h₂, h₃⟩
    · exact absurd (hL.2 p q hl h) hpq
    · rw [Set.uIoo_of_gt h] at hlt
      obtain ⟨u', v', h₁, h₂, h₃⟩ := exists_circleList_split (e := e) (i := L.lowerCircle p)
        hL.2 hl.symm rfl h hlt he (hr.trans (by rw [Set.pair_comm]))
      exact ⟨u', v', h₁, .inr h₂, h₃⟩
  have hsign : L.isPositive q = !L.isPositive p := by
    revert hs
    cases L.isPositive p <;> cases L.isPositive q <;> simp
  have hbigon : (L.comap e).code.IsBigon L.code :=
    ⟨e, p, q, L.upperCircle p, L.lowerCircle p, u, v, u', v', hb, huv, hl', hU, hLq, hU', hLw,
      fun r => rfl, hsign⟩
  have hP' := hbigon.isPlanarPair (isSimple_code _) hP
  exact ⟨(E.value_bigon _ _ (isSimple_code _) hP' hP hbigon).symm, hP'⟩

end Layout

end Canon.CodeValue

end
