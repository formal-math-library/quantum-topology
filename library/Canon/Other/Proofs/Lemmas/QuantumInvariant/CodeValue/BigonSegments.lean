import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.BigonPlanar

/-!
# The segments at a bigon

If the upper circle of a bigon has no other crossing, the new crossings carry the two segments of
that circle. Otherwise they cut one segment of the smaller code, and the half of it that arrives
is named after the second new crossing.

## Main results

* `Canon.CrossingCode.BigonData.endMap_eq_of_upper_eq_nil`;
* `Canon.CrossingCode.BigonData.exists_split_segment`.
-/

namespace Canon.CrossingCode.BigonData

variable {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}

/-- The lower circle of the bigon, with the new crossings in its order. -/
theorem exists_lower_eq (d : BigonData c c₁) :
    ∃ (U V : List (Fin n)) (p q : Fin n₁),
      (p = d.fst ∧ q = d.snd ∨ p = d.snd ∧ q = d.fst) ∧ c.lower d.low = U ++ V ∧
        c₁.lower d.low = U.map d.old ++ ([p, q] ++ V.map d.old) := by
  rcases d.lower₁_eq with h | h
  · exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, d.lower_eq, h⟩
  · exact ⟨_, _, _, _, Or.inr ⟨rfl, rfl⟩, d.lower_eq, h⟩

/-- A circle that has only the bigon closes up behind it. -/
theorem nextUpper_snd (d : BigonData c c₁) (h : c.IsSimple) (hnil : c.upper d.up = []) :
    c₁.nextUpper d.snd = d.fst := by
  have hw : d.upBefore = [] ∧ d.upAfter = [] := by simpa [d.upper_eq] using hnil
  have h₁ : c₁.upper d.up = [d.fst, d.snd] := by simp [d.upper₁_eq, hw]
  rw [(d.isSimple h).nextUpper_apply (i := d.up) (by simp [h₁]), h₁]
  exact List.formPerm_apply_getLast d.fst [d.snd]

/-- On a circle that has only the bigon, the ends keep their names. -/
theorem endMap_eq_of_upper_eq_nil (d : BigonData c c₁) (h : c.IsSimple)
    (hnil : c.upper d.up = []) : ∀ x : TangleEnd (Fin n), d.endMap x = (d.old x.1, x.2)
  | (r, true) => rfl
  | (r, false) => by
    rcases d.nextUpper_old h r with e | ⟨e, -⟩
    · rw [endMap, ← e, Equiv.symm_apply_apply]
    · exact absurd (c₁.nextUpper.injective (e.trans (d.nextUpper_snd h hnil).symm))
        (d.old_ne_snd r)

/-- Otherwise one segment is cut: its arriving half takes the name of the second new crossing. -/
theorem exists_split_segment (d : BigonData c c₁) (h : c.IsSimple) (hne : c.upper d.up ≠ []) :
    ∃ r, c₁.nextUpper (d.old r) = d.fst ∧ d.endMap (r, false) = (d.snd, false) ∧
      ∀ x : TangleEnd (Fin n), x ≠ (r, false) → d.endMap x = (d.old x.1, x.2) := by
  have hw : d.upAfter ++ d.upBefore ≠ [] := by
    simpa [d.upper_eq, List.append_eq_nil_iff, and_comm] using hne
  have hw₁ : c₁.upper d.up ~r d.fst :: d.snd :: (d.upAfter ++ d.upBefore).map d.old := by
    rw [d.upper₁_eq]
    simpa using List.isRotated_append (l := d.upBefore.map d.old)
      (l' := [d.fst, d.snd] ++ d.upAfter.map d.old)
  set r := (d.upAfter ++ d.upBefore).getLast hw
  have hr : c₁.nextUpper (d.old r) = d.fst := by
    have hs := d.isSimple h
    have hmem : d.old r ∈ c₁.upper d.up := hw₁.mem_iff.2 (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getLast_mem hw))))
    rw [hs.nextUpper_apply hmem, List.formPerm_eq_of_isRotated (hs.nodup_upper _) hw₁]
    have e : d.old r =
        (d.fst :: d.snd :: (d.upAfter ++ d.upBefore).map d.old).getLast (by simp) := by
      rw [List.getLast_cons (by simp), List.getLast_cons (by simpa using hw), List.getLast_map]
    rw [e]
    exact List.formPerm_apply_getLast _ _
  refine ⟨r, hr, ?_, ?_⟩
  · rcases d.nextUpper_old h r with e | ⟨-, e⟩
    · exact absurd (e.symm.trans hr) (d.old_ne_fst _)
    · rw [endMap, ← e, Equiv.symm_apply_apply]
  · rintro ⟨x, _ | _⟩ hx
    · rcases d.nextUpper_old h x with e | ⟨e, -⟩
      · rw [endMap, ← e, Equiv.symm_apply_apply]
      · exact absurd (d.old_injective (c₁.nextUpper.injective (e.trans hr.symm)))
          fun e' => hx (e' ▸ rfl)
    · rfl

end Canon.CrossingCode.BigonData
