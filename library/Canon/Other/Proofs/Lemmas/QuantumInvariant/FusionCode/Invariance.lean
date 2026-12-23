import Canon.Other.Proofs.Lemmas.Combinatorics.FormPerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Congr
import Canon.Other.Proofs.Lemmas.StateSum.DualLabel

/-!
# The value of a code does not see numbering, starting points and directions of upper circles

Renumbering and rotating carries segments to segments. Reversing an upper circle names each
of its segments by the crossing where it now starts and replaces its colour by the dual one.

## Main results

* `Canon.CrossingCode.categoryValue_eq_of_isRotated`: renumbered and rotated codes;
* `Canon.CrossingCode.categoryValue_reverseUpper`: an upper circle reversed.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

section Code

variable {g g' n g₁ g₁' n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g₁ g₁' n₁}

/-- A renumbered and rotated simple code is simple. -/
theorem IsSimple.of_isRotated (h : c.IsSimple) (e : Fin n ≃ Fin n₁) (σ : Fin g ≃ Fin g₁)
    (τ : Fin g' ≃ Fin g₁') (hu : ∀ i, (c.upper i).map e ~r c₁.upper (σ i))
    (hl : ∀ j, (c.lower j).map e ~r c₁.lower (τ j)) : c₁.IsSimple where
  nodup_upper i := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact (hu i).nodup_iff.1 ((h.nodup_upper i).map e.injective)
  nodup_lower j := by
    obtain ⟨j, rfl⟩ := τ.surjective j
    exact (hl j).nodup_iff.1 ((h.nodup_lower j).map e.injective)
  existsUnique_upper p := by
    obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨i, hi, huniq⟩ := h.existsUnique_upper p
    refine ⟨σ i, (hu i).mem_iff.1 (List.mem_map_of_mem hi), fun y hy => ?_⟩
    obtain ⟨y, rfl⟩ := σ.surjective y
    rw [huniq y (by simpa using (hu y).mem_iff.2 hy)]
  existsUnique_lower p := by
    obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨i, hi, huniq⟩ := h.existsUnique_lower p
    refine ⟨τ i, (hl i).mem_iff.1 (List.mem_map_of_mem hi), fun y hy => ?_⟩
    obtain ⟨y, rfl⟩ := τ.surjective y
    rw [huniq y (by simpa using (hl y).mem_iff.2 hy)]

/-- Successors of a renumbered and rotated code. -/
theorem IsSimple.nextUpper_of_isRotated (h : c.IsSimple) (h₁ : c₁.IsSimple) (e : Fin n ≃ Fin n₁)
    (σ : Fin g ≃ Fin g₁) (hu : ∀ i, (c.upper i).map e ~r c₁.upper (σ i)) (p : Fin n) :
    c₁.nextUpper (e p) = e (c.nextUpper p) := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_upper p
  rw [h.nextUpper_apply hi, h₁.nextUpper_apply ((hu i).mem_iff.1 (List.mem_map_of_mem hi)),
    ← List.formPerm_eq_of_isRotated ((h.nodup_upper i).map e.injective) (hu i),
    List.formPerm_map_apply_o e.injective (h.nodup_upper i) hi]

/-- Reversing an upper circle leaves the code simple. -/
theorem IsSimple.reverseUpper (h : c.IsSimple) (i : Fin g) : (c.reverseUpper i).IsSimple := by
  have hmem : ∀ i' p, p ∈ (c.reverseUpper i).upper i' ↔ p ∈ c.upper i' := fun i' p => by
    by_cases hi : i' = i
    · subst hi; simp [CrossingCode.reverseUpper]
    · simp [CrossingCode.reverseUpper, hi]
  refine ⟨fun i' => ?_, h.nodup_lower, fun p => ?_, h.existsUnique_lower⟩
  · by_cases hi : i' = i
    · subst hi; simpa [CrossingCode.reverseUpper] using h.nodup_upper i'
    · simpa [CrossingCode.reverseUpper, hi] using h.nodup_upper i'
  · simpa only [hmem] using h.existsUnique_upper p

/-- The successor after an upper circle is reversed. -/
theorem IsSimple.nextUpper_reverseUpper (h : c.IsSimple) (i : Fin g) (p : Fin n) :
    (c.reverseUpper i).nextUpper p =
      if p ∈ c.upper i then (c.upper i).formPerm.symm p else c.nextUpper p := by
  obtain ⟨i', hi', huniq⟩ := h.existsUnique_upper p
  by_cases hi : i' = i
  · subst hi
    rw [if_pos hi', (h.reverseUpper i').nextUpper_apply (i := i')
      (by simpa [CrossingCode.reverseUpper] using hi')]
    simp [CrossingCode.reverseUpper, List.formPerm_reverse, Equiv.Perm.inv_def]
  · rw [if_neg fun hp => hi (huniq i hp).symm, (h.reverseUpper i).nextUpper_apply (i := i')
      (by simpa [CrossingCode.reverseUpper, hi] using hi'), h.nextUpper_apply hi']
    simp [CrossingCode.reverseUpper, hi]

/-- Reversing an upper circle renames the side ends: a segment of that circle is named by its
other end and points the other way. -/
theorem IsSimple.sideEnd_reverseUpper (h : c.IsSimple) (i : Fin g) (left : Bool) (p : Fin n) :
    ((c.upper i).formPerm (c.sideEnd left p).1,
      (c.sideEnd left p).2 ^^ decide (p ∈ c.upper i)) = (c.reverseUpper i).sideEnd left p := by
  by_cases hp : p ∈ c.upper i
  · have hnext : ∀ q, (c.reverseUpper i).nextUpper.symm q =
        if q ∈ c.upper i then (c.upper i).formPerm q else c.nextUpper.symm q := by
      intro q
      rw [Equiv.symm_apply_eq, h.nextUpper_reverseUpper]
      by_cases hq : q ∈ c.upper i
      · simp [hq, List.formPerm_apply_mem_of_mem hq]
      · have hq' : c.nextUpper.symm q ∉ c.upper i := fun hm => hq (by
          have := List.formPerm_apply_mem_of_mem hm
          rwa [← h.nextUpper_apply hm, Equiv.apply_symm_apply] at this)
        simp [hq, hq']
    have hpred : c.nextUpper.symm p ∈ c.upper i := by
      obtain ⟨i', h1, h2⟩ := h.exists_mem_upper_nextUpper (c.nextUpper.symm p)
      rw [Equiv.apply_symm_apply] at h2
      exact (h.existsUnique_upper p).unique h2 hp ▸ h1
    have hperm : (c.upper i).formPerm (c.nextUpper.symm p) = p := by
      rw [← h.nextUpper_apply hpred, Equiv.apply_symm_apply]
    cases left <;> cases hs : c.isPositive p <;>
      simp [sideEnd, CrossingCode.reverseUpper, hs, hp, hperm]
    all_goals exact (by have := hnext p; rw [if_pos hp] at this; exact this.symm)
  · have hpred : c.nextUpper.symm p ∉ c.upper i := fun hm => hp (by
      have := List.formPerm_apply_mem_of_mem hm
      rwa [← h.nextUpper_apply hm, Equiv.apply_symm_apply] at this)
    have hnext : (c.reverseUpper i).nextUpper.symm p = c.nextUpper.symm p := by
      rw [Equiv.symm_apply_eq, h.nextUpper_reverseUpper, if_neg hpred, Equiv.apply_symm_apply]
    have hp' : (c.reverseUpper i).isPositive p = c.isPositive p := by
      simp [CrossingCode.reverseUpper, hp]
    simp only [sideEnd, hp']
    cases hb : (left == c.isPositive p) <;>
      simp [List.formPerm_apply_of_notMem hp, List.formPerm_apply_of_notMem hpred, hnext, hp]

end Code

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type t} (J : ι → C) {g g' n g₁ g₁' n₁ : ℕ} {c : CrossingCode g g' n}
  {c₁ : CrossingCode g₁ g₁' n₁}

/-- Corresponding codes have the same term at colours that correspond circle by circle. -/
theorem IsSimple.colouredTerm_segment_congr (h : c.IsSimple) (h₁ : c₁.IsSimple)
    (col : Fin g → ι) (col₁ : Fin g₁ → ι) (s : Fin g → Fin g₁) (revc : Fin g → Bool)
    (θc : ∀ i, J (col i) ≅ endObject (fun i₁ => J (col₁ i₁)) (s i, !revc i))
    (π σ : Fin n ≃ Fin n₁) (hsπ : ∀ p, h₁.upperCircle (π p) = s (h.upperCircle p))
    (hsσ : ∀ p, h₁.upperCircle (σ p) = s (h.upperCircle p))
    (hpos : ∀ p, c₁.isPositive (π p) = (c.isPositive p ^^ revc (h.upperCircle p)))
    (hside : ∀ left p, (σ (c.sideEnd left p).1,
      (c.sideEnd left p).2 ^^ revc (h.upperCircle p)) = c₁.sideEnd left (π p))
    (τ : Fin g' ≃ Fin g₁') (hlower : ∀ j, (c.lower j).map π ~r c₁.lower (τ j)) :
    c₁.colouredTerm k (h₁.segmentColour_nextUpper J col₁) =
      c.colouredTerm k (h.segmentColour_nextUpper J col) := by
  have hn : ∀ p, h.upperCircle (c.nextUpper p) = h.upperCircle p := fun p => by
    obtain ⟨i, hi, hi'⟩ := h.exists_mem_upper_nextUpper p
    rw [h.upperCircle_eq_iff.2 hi, h.upperCircle_eq_iff.2 hi']
  have hq : ∀ left p, h.upperCircle (c.sideEnd left p).1 = h.upperCircle p := fun left p => by
    cases hb : (left == c.isPositive p)
    · simp only [sideEnd, hb, cond_false]
      rw [← hn (c.nextUpper.symm p), Equiv.apply_symm_apply]
    · simp [sideEnd, hb]
  have hobj : ∀ p, endObject (fun i₁ => J (col₁ i₁)) (s (h.upperCircle p),
      !revc (h.upperCircle p)) =
      endObject (h₁.segmentColour J col₁) (σ p, !revc (h.upperCircle p)) := fun p => by
    simp only [endObject, IsSimple.segmentColour, hsσ]
  refine colouredTerm_congr k h h₁ _ _ π σ (fun p => revc (h.upperCircle p))
    (fun p => θc (h.upperCircle p) ≪≫ eqToIso (hobj p)) (fun p => ?_)
    (fun p => by simp only [hn]) (fun p => by simp only [IsSimple.segmentColour, hsσ, hn])
    (fun p => by simp only [IsSimple.segmentColour, hsσ, hsπ]) hpos
    (fun left p => by rw [← hside left p, hq]) τ hlower
  have key : ∀ {i i' : Fin g}, i = i' → HEq (θc i).hom (θc i').hom := by
    rintro i _ rfl; rfl
  exact ((comp_eqToHom_heq _ (hobj _)).trans (key (hn p))).trans (comp_eqToHom_heq _ (hobj _)).symm

variable [Fintype ι]

/-- Renumbered and rotated codes have the same value. -/
theorem categoryValue_eq_of_isRotated (h : c.IsSimple) (e : Fin n ≃ Fin n₁)
    (σ : Fin g ≃ Fin g₁) (τ : Fin g' ≃ Fin g₁')
    (hu : ∀ i, (c.upper i).map e ~r c₁.upper (σ i))
    (hl : ∀ j, (c.lower j).map e ~r c₁.lower (τ j))
    (hs : ∀ p, c₁.isPositive (e p) = c.isPositive p) :
    c₁.categoryValue k J = c.categoryValue k J := by
  have h₁ := h.of_isRotated e σ τ hu hl
  have hcirc : ∀ p, h₁.upperCircle (e p) = σ (h.upperCircle p) := fun p =>
    h₁.upperCircle_eq_iff.2
      ((hu _).mem_iff.1 (List.mem_map_of_mem (h.upperCircle_eq_iff.1 rfl)))
  rw [h.categoryValue_eq k J, h₁.categoryValue_eq k J]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun col₁ => ?_
  congr 1
  · refine (Fintype.prod_equiv σ _ _ fun i => ?_).symm
    have : c.upper i = [] ↔ c₁.upper (σ i) = [] :=
      ⟨fun hi => by simpa [hi] using (hu i).perm.symm,
        fun hi => by simpa [hi] using (hu i).perm⟩
    simp [this]
  · refine h.colouredTerm_segment_congr k J h₁ _ col₁ σ (fun _ => false)
      (fun i => eqToIso rfl) e e hcirc hcirc (fun p => by simp [hs]) (fun left p => ?_) τ hl
    cases hb : (left == c.isPositive p)
    · simp only [sideEnd, hs, hb, cond_false, Bool.false_xor]
      refine Prod.ext ?_ rfl
      apply c₁.nextUpper.injective
      rw [h.nextUpper_of_isRotated h₁ e σ hu, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · simp [sideEnd, hs, hb]

/-- Reversing an upper circle does not change the value. -/
theorem categoryValue_reverseUpper [DecidableEq ι] (hJ : IsCompleteSimpleFamily k J)
    (h : c.IsSimple) (i : Fin g) : (c.reverseUpper i).categoryValue k J = c.categoryValue k J := by
  classical
  obtain ⟨star, hinv, hiso, hdim⟩ := hJ.exists_dual_involution
  have h₁ := h.reverseUpper i
  rw [h.categoryValue_eq k J, h₁.categoryValue_eq k J]
  let E : (Fin g → ι) ≃ (Fin g → ι) :=
    Equiv.piCongrRight fun i' => if i' = i then hinv.toPerm else Equiv.refl ι
  refine (Fintype.sum_equiv E _ _ fun col => ?_).symm
  have hE : ∀ i', E col i' = if i' = i then star (col i') else col i' := fun i' => by
    by_cases hi : i' = i <;> simp [E, hi]
  congr 1
  · refine Finset.prod_congr rfl fun i' _ => ?_
    by_cases hi : i' = i
    · subst hi; simp [hE, hdim, CrossingCode.reverseUpper]
    · simp [hE, hi, CrossingCode.reverseUpper]
  · have hmem : ∀ p, h.upperCircle p = i ↔ p ∈ c.upper i := fun p => h.upperCircle_eq_iff
    have hcirc : ∀ p, h₁.upperCircle p = h.upperCircle p := fun p =>
      h₁.upperCircle_eq_iff.2 (by
        by_cases hp : h.upperCircle p = i
        · simpa [CrossingCode.reverseUpper, hp] using (hmem p).1 hp
        · simpa [CrossingCode.reverseUpper, hp] using h.upperCircle_eq_iff.1 rfl)
    have hσ : ∀ p, h₁.upperCircle ((c.upper i).formPerm p) = h.upperCircle p := fun p => by
      rw [hcirc]
      by_cases hp : p ∈ c.upper i
      · rw [(hmem p).2 hp, (hmem _).2 (List.formPerm_apply_mem_of_mem hp)]
      · rw [List.formPerm_apply_of_notMem hp]
    refine (h.colouredTerm_segment_congr k J h₁ col (E col) id (fun i' => decide (i' = i))
      (fun i' => ?_) (Equiv.refl _) (c.upper i).formPerm hcirc hσ (fun p => ?_) (fun left p => ?_)
      (Equiv.refl _) fun j => by
        simpa [CrossingCode.reverseUpper] using List.IsRotated.refl _).symm
    · by_cases hi : i' = i
      · exact (PivotalCategory.pivotalIso (J (col i'))) ≪≫
          rightDualMapIso (hiso (col i')).some ≪≫ eqToIso (by
            subst hi
            simp only [id_eq, decide_true, Bool.not_true, endObject, signedObject, cond_false]
            exact congrArg (fun x => ((J x)ᘁ : C)) ((hE _).trans (if_pos rfl)).symm)
      · exact eqToIso (by
          simp only [id_eq, hi, decide_false, Bool.not_false, endObject, signedObject, cond_true]
          exact congrArg J ((hE _).trans (if_neg hi)).symm)
    · simp only [Equiv.refl_apply, CrossingCode.reverseUpper, hmem]
      by_cases hp : p ∈ c.upper i <;> simp [hp]
    · simpa only [Equiv.refl_apply, hmem] using h.sideEnd_reverseUpper i left p

end Canon.CrossingCode
