import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Invariance

/-!
# All upper circles reversed

## Main definitions

* `Canon.CrossingCode.reverseUppers`: the code with every upper circle reversed.

## Main results

* `Canon.CrossingCode.categoryValue_reverseUppers`: it has the same value in a spherical category.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CrossingCode

variable {g g' n : ℕ}

/-- All upper circles reversed, so all signs changed. -/
def reverseUppers (c : CrossingCode g g' n) : CrossingCode g g' n :=
  ⟨fun i => (c.upper i).reverse, c.lower, fun p => !c.isPositive p⟩

variable {c : CrossingCode g g' n}

/-- Reversing all upper circles keeps the code simple. -/
theorem IsSimple.reverseUppers (h : c.IsSimple) : c.reverseUppers.IsSimple where
  nodup_upper i := List.nodup_reverse.2 (h.nodup_upper i)
  nodup_lower := h.nodup_lower
  existsUnique_upper p := by simpa [CrossingCode.reverseUppers] using h.existsUnique_upper p
  existsUnique_lower := h.existsUnique_lower

/-- The predecessor on a reversed circle is the successor. -/
theorem IsSimple.nextUpper_symm_reverseUppers (h : c.IsSimple) {i : Fin g} {p : Fin n}
    (hp : p ∈ c.upper i) : c.reverseUppers.nextUpper.symm p = (c.upper i).formPerm p := by
  rw [Equiv.symm_apply_eq, h.reverseUppers.nextUpper_apply (i := i)
    (List.mem_reverse.2 (List.formPerm_apply_mem_of_mem hp))]
  simp [CrossingCode.reverseUppers, List.formPerm_reverse, Equiv.Perm.inv_def]

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type t} [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- Reversing all upper circles keeps the value. -/
theorem categoryValue_reverseUppers (hJ : IsCompleteSimpleFamily k J) (h : c.IsSimple) :
    c.reverseUppers.categoryValue k J = c.categoryValue k J := by
  classical
  have key : ∀ L : List (Fin g), L.Nodup →
      let c' := L.foldr (fun i d => d.reverseUpper i) c
      c'.IsSimple ∧ c'.categoryValue k J = c.categoryValue k J ∧ c'.lower = c.lower ∧
        (∀ i, c'.upper i = if i ∈ L then (c.upper i).reverse else c.upper i) ∧
        ∀ p, c'.isPositive p = if h.upperCircle p ∈ L then !c.isPositive p else c.isPositive p := by
    intro L hL
    induction L with
    | nil => exact ⟨h, rfl, rfl, fun i => by simp, fun p => by simp⟩
    | cons a L ih =>
      obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
      obtain ⟨hs, hv, hl, hu, hp⟩ := ih hL
      set c' := L.foldr (fun i d => d.reverseUpper i) c
      have hua : c'.upper a = c.upper a := by rw [hu, if_neg ha]
      refine ⟨hs.reverseUpper a, (categoryValue_reverseUpper k J hJ hs a).trans hv, hl,
        fun i => ?_, fun p => ?_⟩
      · show Function.update c'.upper a (c'.upper a).reverse i = _
        by_cases hi : i = a
        · subst hi; simp [hua]
        · simp [hu, hi]
      · show (bif decide (p ∈ c'.upper a) then !c'.isPositive p else c'.isPositive p) = _
        rw [hua, hp]
        by_cases hpa : p ∈ c.upper a
        · simp [hpa, h.upperCircle_eq_iff.2 hpa, ha]
        · simp [hpa, show h.upperCircle p ≠ a from fun e => hpa (h.upperCircle_eq_iff.1 e)]
  obtain ⟨-, hv, hl, hu, hp⟩ := key _ (List.nodup_finRange g)
  have he : (List.finRange g).foldr (fun i d => d.reverseUpper i) c = c.reverseUppers := by
    revert hl hu hp
    generalize (List.finRange g).foldr (fun i d => d.reverseUpper i) c = d
    obtain ⟨u, l, s⟩ := d
    intro hl hu hp
    simp only [CrossingCode.reverseUppers, CrossingCode.mk.injEq]
    exact ⟨funext fun i => by simpa using hu i, hl, funext fun p => by simpa using hp p⟩
  rwa [he] at hv

end Canon.CrossingCode

end
