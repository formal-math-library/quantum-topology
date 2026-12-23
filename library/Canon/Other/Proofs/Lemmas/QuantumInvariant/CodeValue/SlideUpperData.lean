import Canon.Other.Proofs.Lemmas.Combinatorics.FormPerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Simple

/-!
# The segments of a slid upper circle

When an upper circle is slid over another on the right, in its direction and at the start of its
list, the new circle first runs along the copy and then along the old one. The segments of all
other circles keep their names.

## Main definitions

* `Canon.CrossingCode.SlideUpperData`: such a slide.

## Main results

* `Canon.CrossingCode.IsSimple.nextUpper_symm_eq`: the predecessor in a list;
* `Canon.CrossingCode.SlideUpperData.nextUpper_symm_mate`,
  `Canon.CrossingCode.SlideUpperData.nextUpper_symm_head`,
  `Canon.CrossingCode.SlideUpperData.nextUpper_symm_old`: the predecessors after the slide.
-/

namespace Canon.CrossingCode

variable {g g' n n₁ : ℕ} {c : CrossingCode g g' n}

/-- Before a crossing on its upper circle is the one listed before it, cyclically. -/
theorem IsSimple.nextUpper_symm_eq (h : c.IsSimple) {i : Fin g} {A B : List (Fin n)} {p : Fin n}
    (hi : c.upper i = A ++ p :: B) :
    c.nextUpper.symm p = A.getLast?.getD ((p :: B).getLast (List.cons_ne_nil _ _)) := by
  have key : ∀ (x : Fin n) (r : List (Fin n)), c.upper i ~r x :: r →
      c.nextUpper x = (r ++ [x]).head (by simp) := by
    intro x r hr
    have hn := hr.perm.nodup_iff.1 (h.nodup_upper i)
    rw [h.nextUpper_apply (hr.mem_iff.2 List.mem_cons_self),
      List.formPerm_eq_of_isRotated (h.nodup_upper i) hr]
    cases r with
    | nil => simp
    | cons y r => simpa using List.formPerm_apply_head x y r hn
  rw [Equiv.symm_apply_eq]
  rcases List.eq_nil_or_concat' A with rfl | ⟨A, a, rfl⟩
  · rcases List.eq_nil_or_concat' B with rfl | ⟨B, b, rfl⟩
    · exact ((key p [] (hi ▸ List.IsRotated.refl _)).trans (by simp)).symm
    · refine ((key b (p :: B) (hi ▸ ?_)).trans (by simp)).symm.trans (congrArg c.nextUpper ?_)
      · simpa using List.isRotated_append (l := p :: B) (l' := [b])
      · simp
  · refine ((key a (p :: B ++ A) (hi ▸ ?_)).trans (by simp)).symm.trans (congrArg c.nextUpper ?_)
    · simpa using List.isRotated_append (l := A) (l' := a :: p :: B)
    · simp

/-- An upper circle slid over another on the right, in its direction, at the start of the list of
the slid circle. -/
structure SlideUpperData (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁) where
  /-- The slid circle. -/
  slid : Fin g
  /-- The circle slid over. -/
  over : Fin g
  /-- The crossings that stay. -/
  old : Fin n → Fin n₁
  /-- The new crossings beside those of the circle slid over. -/
  mate : Fin n → Fin n₁
  slid_ne_over : slid ≠ over
  bijective : Function.Bijective (Sum.elim old fun p : {p // p ∈ c.upper over} => mate p)
  lower_eq : ∀ j, c₁.lower j =
    (c.lower j).flatMap (withCopy old mate c.isPositive (c.upper over) false)
  upper_slid : c₁.upper slid = (c.upper over).map mate ++ (c.upper slid).map old
  upper_of_ne : ∀ i, i ≠ slid → c₁.upper i = (c.upper i).map old
  isPositive_old : ∀ p, c₁.isPositive (old p) = c.isPositive p
  isPositive_mate : ∀ p ∈ c.upper over, c₁.isPositive (mate p) = c.isPositive p

namespace SlideUpperData

variable {c₁ : CrossingCode g g' n₁} (d : SlideUpperData c c₁)

/-- It is a slide for the families exchanged. -/
theorem isSlide (d : SlideUpperData c c₁) : c.swap.IsSlide c₁.swap :=
  ⟨d.slid, d.over, false, false, d.old, d.mate, [], c.upper d.slid, d.slid_ne_over, d.bijective,
    rfl, d.lower_eq, by simpa [CrossingCode.swap] using d.upper_slid, d.upper_of_ne,
    d.isPositive_old, fun p hp => by simpa [CrossingCode.swap] using d.isPositive_mate p hp⟩

include d in
/-- The new code is simple. -/
theorem isSimple (h : c.IsSimple) : c₁.IsSimple :=
  (d.isSlide.isSimple h.swap).swap

/-- The crossings of the new code. -/
theorem cases (x : Fin n₁) : (∃ p, d.old p = x) ∨ ∃ p ∈ c.upper d.over, d.mate p = x := by
  obtain ⟨p | ⟨p, hp⟩, rfl⟩ := d.bijective.2 x
  exacts [.inl ⟨p, rfl⟩, .inr ⟨p, hp, rfl⟩]

/-- The segment before a crossing of the copy. -/
theorem nextUpper_symm_mate (h : c.IsSimple) {A B : List (Fin n)} {p : Fin n}
    (hp : c.upper d.over = A ++ p :: B) :
    c₁.nextUpper.symm (d.mate p) = (A.getLast?.map d.mate).getD
      (((c.upper d.slid).getLast?.map d.old).getD
        (d.mate ((p :: B).getLast (List.cons_ne_nil _ _)))) := by
  rw [(d.isSimple h).nextUpper_symm_eq (i := d.slid) (A := A.map d.mate)
    (B := B.map d.mate ++ (c.upper d.slid).map d.old) (by simp [d.upper_slid, hp]),
    List.getLast?_map]
  refine congrArg _ ?_
  rcases List.eq_nil_or_concat' (c.upper d.slid) with hv | ⟨V, b, hv⟩
  · simp [hv, ← List.map_cons, List.getLast_map]
  · simp [hv]

/-- The segment before the first crossing after the copy. -/
theorem nextUpper_symm_head (h : c.IsSimple) (hl : c.upper d.over ≠ []) {p : Fin n}
    {B : List (Fin n)} (hp : c.upper d.slid = p :: B) :
    c₁.nextUpper.symm (d.old p) = d.mate ((c.upper d.over).getLast hl) := by
  rw [(d.isSimple h).nextUpper_symm_eq (i := d.slid) (A := (c.upper d.over).map d.mate)
    (B := B.map d.old) (by simp [d.upper_slid, hp]), List.getLast?_map,
    List.getLast?_eq_getLast_of_ne_nil hl]
  rfl

/-- Every other segment that stays keeps the one before it. -/
theorem nextUpper_symm_old (h : c.IsSimple) {p : Fin n}
    (hp : ∀ B, c.upper d.slid ≠ p :: B) :
    c₁.nextUpper.symm (d.old p) = d.old (c.nextUpper.symm p) := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_upper p
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hi
  rw [h.nextUpper_symm_eq hAB]
  rcases eq_or_ne i d.slid with rfl | hne
  · rcases List.eq_nil_or_concat' A with rfl | ⟨A, a, rfl⟩
    · exact absurd hAB (hp B)
    rw [(d.isSimple h).nextUpper_symm_eq (i := d.slid)
      (A := (c.upper d.over).map d.mate ++ (A ++ [a]).map d.old) (B := B.map d.old)
      (by simp [d.upper_slid, hAB])]
    simp
  · rw [(d.isSimple h).nextUpper_symm_eq (i := i) (A := A.map d.old) (B := B.map d.old)
      (by simp [d.upper_of_ne i hne, hAB]), List.getLast?_map]
    rcases List.eq_nil_or_concat' A with rfl | ⟨A, a, rfl⟩
    · simp [← List.map_cons, List.getLast_map]
    · simp

end SlideUpperData

end Canon.CrossingCode
