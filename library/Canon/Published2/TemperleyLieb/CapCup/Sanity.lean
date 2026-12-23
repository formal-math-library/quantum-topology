import Canon.Published2.TemperleyLieb.CapCup
import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Published2.PlanarDiagram
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Mathlib.Tactic

/-!
# Tests for caps and cups among vertical strands
-/

namespace Published2.TemperleyLieb.CapCupSanity

open TemperleyLiebB Sum

variable {l m n : ℕ}

/-! ### Which points are joined -/

/-- The arc of the cap joins the bottom points `i` and `i + 1`. -/
theorem capAt_inl (i : ℕ) (h : i ≤ n) :
    (capAt i h).1 (inl ⟨i, by omega⟩) = inl ⟨i + 1, by omega⟩ :=
  capAtPartner_inl_left h

/-- The strands beside the cap keep their order: the `j`-th top point lies above the bottom point
`j`, if it is on the left of the cap, and otherwise above the bottom point `j + 2`. -/
theorem capAt_inr (i : ℕ) (h : i ≤ n) (j : Fin n) :
    (capAt i h).1 (inr j) = inl ⟨if (j : ℕ) < i then j else j + 2, by split_ifs <;> omega⟩ :=
  congrArg inl (Fin.ext (skipTwo_val i j))

/-- The arc of the cup joins the top points `i` and `i + 1`. -/
theorem cupAt_inr (i : ℕ) (h : i ≤ n) :
    (cupAt i h).1 (inr ⟨i, by omega⟩) = inr ⟨i + 1, by omega⟩ :=
  congrArg Sum.swap (capAtPartner_inl_left h)

/-- The `j`-th bottom point of the cup lies below the top point `j` or `j + 2`. -/
theorem cupAt_inl (i : ℕ) (h : i ≤ n) (j : Fin n) :
    (cupAt i h).1 (inl j) = inr ⟨if (j : ℕ) < i then j else j + 2, by split_ifs <;> omega⟩ :=
  congrArg inr (Fin.ext (skipTwo_val i j))

/-- A cap between two strands: of the bottom points `0, 1, 2, 3` the middle two are joined, and the
outer two lie below the top points. -/
theorem capAt_one_two : (capAt 1 one_le_two).1 =
    Sum.elim ![inr 0, inl 2, inl 1, inr 1] ![inl 0, inl 3] := by
  decide

/-- The three cups among two strands are different diagrams. -/
theorem cupAt_two_ne : cupAt 0 (Nat.zero_le 2) ≠ cupAt 1 one_le_two ∧
    cupAt 0 (Nat.zero_le 2) ≠ cupAt 2 le_rfl ∧ cupAt 1 one_le_two ≠ cupAt 2 le_rfl := by
  decide

/-- With no strand beside them, the cap and the cup are the elementary planar diagrams. -/
theorem capAt_zero_zero :
    capAt 0 (le_refl 0) = PlanarDiagram.cap ∧ cupAt 0 (le_refl 0) = PlanarDiagram.cup := by
  decide

/-- The cap and the cup are the diagrams of the same name among the lemmas on diagrams. -/
theorem capAt_eq_cupAt_eq (i : ℕ) (h : i ≤ n) :
    capAt i h = Diagram.capAt i h ∧ cupAt i h = Diagram.cupAt i h :=
  ⟨rfl, rfl⟩

/-! ### The relations between caps and cups -/

/-- The cup stacked on the cap at the same places is the standard generator of the Temperley–Lieb
algebra. -/
theorem capAt_comp_cupAt (i : ℕ) (h : i ≤ n) :
    (capAt i h).comp (cupAt i h) = Diagram.cupCap i (by omega) ∧
      (capAt i h).loops (cupAt i h) = 0 :=
  Diagram.capAt_comp_cupAt i h

/-- Two equal stackings have the same diagram and the same number of loops. -/
theorem pair_eq {a : Diagram l m} {b : Diagram m n} {c : Diagram l n} {t : ℕ}
    (h : stack a.1 b.1 = (c.1, t)) : a.comp b = c ∧ a.loops b = t :=
  ⟨Subtype.ext (congrArg Prod.fst h), congrArg Prod.snd h⟩

/-- The cap stacked on the cup at the same places closes one loop beside vertical strands. -/
theorem cupAt_comp_capAt (i : ℕ) (h : i ≤ n) :
    (cupAt i h).comp (capAt i h) = Diagram.id n ∧ (cupAt i h).loops (capAt i h) = 1 := by
  have hr : (cupAt i h).1 (inr ⟨i, by omega⟩) = inr ⟨i + 1, by omega⟩ := cupAt_inr i h
  have key := stack_capAtPartner_eq h (f := (cupAt i h).1) (g := idPartner n)
    (Diagram.isPairing _) (Diagram.isPairing (Diagram.id n)) fun x => ?_
  · rw [if_pos hr] at key
    exact pair_eq (a := cupAt i h) (b := capAt i h) (c := Diagram.id n) key
  · have hl : (cupAt i h).1 (inr ⟨i + 1, by omega⟩) = inr ⟨i, by omega⟩ :=
      congrArg Sum.swap (capAtPartner_inl_right h)
    have f1 : ∀ k : Fin n, (cupAt i h).1 (inl k) = inr (skipTwo i k) := fun _ => rfl
    have f2 : ∀ k : Fin n, (cupAt i h).1 (inr (skipTwo i k)) = inl k := fun k =>
      congrArg Sum.swap (capAtPartner_inl_skipTwo h k)
    have h1 : ∀ k : Fin n, (inr (skipTwo i k) : Fin n ⊕ Fin (n + 2)) ≠ inr ⟨i, by omega⟩ :=
      fun k e => skipTwo_ne_left i k (congrArg Fin.val (inr_injective e))
    have h2 : ∀ k : Fin n, (inr (skipTwo i k) : Fin n ⊕ Fin (n + 2)) ≠ inr ⟨i + 1, by omega⟩ :=
      fun k e => skipTwo_ne_right i k (congrArg Fin.val (inr_injective e))
    rcases x with k | k
    · change inr (skipTwo i k) = splice (cupAt i h).1 _ _ (inl k)
      unfold splice
      rw [if_neg (by simp), f1, if_neg (h1 k), if_neg (h2 k)]
    · change inl k = splice (cupAt i h).1 _ _ (inr (skipTwo i k))
      unfold splice
      rw [if_neg (not_or.2 ⟨h1 k, h2 k⟩), f2, if_neg inl_ne_inr, if_neg inl_ne_inr]

/-- A cup and the cap beside it straighten to vertical strands, and no loop is closed. -/
theorem cupAt_comp_capAt_succ (i : ℕ) (h : i + 1 ≤ n) :
    (cupAt i (Nat.le_of_succ_le h)).comp (capAt (i + 1) h) = Diagram.id n ∧
      (cupAt i (Nat.le_of_succ_le h)).loops (capAt (i + 1) h) = 0 := by
  have hi : i ≤ n := Nat.le_of_succ_le h
  set f := (cupAt i hi).1 with hf
  have f1 : ∀ k : Fin n, f (inl k) = inr (skipTwo i k) := fun _ => rfl
  have f2 : ∀ k : Fin n, f (inr (skipTwo i k)) = inl k := fun k =>
    congrArg Sum.swap (capAtPartner_inl_skipTwo hi k)
  have f3 : f (inr ⟨i, by omega⟩) = inr ⟨i + 1, by omega⟩ := cupAt_inr i hi
  have f4 : f (inr ⟨i + 1, by omega⟩) = inr ⟨i, by omega⟩ :=
    congrArg Sum.swap (capAtPartner_inl_right hi)
  have f5 : f (inr ⟨i + 1 + 1, by omega⟩) = inl ⟨i, by omega⟩ := by
    rw [← f2]
    exact congrArg (fun x => f (inr x)) (Fin.ext (by simp [skipTwo_val]))
  have key := stack_capAtPartner_eq h (f := f) (g := idPartner n)
    (Diagram.isPairing _) (Diagram.isPairing (Diagram.id n)) fun x => ?_
  · have := pair_eq (a := cupAt i hi) (b := capAt (i + 1) h) (c := Diagram.id n) key
    refine ⟨this.1, this.2.trans (if_neg ?_)⟩
    rw [f4]
    simp [Fin.ext_iff]
    omega
  · have s1 := skipTwo_val (n := n) i
    have s2 := skipTwo_val (n := n) (i + 1)
    have e1 : ∀ k : Fin n, (k : ℕ) = i → skipTwo (i + 1) k = ⟨i, by omega⟩ := fun k hk =>
      Fin.ext (by rw [s2, if_pos (by omega), hk])
    have e2 : ∀ k : Fin n, (k : ℕ) ≠ i → skipTwo (i + 1) k = skipTwo i k := fun k hk =>
      Fin.ext (by rw [s1, s2]; split_ifs <;> omega)
    have e3 : ∀ k : Fin n, (k : ℕ) ≠ i → (skipTwo i k : ℕ) ≠ i + 1 + 1 := fun k hk => by
      rw [s1]; split_ifs <;> omega
    rcases x with k | k
    · change inr (skipTwo (i + 1) k) = splice f _ _ (inl k)
      unfold splice
      rw [if_neg (by simp), f1, f4, f5,
        if_neg (fun e => skipTwo_ne_right i k (congrArg Fin.val (inr_injective e)))]
      by_cases hk : (k : ℕ) = i
      · rw [if_pos (congrArg inr (Fin.ext (by rw [s1, if_neg (by omega), hk]))), e1 k hk]
      · rw [if_neg (fun e => e3 k hk (congrArg Fin.val (inr_injective e))), e2 k hk]
    · change inl k = splice f _ _ (inr (skipTwo (i + 1) k))
      unfold splice
      rw [if_neg, f4, f5]
      · by_cases hk : (k : ℕ) = i
        · rw [e1 k hk, f3, if_pos rfl]
          exact congrArg inl (Fin.ext hk)
        · rw [e2 k hk, f2, if_neg inl_ne_inr, if_neg inl_ne_inr]
      · rintro (e | e)
        · exact skipTwo_ne_left (i + 1) k (congrArg Fin.val (inr_injective e))
        · exact skipTwo_ne_right (i + 1) k (congrArg Fin.val (inr_injective e))

/-! ### Inserted caps -/

/-- Inserting a cap adds an arc between the bottom points `i` and `i + 1`. -/
theorem insertCap_inl (i : ℕ) (h : i ≤ m) (d : Diagram m n) :
    (insertCap i h d).1 (inl ⟨i, by omega⟩) = inl ⟨i + 1, by omega⟩ :=
  (capAtPartner_stack_spec h (Diagram.isPairing d)).1

/-- Inserting a cap leaves the other arcs as they are, with their bottom points renumbered, and
closes no loop. -/
theorem insertCap_map (i : ℕ) (h : i ≤ m) (d : Diagram m n) :
    (∀ x, (insertCap i h d).1 (Sum.map (skipTwo i) id x) = Sum.map (skipTwo i) id (d.1 x)) ∧
      (capAt i h).loops d = 0 :=
  (capAtPartner_stack_spec h (Diagram.isPairing d)).2

/-- A diagram in which the bottom points `i` and `i + 1` are joined has that cap inserted below
exactly one diagram. -/
theorem existsUnique_insertCap (i : ℕ) (h : i ≤ m) (D : Diagram (m + 2) n)
    (hD : D.1 (inl ⟨i, by omega⟩) = inl ⟨i + 1, by omega⟩) : ∃! d, insertCap i h d = D := by
  refine ⟨(cupAt i h).comp D, ?_, fun d hd => ?_⟩
  · change (capAt i h).comp ((cupAt i h).comp D) = D
    rw [← Diagram.comp_assoc, (capAt_comp_cupAt i h).1]
    exact Diagram.cupCap_comp_of_bottom_arc i (by omega) D hD
  · rw [← hd]
    change d = (cupAt i h).comp ((capAt i h).comp d)
    rw [← Diagram.comp_assoc, (cupAt_comp_capAt i h).1, Diagram.id_comp]

/-- Four points on the bottom edge: a cap inserted on the left or on the right of an arc gives two
arcs beside each other, and a cap inserted inside it gives two nested arcs. -/
theorem insertCap_arcDown :
    insertCap 0 (Nat.zero_le 2) Diagram.arcDown = insertCap 2 le_rfl Diagram.arcDown ∧
      insertCap 0 (Nat.zero_le 2) Diagram.arcDown ≠ insertCap 1 one_le_two Diagram.arcDown := by
  have e0 := (insertCap_map 0 (Nat.zero_le 2) Diagram.arcDown).1
  constructor
  · obtain ⟨d, hd, -⟩ := existsUnique_insertCap 2 le_rfl _ (e0 (inl 0))
    have hs : ∀ d : Diagram 2 0, d = Diagram.arcDown := by decide
    rw [← hd, hs d]
  · intro e
    rw [e] at e0
    exact absurd (inl_injective (((insertCap_map 1 one_le_two Diagram.arcDown).1 (inl 1)).symm.trans
      (e0 (inl 1)))) (by decide)

end Published2.TemperleyLieb.CapCupSanity
