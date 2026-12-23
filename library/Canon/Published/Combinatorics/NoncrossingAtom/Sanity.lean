/-
Tests for the noncrossing partitions with a single edge.
-/
import Canon.Published.Combinatorics.NoncrossingAtom
import Mathlib.Data.Set.Card
import Mathlib.Order.Cover

/-!
# Tests for the atoms of the lattice of noncrossing partitions

Two different points lie in one block of `atom i j` exactly when they are `i` and `j`.  The
partitions `atom i j` with `i ≠ j` are the noncrossing partitions that cover the partition into
single points, and they have rank one.
-/

namespace Published.Combinatorics.NoncrossingAtomSanity

open NoncrossingPartition

variable {n : ℕ}

/-- Property. Two points lie in one block when they are equal or are `i` and `j`. -/
theorem atom_iff (i j a b : Fin n) :
    (atom i j).1 a b ↔ a = b ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
  constructor
  · rintro (rfl | ⟨rfl | rfl, rfl | rfl, -⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl, Or.inr rfl, trivial⟩
    · exact Or.inr ⟨Or.inr rfl, Or.inl rfl, trivial⟩

/-- Value. In the partition of six points with the edge from `1` to `4`, the points `1` and `4` lie
in one block, and neither of them lies in one block with the point `2` between them. -/
theorem atom_one_four :
    (atom (1 : Fin 6) 4).1 1 4 ∧ ¬ (atom (1 : Fin 6) 4).1 1 2 ∧ ¬ (atom (1 : Fin 6) 4).1 2 4 := by
  rw [atom_iff, atom_iff, atom_iff]
  decide

/-- Property. The order of the two points does not matter. -/
theorem atom_comm (i j : Fin n) : atom i j = atom j i :=
  Subtype.ext (Setoid.ext fun a b => by rw [atom_iff, atom_iff, or_comm (a := a = i ∧ b = j)])

/-- Degenerate case. Without an edge the blocks are single points. -/
theorem atom_self (i : Fin n) : atom i i = singletons n :=
  Subtype.ext (Setoid.ext fun a b => (atom_iff i i a b).trans
    ⟨fun h => h.elim id (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl), Or.inl⟩)

/-- Property. The partition with the edge from `i` to `j` is the least one in which `i` and `j` lie
in one block. -/
theorem atom_le_iff (i j : Fin n) (p : _root_.NoncrossingPartition n) :
    atom i j ≤ p ↔ p.1 i j := by
  constructor
  · intro h
    exact h ((atom_iff i j i j).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · intro h a b hab
    rcases (atom_iff i j a b).1 hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p.1.refl a
    · exact h
    · exact p.1.symm h

/-- Property. The noncrossing partitions with a single edge are the atoms of the lattice: they are
the partitions that cover the least one, the partition into single points. -/
theorem covBy_singletons_iff (p : _root_.NoncrossingPartition n) :
    singletons n ⋖ p ↔ ∃ i j, i ≠ j ∧ p = atom i j := by
  have hbot : ∀ q : _root_.NoncrossingPartition n, singletons n ≤ q := fun q =>
    show ⊥ ≤ q.1 from bot_le
  have hlt : ∀ q : _root_.NoncrossingPartition n, singletons n < q ↔ ∃ i j, i ≠ j ∧ q.1 i j := by
    intro q
    constructor
    · intro h
      by_contra hne
      push Not at hne
      refine h.not_ge fun a b hab => ?_
      by_contra hab'
      exact hne a b hab' hab
    · rintro ⟨i, j, hij, h⟩
      exact lt_of_le_of_ne (hbot q) fun he => hij (by rw [← he] at h; exact h)
  constructor
  · intro h
    obtain ⟨i, j, hij, hp⟩ := (hlt p).1 h.lt
    refine ⟨i, j, hij, ?_⟩
    rcases ((atom_le_iff i j p).2 hp).lt_or_eq with h' | h'
    · exact absurd h' (h.2 ((hlt _).2 ⟨i, j, hij, (atom_iff i j i j).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
    · exact h'.symm
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨(hlt _).2 ⟨i, j, hij, (atom_iff i j i j).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, fun q hq h => ?_⟩
    obtain ⟨a, b, hab, hq'⟩ := (hlt q).1 hq
    refine h.not_ge ?_
    rw [atom_le_iff]
    rcases (atom_iff i j a b).1 (h.le hq') with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hab
    · exact hq'
    · exact q.1.symm hq'

/-- Property. The noncrossing partitions with a single edge have rank one. -/
theorem rank_atom {i j : Fin n} (hij : i ≠ j) : rank (atom i j) = 1 := by
  have hker : (atom i j).1 = Setoid.ker fun a => if a = j then i else a := by
    refine Setoid.ext fun a b => (atom_iff i j a b).trans ?_
    change _ ↔ (if a = j then i else a) = if b = j then i else b
    by_cases ha : a = j <;> by_cases hb : b = j
    · simp [ha, hb]
    · have hb' : ¬ j = b := fun h => hb h.symm
      simp [ha, hb, hb', hij.symm, eq_comm]
    · simp [ha, hb, hij.symm]
    · simp [ha, hb]
  have hr : Set.range (fun a : Fin n => if a = j then i else a) = {j}ᶜ := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hb : b = j
      · simp [hb, hij]
      · simp [hb]
    · intro ha
      exact ⟨a, if_neg ha⟩
  have hc : (atom i j).1.classes.ncard = n - 1 := by
    rw [hker, ← Nat.card_coe_set_eq, Nat.card_congr ((Setoid.quotientEquivClasses _).symm.trans
      (Setoid.quotientKerEquivRange _)), Nat.card_coe_set_eq, hr, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hn : 0 < n := i.pos
  rw [rank, hc]
  omega

end Published.Combinatorics.NoncrossingAtomSanity
