import Canon.Published.Combinatorics.NoncrossingPartition
import Canon.Published.Combinatorics.NoncrossingRestriction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tests for restricting and extending noncrossing partitions

* The restriction to `s` is the coarsest refinement that leaves every point outside `s` alone; it
  is computed for a partition of eight points.
* The partition with a new point is the only one in which this point is alone and the others form
  the old blocks. The rank does not change.
-/

namespace Published.Combinatorics.NoncrossingRestrictionSanity

open NoncrossingPartition

variable {n : ℕ} (p q : _root_.NoncrossingPartition n) (s t : Set (Fin n))

/-- The restriction to `s` is the coarsest noncrossing partition that refines `p` and has every
point outside `s` as a block. -/
theorem le_restrict_iff :
    q ≤ restrict p s ↔ q ≤ p ∧ ∀ a ∉ s, ∀ b, q.1 a b → a = b := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun a ha b hab => ?_⟩
    · rcases h hab with rfl | ⟨-, -, h'⟩
      · exact p.1.refl a
      · exact h'
    · rcases h hab with rfl | ⟨ha', -, -⟩
      · rfl
      · exact absurd ha' ha
  · rintro ⟨h1, h2⟩ a b hab
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · exact Or.inr ⟨ha, hb, h1 hab⟩
      · exact Or.inl (h2 b hb a (q.1.symm hab)).symm
    · exact Or.inl (h2 a ha b hab)

/-- Restricting to all points changes nothing, and restricting to no point gives singletons. -/
theorem restrict_univ_empty : restrict p Set.univ = p ∧ restrict p ∅ = singletons n := by
  refine ⟨Subtype.ext (Setoid.ext fun a b => ⟨?_, fun h => Or.inr ⟨trivial, trivial, h⟩⟩),
    Subtype.ext (Setoid.ext fun a b => ⟨?_, Or.inl⟩)⟩
  · rintro (rfl | ⟨-, -, h⟩)
    · exact p.1.refl a
    · exact h
  · rintro (rfl | ⟨h, -, -⟩)
    · rfl
    · exact h.elim

/-- Restricting twice is restricting to the intersection. -/
theorem restrict_restrict : restrict (restrict p s) t = restrict p (s ∩ t) := by
  refine Subtype.ext (Setoid.ext fun a b => ⟨?_, ?_⟩)
  · rintro (rfl | ⟨ha, hb, rfl | ⟨ha', hb', h⟩⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨ha', ha⟩, ⟨hb', hb⟩, h⟩
  · rintro (rfl | ⟨⟨ha', ha⟩, ⟨hb', hb⟩, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨ha, hb, Or.inr ⟨ha', hb', h⟩⟩

/-- The partition of eight points with the blocks 034, 12, 57 and 6, restricted to the points
0, 1, 3, 5 and 7, has the blocks 03, 57 and the single points 1, 2, 4 and 6. -/
theorem restrict_example
    (h : (Setoid.ker (![0, 1, 1, 0, 0, 2, 3, 2] : Fin 8 → Fin 4)).IsNoncrossing) :
    (restrict ⟨_, h⟩ {0, 1, 3, 5, 7}).1 =
      Setoid.ker (![0, 1, 2, 0, 3, 4, 5, 4] : Fin 8 → Fin 6) := by
  refine Setoid.ext fun a b => ?_
  change (a = b ∨ a ∈ ({0, 1, 3, 5, 7} : Set (Fin 8)) ∧ b ∈ ({0, 1, 3, 5, 7} : Set (Fin 8)) ∧
    (![0, 1, 1, 0, 0, 2, 3, 2] : Fin 8 → Fin 4) a = ![0, 1, 1, 0, 0, 2, 3, 2] b) ↔
    (![0, 1, 2, 0, 3, 4, 5, 4] : Fin 8 → Fin 6) a = ![0, 1, 2, 0, 3, 4, 5, 4] b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a b
  decide

/-- Old points lie in one block when they did before. -/
theorem insertSingleton_succAbove (i : Fin (n + 1)) (a b : Fin n) :
    (insertSingleton i p).1 (i.succAbove a) (i.succAbove b) ↔ p.1 a b := by
  constructor
  · rintro (h | ⟨x, y, hx, hy, h⟩)
    · rw [i.succAbove_right_injective h]
    · rwa [i.succAbove_right_injective hx, i.succAbove_right_injective hy] at h
  · exact fun h => Or.inr ⟨a, b, rfl, rfl, h⟩

/-- The new point is alone in its block. -/
theorem eq_of_insertSingleton (i b : Fin (n + 1)) (h : (insertSingleton i p).1 i b) : b = i := by
  rcases h with h | ⟨x, y, hx, -, -⟩
  · exact h.symm
  · exact absurd hx (i.succAbove_ne x)

/-- These two properties determine the partition. -/
theorem eq_insertSingleton_iff (i : Fin (n + 1)) (r : _root_.NoncrossingPartition (n + 1)) :
    r = insertSingleton i p ↔
      (∀ b, r.1 i b → b = i) ∧ ∀ a b, r.1 (i.succAbove a) (i.succAbove b) ↔ p.1 a b := by
  constructor
  · rintro rfl
    exact ⟨eq_of_insertSingleton p i, insertSingleton_succAbove p i⟩
  · rintro ⟨h1, h2⟩
    refine Subtype.ext (Setoid.ext fun a b => ?_)
    induction a using i.succAboveCases with
    | x =>
      exact ⟨fun h => Or.inl (h1 b h).symm, fun h => by
        rw [eq_of_insertSingleton p i b h]⟩
    | p a =>
      induction b using i.succAboveCases with
      | x =>
        exact ⟨fun h => Or.inl (h1 _ (r.1.symm h)), fun h => by
          rw [eq_of_insertSingleton p i _ ((insertSingleton i p).1.symm h)]⟩
      | p b => rw [h2, insertSingleton_succAbove]

/-- A new point between the two points of one block: the blocks are 02 and 1. -/
theorem insertSingleton_example :
    (insertSingleton 1 (oneBlock 2)).1 = Setoid.ker (![0, 1, 0] : Fin 3 → Fin 2) := by
  have h : (Setoid.ker (![0, 1, 0] : Fin 3 → Fin 2)).IsNoncrossing := fun a b c d => by omega
  refine (congrArg Subtype.val ((eq_insertSingleton_iff (oneBlock 2) 1 ⟨_, h⟩).2 ⟨?_, ?_⟩)).symm
  · change ∀ b, (![0, 1, 0] : Fin 3 → Fin 2) 1 = ![0, 1, 0] b → b = 1
    decide
  · change ∀ a b, (![0, 1, 0] : Fin 3 → Fin 2) (Fin.succAbove 1 a) = ![0, 1, 0] (Fin.succAbove 1 b) ↔
      True
    decide

/-- A new point that is a block by itself does not change the rank. -/
theorem rank_insertSingleton (i : Fin (n + 1)) : rank (insertSingleton i p) = rank p := by
  have h (m : ℕ) (r : Setoid (Fin m)) : r.classes.ncard = Nat.card (Quotient r) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Setoid.quotientEquivClasses r)]
  let f : Fin (n + 1) → Option (Quotient p.1) := i.insertNth none fun x => some ⟦x⟧
  have hi : f i = none := Fin.insertNth_apply_same _ _ _
  have ha (x : Fin n) : f (i.succAbove x) = some ⟦x⟧ := Fin.insertNth_apply_succAbove _ _ _ _
  have hf : Function.Surjective f := by
    rintro (_ | ⟨⟨x⟩⟩)
    · exact ⟨i, hi⟩
    · exact ⟨i.succAbove x, ha x⟩
  have hker : (insertSingleton i p).1 = Setoid.ker f := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def]
    induction a using i.succAboveCases with
    | x =>
      induction b using i.succAboveCases with
      | x => exact ⟨fun _ => rfl, fun _ => (insertSingleton i p).1.refl i⟩
      | p b =>
        rw [hi, ha]
        exact ⟨fun h => absurd (eq_of_insertSingleton p i _ h) (i.succAbove_ne b), nofun⟩
    | p a =>
      induction b using i.succAboveCases with
      | x =>
        rw [hi, ha]
        exact ⟨fun h => absurd (eq_of_insertSingleton p i _ ((insertSingleton i p).1.symm h))
          (i.succAbove_ne a), nofun⟩
      | p b => rw [ha, ha, insertSingleton_succAbove, Option.some_inj, Quotient.eq]
  rw [rank, rank, h, h, hker, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf),
    Finite.card_option, Nat.add_sub_add_right]

/-- Taking the new point out of its block changes nothing. -/
theorem restrict_insertSingleton (i : Fin (n + 1)) :
    restrict (insertSingleton i p) {i}ᶜ = insertSingleton i p := by
  refine le_antisymm ((le_restrict_iff _ _ _).1 le_rfl).1 ((le_restrict_iff _ _ _).2
    ⟨le_rfl, fun a ha b h => ?_⟩)
  obtain rfl : a = i := not_not.1 ha
  exact (eq_of_insertSingleton p a b h).symm

end Published.Combinatorics.NoncrossingRestrictionSanity
