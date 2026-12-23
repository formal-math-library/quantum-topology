/-
Tests for reduced words of permutations.
-/
import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.SortBraid
import Canon.RingTheory.NilCoxeter
import Canon.StandardForms.JimboHecke

/-!
# Tests for reduced words

Examples and non-examples on three points, the link with the number of inversions and with the
reduced words of the nilCoxeter ring, existence, and the independence of the positive braid from
the word.
-/

namespace StandardForms.JimboHecke.Sanity

open Braid.BraidGroup

variable {m : ℕ}

/-- The permutation of the positive braid of a word is the product of the transpositions of
neighbours named by the letters. -/
theorem toPerm_prod_eq_wordPerm (w : List (Fin m)) :
    toPerm (m + 1) (w.map fun i : Fin m => σ (n := m + 1) i).prod = Garside.Perm.wordPerm w := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => toPerm_σ (n := m + 1) i)

/-- Link. A word is reduced exactly when it writes the permutation and has as many letters as
the permutation has inversions. -/
theorem isReducedWord_iff_invCount (π : Equiv.Perm (Fin (m + 1))) (w : List (Fin m)) :
    IsReducedWord π w ↔
      Garside.Perm.wordPerm w = π ∧ w.length = Garside.Perm.invCount π := by
  rw [← NilCoxeterRing.isReducedWord_iff]
  exact and_congr (by rw [← toPerm_prod_eq_wordPerm])
    (forall_congr' fun v => by rw [← toPerm_prod_eq_wordPerm])

/-- Property. Every permutation has a reduced word. -/
theorem exists_isReducedWord (π : Equiv.Perm (Fin (m + 1))) :
    ∃ w : List (Fin m), IsReducedWord π w := by
  obtain ⟨w, hw, hr⟩ := Garside.Perm.exists_isReduced π
  exact ⟨w, (isReducedWord_iff_invCount π w).2 ⟨hw, by rw [← hw]; exact hr.symm⟩⟩

/-- Property. The product of the Artin generators along a reduced word does not depend on the
word: it is the positive braid of the permutation. -/
theorem prod_eq_positivePermBraid {π : Equiv.Perm (Fin (m + 1))} {w : List (Fin m)}
    (h : IsReducedWord π w) :
    (w.map fun i : Fin m => σ (n := m + 1) i).prod = Hecke.positivePermBraid π := by
  obtain ⟨hw, hl⟩ := (isReducedWord_iff_invCount π w).1 h
  subst hw
  exact (Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hl.symm).symm

/-- Property. The empty word is the only reduced word of the identity. -/
theorem isReducedWord_one_iff (w : List (Fin m)) :
    IsReducedWord (1 : Equiv.Perm (Fin (m + 1))) w ↔ w = [] := by
  rw [isReducedWord_iff_invCount, Garside.Perm.invCount_one]
  refine ⟨fun h => List.length_eq_zero_iff.1 h.2, ?_⟩
  rintro rfl
  exact ⟨rfl, rfl⟩

/-- Example. A single letter is a reduced word of its transposition. -/
theorem isReducedWord_single (i : Fin m) :
    IsReducedWord (Equiv.swap i.castSucc i.succ) [i] := by
  rw [isReducedWord_iff_invCount]
  refine ⟨by simp [Garside.Perm.wordPerm_cons, Garside.Perm.adjSwap], ?_⟩
  exact (Garside.Perm.invCount_adjSwap i).symm

/-- Non-example. Twice the same letter writes the identity but is not a reduced word of it. -/
theorem not_isReducedWord_square (i : Fin m) :
    toPerm (m + 1) (σ (n := m + 1) i * σ (n := m + 1) i) = 1 ∧
      ¬ IsReducedWord (1 : Equiv.Perm (Fin (m + 1))) [i, i] := by
  refine ⟨?_, fun h => by simpa using (isReducedWord_one_iff [i, i]).1 h⟩
  rw [← pow_two]
  exact toPerm_σ_sq (n := m + 1) i

/-- Example. The reversal of three points has the two reduced words `0 1 0` and `1 0 1`. -/
theorem isReducedWord_rev_three :
    IsReducedWord (Fin.revPerm : Equiv.Perm (Fin 3)) [0, 1, 0] ∧
      IsReducedWord (Fin.revPerm : Equiv.Perm (Fin 3)) [1, 0, 1] := by
  constructor <;> refine (isReducedWord_iff_invCount (m := 2) _ _).2 ⟨by decide, by decide⟩

/-- Convention. The word `0 1` writes the composite of the two transpositions, the right one
acting first: the cycle `0 ↦ 1 ↦ 2 ↦ 0`, of which it is a reduced word and `1 0` is none. -/
theorem isReducedWord_cycle_three :
    finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ IsReducedWord (finRotate 3) [0, 1] ∧
      ¬ IsReducedWord (finRotate 3) [1, 0] := by
  refine ⟨by decide, by decide, (isReducedWord_iff_invCount (m := 2) _ _).2
    ⟨by decide, by decide⟩, fun h => ?_⟩
  exact absurd ((isReducedWord_iff_invCount (m := 2) _ _).1 h).1 (by decide)

/-- Non-example. A reduced word of one permutation is a reduced word of no other: `0` is not a
reduced word of the transposition of the last two of three points. -/
theorem not_isReducedWord_other :
    ¬ IsReducedWord (Equiv.swap (1 : Fin 3) 2) [0] := fun h =>
  absurd ((isReducedWord_iff_invCount (m := 2) _ _).1 h).1 (by decide)

end StandardForms.JimboHecke.Sanity
