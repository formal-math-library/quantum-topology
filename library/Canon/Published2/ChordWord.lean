/-
Words of chord diagrams on lines and circles, and the configurations of the four-term relation.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# Words of chord diagrams

A chord diagram on oriented lines and circles is written down by naming its chords and reading, for
each line and each circle, the names of the chords that are met along it.  Every name is read twice.
The diagram determines the words up to the names and up to the starting points on the circles.

## Main definitions

* `Published2.ChordWord L C α`: the words of a chord diagram on the lines `L` and the circles `C`
  whose chords have the names `α`.
* `Published2.ChordWord.Equivalent`: two families of words belong to the same chord diagram.
* `Published2.FourTermData L C α`: a configuration of the four-term relation.
* `Published2.FourTermData.relator`: the alternating sum of the four diagrams of a configuration.
-/

namespace Published2

variable (L C α : Type*) [Fintype L] [Fintype C] [DecidableEq α]

/-- The words of a chord diagram on oriented lines and circles, the lines numbered by `L` and the
circles by `C`, whose chords are named by the letters `α`: for every line and every circle the word
of the names of the chords met along it in the direction of its orientation, starting anywhere on a
circle.  Each letter occurs exactly twice in all the words together, at the two ends of the chord
that it names.

See more: cdm-vassiliev-book p.119
See more: cdm-vassiliev-book p.115
See more: cdm-vassiliev-book p.116
See more: chmutov-duzhin-kontsevich-integral p.2
See more: le-murakami-universal-vk p.3
Convention: the lines, the circles and the chords are numbered by any finite types; a diagram with `n` chords on `p` lines and `q` circles has `n` letters and `p + q` words. -/
structure ChordWord where
  /-- The words along the lines and along the circles. -/
  word : L ⊕ C → List α
  /-- Each letter occurs exactly twice. -/
  count_eq_two : ∀ a, ∑ c, (word c).count a = 2

variable {L C α}

/-- Two families of words belong to the same chord diagram: after renaming the chords of the first
one by a bijection, the words along each line are equal and the words along each circle differ by a
cyclic rotation.

See more: cdm-vassiliev-book p.119
See more: cdm-vassiliev-book p.115
See more: cdm-vassiliev-book p.116
See more: chmutov-duzhin-kontsevich-integral p.2
See more: le-murakami-universal-vk p.3
Convention: the lines and the circles keep their numbers and orientations; rotating the word of a circle is choosing another starting point on it. -/
def ChordWord.Equivalent (w v : ChordWord L C α) : Prop :=
  ∃ σ : Equiv.Perm α, (∀ l, (w.word (.inl l)).map σ = v.word (.inl l)) ∧
    ∀ c, (w.word (.inr c)).map σ ~r v.word (.inr c)

variable (L C α)

/-- A configuration of the four-term relation: a chord diagram in which one end of a chord, the
*moving* chord, is missing, and another chord of it, the *fixed* one.  There are four places for the
missing end: directly before and directly after either end of the fixed chord.

See more: cdm-vassiliev-book p.98
See more: cdm-vassiliev-book p.154
Convention: the diagram is written by words along the lines and the circles in which the moving chord is named once and every other chord twice; the ends of the chords may lie on any lines and circles. -/
structure FourTermData where
  /-- The words along the lines and along the circles, without the missing end. -/
  word : L ⊕ C → List α
  /-- The moving chord. -/
  moving : α
  /-- The fixed chord. -/
  fixed : α
  /-- The moving chord is not the fixed chord. -/
  fixed_ne_moving : fixed ≠ moving
  /-- The moving chord has one end. -/
  count_moving : ∑ c, (word c).count moving = 1
  /-- Every other chord has two ends. -/
  count_eq_two : ∀ a, a ≠ moving → ∑ c, (word c).count a = 2

variable {L C α}

namespace FourTermData

variable [DecidableEq L] [DecidableEq C]

/-- The chord diagram in which the missing end of the moving chord is on the line or circle `c`,
just before the end number `i`; for `i` the length of the word it is after the last end. -/
def insert (D : FourTermData L C α) (c : L ⊕ C) (i : Fin ((D.word c).length + 1)) :
    ChordWord L C α where
  word := Function.update D.word c ((D.word c).insertIdx i D.moving)
  count_eq_two a := by
    have h : ∀ c', (Function.update D.word c ((D.word c).insertIdx i D.moving) c').count a =
        (D.word c').count a + if c' = c then (if D.moving = a then 1 else 0) else 0 := fun c' => by
      by_cases hc : c' = c
      · subst hc
        rw [Function.update_self, (List.perm_insertIdx _ _ (Nat.le_of_lt_succ i.2)).count_eq,
          List.count_cons]
        simp
      · rw [Function.update_of_ne hc, if_neg hc, add_zero]
    rw [Finset.sum_congr rfl fun c' _ => h c', Finset.sum_add_distrib, Finset.sum_ite_eq' _ c,
      if_pos (Finset.mem_univ c)]
    by_cases ha : D.moving = a
    · rw [← ha, D.count_moving, if_pos rfl]
    · rw [D.count_eq_two a (Ne.symm ha), if_neg ha]

/-- The alternating sum of the four-term relation for a configuration: the sum over the two ends of
the fixed chord of the diagram with the missing end of the moving chord just before this end, minus
the diagram with the missing end just after it.

See more: cdm-vassiliev-book p.98
See more: cdm-vassiliev-book p.154
Convention: before and after refer to the orientations of the lines and circles; the sum is in the free module on the words over a commutative ring `R`. -/
noncomputable def relator (R : Type*) [CommRing R] (D : FourTermData L C α) :
    ChordWord L C α →₀ R :=
  ∑ c, ∑ i : Fin (D.word c).length, if (D.word c)[i] = D.fixed then
    .single (D.insert c i.castSucc) 1 - .single (D.insert c i.succ) 1 else 0

end FourTermData

end Published2
