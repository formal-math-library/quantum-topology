import Canon.Lemmas.Links3.TemperleyLieb.PlatCaps
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Published3.TemperleyLieb.PlatCaps

/-!
# Tests for the caps of a plat closure

The arcs over four points; `n` caps closed by `n` cups are `n` circles; the plat closure of the
generators on four strands; adding a pair of strands; the action on tensor powers.
-/

namespace Published3.TemperleyLieb.PlatCapsSanity

open TemperleyLiebB Sum

/-- The neighbours `0, 1` and `2, 3` are joined, and not the middle two points. -/
theorem four_points : (platCaps 2).1 = Sum.map ![1, 0, 3, 2] id := by
  decide

/-- One more pair of points is closed by one more cap on the right. -/
theorem add_pair (n : ℕ) : platCaps (n + 1) = (platCaps n).tensor (platCaps 1) := by
  apply Diagram.ext
  funext x
  obtain ⟨x, rfl⟩ := (tensorEquiv (2 * n) 0 (2 * 1) 0).surjective x
  change _ = tensorPartner (platCaps n).1 (platCaps 1).1 _
  rw [tensorPartner_apply]
  rcases x with (i | i) | (i | i)
  · rfl
  · exact i.elim0
  · refine congrArg inl (Fin.ext ?_)
    change (if (2 * n + i : ℕ) % 2 = 0 then 2 * n + i + 1 else 2 * n + i - 1 : ℕ) =
      2 * n + (if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1 : ℕ)
    split_ifs <;> omega
  · exact i.elim0

/-- The plat closure of `n` pairs of vertical strands has `n` components. -/
theorem loops_small : ∀ n : Fin 4, (platCaps n).flip.loops (platCaps n) = n := by
  decide

/-- The plat closures of the three generator diagrams on four strands: three circles for the outer
two, and one circle for the middle one. -/
theorem loops_generators :
    ∀ i : Fin 3, (platCaps 2).flip.loops (Diagram.cupCap i (by omega)) +
      ((platCaps 2).flip.comp (Diagram.cupCap i (by omega))).loops (platCaps 2) =
        if i = 1 then 1 else 3 := by
  decide

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (E : GL ι R)

/-- On tensor powers two caps evaluate the form at the first two and at the last two factors. -/
theorem tensorMatrix_two (t : Fin 0 → ι) (s : Fin 4 → ι) :
    tensorMatrix E (platCaps 2) t s = E (s 0) (s 1) * E (s 2) (s 3) := by
  rw [tensorMatrix_platCaps, Fin.prod_univ_two]
  rfl

end Published3.TemperleyLieb.PlatCapsSanity
