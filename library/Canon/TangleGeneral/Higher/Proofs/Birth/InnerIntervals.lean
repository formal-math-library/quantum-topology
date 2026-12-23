import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# The intervals shrunk in the last time

The intervals of the last time lose an eighth of their length at both ends; the others stay.

## Main definitions

* `TangleGeneral.Higher.innerTimes`, `TangleGeneral.Higher.innerIntervals`: the shrunk intervals.
-/

open HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- Intervals which lose an eighth of their length at both ends. -/
def innerTimes {q : ℕ} (I : IntSimplex q l) : IntSimplex q l where
  a j s := I.a j s + 1 / 8 * (I.b j s - I.a j s)
  b j s := I.b j s - 1 / 8 * (I.b j s - I.a j s)
  smooth_a j := (I.smooth_a j).add
    ((ExtSimplex.isSmooth_const _).mul ((I.smooth_b j).sub (I.smooth_a j)))
  smooth_b j := (I.smooth_b j).sub
    ((ExtSimplex.isSmooth_const _).mul ((I.smooth_b j).sub (I.smooth_a j)))
  lt j s := by linarith [I.lt j s]
  a_mono i j h s := by linarith [I.a_mono i j h s, I.b_mono i j h s]
  b_mono i j h s := by linarith [I.a_mono i j h s, I.b_mono i j h s]

/-- The intervals with those of the last time shrunk. -/
def innerIntervals (I : ∀ i, IntSimplex (K i) l) : ∀ i, IntSimplex (K i) l :=
  Function.update I (Fin.last (k + n)) (innerTimes (I (Fin.last (k + n))))

variable (I : ∀ i, IntSimplex (K i) l)

/-- In the last time they are the shrunk ones. -/
theorem innerIntervals_last :
    innerIntervals I (Fin.last (k + n)) = innerTimes (I (Fin.last (k + n))) :=
  Function.update_self _ _ _

/-- In the other directions they are the given ones. -/
theorem innerIntervals_of_ne {i : Fin (k + (n + 1))} (h : i ≠ Fin.last (k + n)) :
    innerIntervals I i = I i :=
  Function.update_of_ne h _ _

end TangleGeneral.Higher
