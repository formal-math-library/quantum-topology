import Canon.Combinatorics.RibbonGraph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Bouquets of loops on the sphere

## Main definitions

* `Published2.RibbonGraph.bouquet n`: one vertex with `n` loops, drawn on the sphere side by side.
-/

namespace Published2.RibbonGraph

/-- The cyclic order of the half-edges of the bouquet: the end of a loop follows its beginning, and
the beginning of the next loop follows its end. -/
def bouquetNext (n : ℕ) : Equiv.Perm (Fin n × Bool) where
  toFun
    | (i, false) => (i, true)
    | (i, true) => (finRotate n i, false)
  invFun
    | (i, true) => (i, false)
    | (i, false) => ((finRotate n).symm i, true)
  left_inv := by
    rintro ⟨i, _ | _⟩
    · rfl
    · exact congrArg (·, true) ((finRotate n).symm_apply_apply i)
  right_inv := by
    rintro ⟨i, _ | _⟩
    · exact congrArg (·, false) ((finRotate n).apply_symm_apply i)
    · rfl

/-- Two steps in the cyclic order lead from a loop to the next one. -/
theorem bouquetNext_iterate (n k : ℕ) (i : Fin n) :
    (bouquetNext n)^[2 * k] (i, false) = ((finRotate n)^[k] i, false) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply]
    exact ih (finRotate n i)

/-- The bouquet of `n` loops on the sphere, as a ribbon graph: one vertex with `n` loops that lie
side by side, so that in the cyclic order at the vertex the two ends `(i, false)` and `(i, true)` of
each loop are neighbours. For `n = 0` it is a point, for `n = 1` a circle and for `n = 2` a figure
eight.

See more: standard textbooks -/
def bouquet (n : ℕ) : Combinatorics.RibbonGraph Unit (Fin n × Bool) where
  vert _ := ()
  flip p := (p.1, !p.2)
  flip_flip p := Prod.ext rfl (Bool.not_not p.2)
  flip_ne p e := Bool.not_ne_self p.2 (congrArg Prod.snd e)
  next := bouquetNext n
  vert_next _ := rfl
  exists_pow_next_eq := by
    have key : ∀ i j : Fin n, (bouquetNext n).SameCycle (i, false) (j, false) := fun i j => by
      have := i.neZero
      refine ⟨(2 * (j - i).1 : ℕ), ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, bouquetNext_iterate,
        ← finCycle_eq_finRotate_iterate]
      exact congrArg (·, false) (add_sub_cancel i j)
    have ends : ∀ i b, (bouquetNext n).SameCycle (i, false) (i, b) := by
      rintro i (_ | _)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, rfl⟩
    rintro ⟨i, b⟩ ⟨j, c⟩ -
    exact (((ends i b).symm.trans (key i j)).trans (ends j c)).exists_nat_pow_eq

end Published2.RibbonGraph
