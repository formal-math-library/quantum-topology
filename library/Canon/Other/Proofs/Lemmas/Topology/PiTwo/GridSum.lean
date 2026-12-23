import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Grid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The triangles of the grid form a cycle relative to the border

An antisymmetric function of pairs of grid points which vanishes on pairs of border points has
sum zero over the oriented edges of all the triangles: each inner edge occurs once in each
direction.
-/

namespace Canon.PiTwo

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- A sum of consecutive differences is the difference of the ends. -/
private theorem sum_castSucc_sub_succ (f : Fin (n + 1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  have h := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, h, add_comm]

/-- An antisymmetric function which vanishes between border points has sum zero over the edges of
the triangles of the grid. -/
theorem sum_gridCorner_edges {f : GridVertex n → GridVertex n → A} (hanti : ∀ a b, f b a = -f a b)
    (hborder : ∀ a b, IsBorder a → IsBorder b → f a b = 0) :
    ∑ t, (f (gridCorner t 1) (gridCorner t 2) + f (gridCorner t 2) (gridCorner t 0) +
      f (gridCorner t 0) (gridCorner t 1)) = 0 := by
  let H : Fin n → Fin (n + 1) → A := fun i j ↦ f (i.castSucc, j) (i.succ, j)
  let V : Fin (n + 1) → Fin n → A := fun i j ↦ f (i, j.castSucc) (i, j.succ)
  have hH : ∀ i : Fin n, ∑ j : Fin n, (H i j.castSucc - H i j.succ) = 0 := fun i ↦ by
    rw [sum_castSucc_sub_succ]
    simp only [H]
    rw [hborder _ _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inl rfl))),
      hborder _ _ (.inr (.inr (.inr rfl))) (.inr (.inr (.inr rfl))), sub_zero]
  have hV : ∀ j : Fin n, ∑ i : Fin n, (V i.castSucc j - V i.succ j) = 0 := fun j ↦ by
    rw [sum_castSucc_sub_succ (fun i ↦ V i j)]
    simp only [V]
    rw [hborder _ _ (.inl rfl) (.inl rfl), hborder _ _ (.inr (.inl rfl)) (.inr (.inl rfl)),
      sub_zero]
  calc ∑ t, (f (gridCorner t 1) (gridCorner t 2) + f (gridCorner t 2) (gridCorner t 0) +
        f (gridCorner t 0) (gridCorner t 1))
      = ∑ c : Fin n × Fin n, ((H c.1 c.2.castSucc - H c.1 c.2.succ) -
          (V c.1.castSucc c.2 - V c.1.succ c.2)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Fintype.sum_bool, gridCorner, cond_true, cond_false, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, H, V]
        rw [hanti (c.1.castSucc, c.2.castSucc) (c.1.succ, c.2.succ),
          hanti (c.1.castSucc, c.2.succ) (c.1.succ, c.2.succ),
          hanti (c.1.castSucc, c.2.castSucc) (c.1.castSucc, c.2.succ)]
        abel
    _ = 0 := by
        rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
        simp only [hH, hV, Finset.sum_const_zero, sub_zero]

end Canon.PiTwo
