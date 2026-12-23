import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Links3.Braid.CyclicProduct

/-!
# The braid group acts on free products of cyclic groups

Artin's action of the braid group on the free group permutes the conjugacy classes of the free
generators. So it still acts when the `k`-th powers of these generators are made trivial, that is,
on a free product of cyclic groups of order `k`. For `k = 2` it acts on a free product of groups of
order two.

## Main definitions

* `Published3.CyclicProduct.braidAction n k`: the action of the braid group on `n` strands.
-/

namespace Published3.CyclicProduct

/-- The action of the braid group `B_n` on the free product of `n` cyclic groups of order `k`, the
quotient of the free group `F_n` by the `k`-th powers of its free generators. It is induced by
Artin's action on `F_n`: the generator `σ i` acts as the Hurwitz move of the factors `i` and
`i + 1`, with `x_i ↦ x_i x_{i+1} x_i⁻¹` and `x_{i+1} ↦ x_i`.

See more: margalit-winarski-birman-hilden-theory p.9
See more: shpilrain-representing-braids-automorphisms p.1
Convention: the factors are counted from 0; the action is from the left, so that a product of braids acts with its right factor first. -/
def braidAction (n k : ℕ) : Braid.BraidGroup n →* MulAut (CyclicProduct (Fin n) k) :=
  Braid.BraidGroup.lift (fun i => twist ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    (fun i j h => twist_comm (Fin.ne_of_val_ne (by simp only; omega))
      (Fin.ne_of_val_ne (by simp only; omega)) (Fin.ne_of_val_ne (by simp only; omega))
      (Fin.ne_of_val_ne (by simp only; omega)))
    (fun i j h => by
      have hj : (⟨j, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ := Fin.ext h.symm
      rw [hj]
      exact twist_braid (Fin.ne_of_val_ne (by simp only; omega))
        (Fin.ne_of_val_ne (by simp only; omega)) (Fin.ne_of_val_ne (by simp only; omega)))

end Published3.CyclicProduct
