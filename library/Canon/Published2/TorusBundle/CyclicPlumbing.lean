/-
The monodromy of the torus bundle that is plumbed along a cycle.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Cyclic plumbings

Circle bundles over annuli that are plumbed along a cycle form a torus bundle over the circle. Its
monodromy is a product of one matrix for every vertex of the cycle.

## Main definitions

* `Published2.TorusBundle.cyclicPlumbingMonodromy c`: the monodromy of the cycle `c`.
-/

namespace Published2.TorusBundle

open scoped MatrixGroups

/-- The **monodromy of a cyclic plumbing** whose vertices have the Euler numbers `e₁, …, eₙ` and
whose edge from the `i`-th vertex to the next one has the sign `εᵢ = ±1`: the product of the
matrices `εᵢ (-eᵢ, 1; -1, 0)`. The cycle is given as the list of the pairs `(εᵢ, eᵢ)`.

See more: standard textbooks
Convention: the empty list, which is no cycle, has the monodromy `1`. -/
def cyclicPlumbingMonodromy (c : List (ℤˣ × ℤ)) : SL(2, ℤ) :=
  ⟨(c.map fun v ↦ (v.1 : ℤ) • !![-v.2, 1; -1, 0]).prod, by
    induction c with
    | nil => simp
    | cons v c ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, Matrix.det_smul]
      simp [Matrix.det_fin_two_of, sq, ← Units.val_mul]⟩

end Published2.TorusBundle
