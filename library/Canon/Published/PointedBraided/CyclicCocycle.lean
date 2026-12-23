/-
The abelian 3-cocycles of the cyclic modular categories.
-/
import Canon.GroupCohomology.AbelianCocycle
import Canon.Lemmas.AbelianCocycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The cyclic modular categories

A cyclic modular category is a modular category whose simple objects form a cyclic group `ℤ/n`
under the tensor product. Its twists are a non-degenerate quadratic form on `ℤ/n`, which determines
it. For odd `n` this form is `q(j) = ζ ^ (j ^ 2)` with a root of unity `ζ` of order `n`, and the
category is that of the `ℤ/n`-graded vector spaces with the associator and the braiding of the
abelian 3-cocycle defined here.

## Main definition

* `Published.PointedBraided.cyclicCocycle n ζ`: the abelian 3-cocycle on `ℤ/n` with the trivial
  associator and the braiding `ζ ^ (i * j)`.
-/

namespace Published.PointedBraided

open groupCohomology

variable {A : Type*} [CommGroup A]

/-- The abelian 3-cocycle of the cyclic braided category `C(ℤ/n, q)` with the quadratic form
`q(j) = ζ ^ (j ^ 2)`, where `ζ` is an element of an abelian group `A` with `ζ ^ n = 1`. Its
associator component is trivial and its braiding component sends the classes `i` and `j` to
`ζ ^ (i * j)`.

Convention: `ζ` stands for the root of unity `exp(2πik/n)`, and `k` need not be prime to `n`; for odd `n` the category is modular exactly when `ζ` has order `n`.

See more: ardonne-cheng-rowell-wang-metaplectic p.2
See more: egno-tensor-categories p.221 -/
def cyclicCocycle (n : ℕ) [NeZero n] (ζ : A) (hζ : ζ ^ n = 1) :
    mulAbelianCocycles₃ (Multiplicative (ZMod n)) A :=
  ⟨(1, fun i j => ζ ^ (i.toAdd * j.toAdd).val), by
    have h (x y : ZMod n) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
      rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]
    refine (isAbelianMulCocycle₃_one_left_iff _).2 ⟨fun a b d => ?_, fun a b d => ?_⟩ <;>
      simp only [toAdd_mul, ← h] <;> congr 2 <;> ring⟩

end Published.PointedBraided
