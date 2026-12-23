import Canon.QHolonomic.QWeylAlgebra
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Ideal.Defs

/-!
# The action of the `q`-Weyl algebra on discrete functions, and recursion ideals

A discrete function of `r` variables with values in an `R`-module `M` is a function
`f : (ι → ℕ) → M`, where `ι` has `r` elements. The `q`-Weyl algebra acts on these functions: the
generator `Q i` multiplies `f n` by `q ^ n i` and the generator `E i` shifts the `i`-th variable
by one. The operators that kill `f` form a left ideal, the recursion ideal of `f`; its elements
are the linear recursion relations with coefficients in `R[q ^ n₁, …, q ^ n_r]` that `f`
satisfies.

## Main definitions

* `QHolonomic.QWeylAlgebra.toEnd M q`: the action on discrete functions `(ι → ℕ) → M`.
* `QHolonomic.recursionIdeal q f`: the left ideal of the operators that kill `f`.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R] {ι : Type*} (M : Type*) [AddCommMonoid M] [Module R M]

namespace QWeylAlgebra

/-- The multiplication operator on discrete functions attached to the `i`-th variable: it sends
`f` to the function `n ↦ q ^ n i • f n`. -/
def mulOp (q : R) (i : ι) : Module.End R ((ι → ℕ) → M) where
  toFun f n := q ^ n i • f n
  map_add' f g := by
    funext n
    simp
  map_smul' c f := by
    funext n
    simp [smul_comm c]

variable [DecidableEq ι]

/-- The shift operator on discrete functions attached to the `i`-th variable: it sends `f` to
the function `n ↦ f (n + e_i)`, where `e_i` is the `i`-th unit vector, so that `n + e_i` is `n`
with its `i`-th entry raised by one. -/
def shiftOp (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] [Module R M] (i : ι) :
    Module.End R ((ι → ℕ) → M) where
  toFun f n := f (n + Pi.single i 1)
  map_add' f g := by
    funext n
    simp
  map_smul' c f := by
    funext n
    simp

/-- The action of the `q`-Weyl algebra on discrete functions `f : (ι → ℕ) → M` with values in an
`R`-module `M`, as an algebra map into the `R`-linear endomorphisms: the generator `Q i` acts by
`(Q i • f) n = q ^ n i • f n` and the generator `E i` by the shift
`(E i • f) n = f (n₁, …, n_i + 1, …, n_r)`.

See more: garoufalidis-le-q-holonomic p.6
See more: garoufalidis-le-q-holonomic p.3 -/
noncomputable def toEnd (q : R) :
    QWeylAlgebra R q ι →ₐ[R] Module.End R ((ι → ℕ) → M) :=
  lift (Sum.elim (mulOp M q) (shiftOp R M)) (by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · ext f n
      simp [mulOp, shiftOp, pow_succ, smul_smul, mul_comm]
    · ext f n
      simp [mulOp, shiftOp, Pi.single_eq_of_ne hij]
    · ext f n
      simp [mulOp, smul_smul, mul_comm]
    · ext f n
      simp [shiftOp, add_right_comm])

end QWeylAlgebra

variable {M} [DecidableEq ι]

/-- The recursion ideal `I_f` of a discrete function `f : (ι → ℕ) → M`: the left ideal of the
`q`-Weyl algebra formed by the operators `P` with `P • f = 0`, for the action
`QWeylAlgebra.toEnd`. An element of it is a linear recursion relation satisfied by `f`; in one
variable `f` is called `q`-holonomic when this ideal is not zero.

See more: garoufalidis-le-q-holonomic p.7
See more: garoufalidis-le-q-holonomic p.3
See more: garoufalidis-characteristic-deformation p.2 -/
def recursionIdeal (q : R) (f : (ι → ℕ) → M) : Ideal (QWeylAlgebra R q ι) where
  carrier := {P | QWeylAlgebra.toEnd M q P f = 0}
  add_mem' := by
    intro P P' hP hP'
    change QWeylAlgebra.toEnd M q P f = 0 at hP
    change QWeylAlgebra.toEnd M q P' f = 0 at hP'
    change QWeylAlgebra.toEnd M q (P + P') f = 0
    rw [map_add, LinearMap.add_apply, hP, hP', add_zero]
  zero_mem' := by
    change QWeylAlgebra.toEnd M q 0 f = 0
    rw [map_zero, LinearMap.zero_apply]
  smul_mem' := by
    intro c P hP
    change QWeylAlgebra.toEnd M q P f = 0 at hP
    change QWeylAlgebra.toEnd M q (c * P) f = 0
    rw [map_mul, Module.End.mul_apply, hP, map_zero]

/-- Membership in the recursion ideal: `P` kills `f`. -/
theorem mem_recursionIdeal {q : R} {f : (ι → ℕ) → M} {P : QWeylAlgebra R q ι} :
    P ∈ recursionIdeal q f ↔ QWeylAlgebra.toEnd M q P f = 0 :=
  Iff.rfl

end QHolonomic
