import Canon.QHolonomic.RecursionIdeal

/-!
# The recursion ideal of a discrete function on `ℕ ^ r` or `ℤ ^ r`

A discrete function of `r` variables is a function `f` on `ℕ ^ r` or on `ℤ ^ r` with values in a
module `M` over the ground ring. The `q`-Weyl algebra acts on these functions: `Q i` multiplies
`f n` by `q ^ n i` and `E i` shifts the `i`-th variable by one. The operators that kill `f` form
a left ideal, the recursion ideal or annihilator ideal of `f`.

The two domains are treated at once: the variables run through an additive commutative monoid
`N` with an element `1`, and the powers `q ^ n` are the values of a homomorphism `χ` from `N` to
the units of the ground ring with `χ 1 = q`. For `N = ℕ` and for `N = ℤ` there is exactly one
such homomorphism, `n ↦ q ^ n`.

## Main definitions

* `QHolonomic.QWeylAlgebra.latticeToEnd M q χ hχ`: the action on the functions `(ι → N) → M`.
* `QHolonomic.latticeRecursionIdeal q χ hχ f`: the left ideal of the operators that kill `f`.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R] {ι : Type*} {N : Type*} [AddCommMonoid N] [One N]
  (M : Type*) [AddCommMonoid M] [Module R M]

namespace QWeylAlgebra

/-- The multiplication operator attached to the `i`-th variable on the functions
`(ι → N) → M`, for a homomorphism `χ` from `N` to the units of `R`: it sends `f` to the function
`n ↦ χ (n i) • f n`. -/
def latticeMulOp (χ : Multiplicative N →* Rˣ) (i : ι) : Module.End R ((ι → N) → M) where
  toFun f n := (χ (Multiplicative.ofAdd (n i)) : R) • f n
  map_add' f g := by
    funext n
    simp
  map_smul' c f := by
    funext n
    simp [smul_comm c]

variable [DecidableEq ι]

/-- The shift operator attached to the `i`-th variable on the functions `(ι → N) → M`: it sends
`f` to the function `n ↦ f (n + e_i)`, where `e_i` is the `i`-th unit vector, so that `n + e_i`
is `n` with its `i`-th entry raised by `1`. -/
def latticeShiftOp (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] [Module R M] (i : ι) :
    Module.End R ((ι → N) → M) where
  toFun f n := f (n + Pi.single i 1)
  map_add' f g := by
    funext n
    simp
  map_smul' c f := by
    funext n
    simp

/-- The action of the `q`-Weyl algebra, for a unit `q` of `R`, on the functions
`f : (ι → N) → M` with values in an `R`-module `M`, where `χ` is a homomorphism from `N` to the
units of `R` with `χ 1 = q`: the generator `Q i` acts by `(Q i • f) n = χ (n i) • f n` and the
generator `E i` by the shift `(E i • f) n = f (n₁, …, n_i + 1, …, n_r)`. -/
noncomputable def latticeToEnd (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) :
    QWeylAlgebra R (q : R) ι →ₐ[R] Module.End R ((ι → N) → M) :=
  lift (Sum.elim (latticeMulOp M χ) (latticeShiftOp R M)) (by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · ext f n
      simp [latticeMulOp, latticeShiftOp, ofAdd_add, ← hχ, smul_smul, mul_comm]
    · ext f n
      simp [latticeMulOp, latticeShiftOp, Pi.single_eq_of_ne hij]
    · ext f n
      simp [latticeMulOp, smul_smul, mul_comm]
    · ext f n
      simp [latticeShiftOp, add_right_comm])

end QWeylAlgebra

variable {M} [DecidableEq ι]

/-- The recursion ideal (annihilator ideal) `I_f` of a discrete function `f` of the variables
`n = (n_i)`, `i : ι`, with values in an `R`-module `M`, where each variable runs through `N`,
which is `ℕ` or `ℤ`: the left ideal of the `q`-Weyl algebra formed by the operators `P` with
`P f = 0`, for the action in which `(Q i • f) n = q ^ n i • f n` and
`(E i • f) n = f (n₁, …, n_i + 1, …, n_r)`. Here `q` is a unit of `R`, as in `R = ℤ[q, q⁻¹]`,
and the powers of `q` are given as a homomorphism `χ` from `N` to the units of `R` with
`χ 1 = q`.

See more: garoufalidis-le-q-holonomic p.7
See more: garoufalidis-le-q-holonomic p.6
See more: garoufalidis-le-q-holonomic p.3
Convention: `N` may be any additive commutative monoid with an element `1`; for `N = ℕ` the only homomorphism `χ` with `χ 1 = q` is `powersHom Rˣ q` and for `N = ℤ` it is `zpowersHom Rˣ q`, both `n ↦ q ^ n`. -/
def latticeRecursionIdeal (q : Rˣ) (χ : Multiplicative N →* Rˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = q) (f : (ι → N) → M) :
    Ideal (QWeylAlgebra R (q : R) ι) where
  carrier := {P | QWeylAlgebra.latticeToEnd M q χ hχ P f = 0}
  add_mem' := by
    intro P P' hP hP'
    rw [Set.mem_ofPred_eq] at hP hP' ⊢
    rw [map_add, LinearMap.add_apply, hP, hP', add_zero]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, LinearMap.zero_apply]
  smul_mem' := by
    intro c P hP
    rw [Set.mem_ofPred_eq] at hP ⊢
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, hP, map_zero]

end QHolonomic
