/-
The unitary group of the sum of a Heisenberg pair.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.HeisenbergSum

/-!
# The unitary group of the sum of a Heisenberg pair

The sum `P + X` of two self-adjoint operators with `[P, X] = 1 / (2πi)` is essentially self-adjoint
on the intersection of their domains, so its closure generates a unitary group.

## Main definition

* `Published3.heisenbergSum h`: the group `exp (i c (P + X))` of a Heisenberg pair `h`.

## Main result

* `Published3.existsUnique_heisenbergSum`: exactly one unitary group has the closure of the sum as
  its generator.
-/

noncomputable section

namespace Published3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P X : ℝ → H →L[ℂ] H}

/-- The closure of the sum of the generators of a Heisenberg pair, defined on the intersection of
their domains, is the generator of exactly one unitary group. -/
theorem existsUnique_heisenbergSum [CompleteSpace H] (h : IsHeisenbergPair P X) :
    ∃! S : ℝ → H →L[ℂ] H, UnitaryGroup S ∧ UnitaryGroup.generator S =
      (UnitaryGroup.generator P + UnitaryGroup.generator X).closure :=
  ⟨_, ⟨unitaryGroup_weylProduct h, (closure_add_generator h).2.symm⟩, fun _ hS =>
    hS.1.eq_of_generator_eq (unitaryGroup_weylProduct h) (hS.2.trans (closure_add_generator h).2)⟩

/-- **The unitary group of the sum of a Heisenberg pair.**  Let `P` and `X` be self-adjoint
operators with `[P, X] = 1 / (2πi)`, given by their unitary groups `P s = exp (i s P)` and
`X t = exp (i t X)`.  This is the group `exp (i c (P + X))`, that is, the unitary group whose
generator is the closure of the operator `P + X` on the intersection of the domains of `P` and `X`.

See more: K. Schmüdgen, Unbounded Self-adjoint Operators on Hilbert Space (2012), §6.4
See more: standard textbooks
Convention: `P` and `X` form a Heisenberg pair in Weyl form, on a complete space. -/
def heisenbergSum [CompleteSpace H] (h : IsHeisenbergPair P X) : ℝ → H →L[ℂ] H :=
  (existsUnique_heisenbergSum h).choose

end Published3
