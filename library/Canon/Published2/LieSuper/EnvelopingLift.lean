/-
Maps out of the universal enveloping superalgebra, and its regular representation.
-/
import Canon.Lemmas.LieSuper.Enveloping
import Canon.Lemmas.LieSuper.GradedTensor
import Canon.Lemmas.LieSuper.ParityOperator

/-!
# Maps out of the universal enveloping superalgebra

Let `g` be a Lie superalgebra. A linear map from `g` to an associative algebra that sends the
bracket of homogeneous elements to their supercommutator extends to the universal enveloping
superalgebra `U(g)`, in exactly one way. The parity operator of `g`, which is `1` on even and `-1`
on odd elements, extends in this way to the parity automorphism of `U(g)`; and `g` acts on `U(g)`
by multiplication from the left.

## Main definitions

* `Published2.LieSuper.envelopingLift g f hf`: the homomorphism of algebras that extends `f`.
* `Published2.LieSuper.envelopingParity g`: the parity automorphism of `U(g)`.
* `Published2.LieSuper.regularRepresentation g`: the action of `g` on `U(g)` from the left.
-/

noncomputable section

namespace Published2.LieSuper

open _root_.LieSuper

variable {R L A : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Ring A] [Algebra R A]

/-- The **universal property** of the universal enveloping superalgebra `U(g)` of a Lie
superalgebra `g`. Let `f` be a linear map from `g` to an associative algebra `A` with unit such
that `f [x, y] = f x * f y - (-1)^(i j) f y * f x` for all homogeneous `x`, `y` in `g` of degrees
`i`, `j`. Then `f` extends to a homomorphism of algebras with unit from `U(g)` to `A`, and this is
the extension; there is only one.

See more: standard textbooks -/
def envelopingLift (g : LieSuperalgebraB R L) (f : L →ₗ[R] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      f (g.bracket x y) = f x * f y - (-1 : R) ^ (i.val * j.val) • (f y * f x)) :
    UniversalEnveloping g →ₐ[R] A :=
  UniversalEnveloping.lift f fun i j x y hx hy => by rw [hf i j x y hx hy, add_sub_cancel]

/-- The **parity automorphism** of the universal enveloping superalgebra `U(g)`: the homomorphism
of algebras that extends the parity operator of `g`. It sends the image in `U(g)` of an even
element of `g` to itself and that of an odd element to its negative. On the even part of `U(g)` it
is the identity and on the odd part minus the identity.

See more: standard textbooks -/
def envelopingParity (g : LieSuperalgebraB R L) :
    UniversalEnveloping g →ₐ[R] UniversalEnveloping g :=
  envelopingLift g (UniversalEnveloping.ι g ∘ₗ g.parityOperator) fun i j x y hx hy => by
    simp only [LinearMap.comp_apply]
    rw [parityOperator_apply_of_mem g.part g.isCompl hx,
      parityOperator_apply_of_mem g.part g.isCompl hy,
      parityOperator_apply_of_mem g.part g.isCompl (g.bracket_mem i j x y hx hy),
      neg_one_pow_val_add, map_smul, map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((-1 : R) ^ j.val), smul_comm _ ((-1 : R) ^ i.val * (-1) ^ j.val), ← smul_sub,
      UniversalEnveloping.ι_mul_ι hx hy, add_sub_cancel_left]

/-- The **regular representation** of a Lie superalgebra `g` on its universal enveloping
superalgebra `U(g)`: an element `x` of `g` acts by multiplication with its image from the left,
`u ↦ x u`.

See more: standard textbooks -/
def regularRepresentation (g : LieSuperalgebraB R L) :
    L →ₗ[R] Module.End R (UniversalEnveloping g) :=
  LinearMap.mul R (UniversalEnveloping g) ∘ₗ UniversalEnveloping.ι g

end Published2.LieSuper

end
