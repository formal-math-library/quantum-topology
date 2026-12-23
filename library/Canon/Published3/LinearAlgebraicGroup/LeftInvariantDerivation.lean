/-
The left invariant derivations of the coordinate ring of the general linear group.
-/
import Mathlib.RingTheory.Derivation.Basic
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# Left invariant derivations

A matrix `X` is a tangent vector of the group `GL n ℂ` at `1`.  It extends to a left invariant
vector field on the group, which differentiates the regular functions.

## Main definition

* `Published3.LinearAlgebraicGroup.leftInvariantDerivation X`: this derivation of the algebra of
  regular functions.
-/

noncomputable section

namespace Published3.LinearAlgebraicGroup

open _root_.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The left invariant derivation `δ_X` of the algebra of regular functions on `GL n ℂ` that belongs
to the matrix `X`, an element of the Lie algebra of the group: the value of `δ_X f` at `g` is the
derivative at `z = 0` of the function `z ↦ f(g exp(zX))` of the complex variable `z`.

See more: standard notion (Goren, Algebraic groups: Part III, Section 10.4 (Theorem 10.4.1) and Section
10.6.3) -/
def leftInvariantDerivation (X : Matrix n n ℂ) :
    Derivation ℂ (regularFunctions n ℂ) (regularFunctions n ℂ) :=
  Derivation.mk'
    { toFun f := ⟨fun g => deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (g * expUnit (z • X))) 0, by
        obtain ⟨f', hf', h⟩ := exists_regular_deriv X f.2
        rwa [funext fun g => (h g).deriv]⟩
      map_add' f f' := Subtype.ext <| funext fun g => by
        obtain ⟨_, -, h⟩ := exists_regular_deriv X f.2
        obtain ⟨_, -, h'⟩ := exists_regular_deriv X f'.2
        exact deriv_fun_add (h g).differentiableAt (h' g).differentiableAt
      map_smul' c f := Subtype.ext <| funext fun g => by
        obtain ⟨_, -, h⟩ := exists_regular_deriv X f.2
        exact deriv_const_mul c (h g).differentiableAt }
    fun f f' => Subtype.ext <| funext fun g => by
      obtain ⟨_, -, h⟩ := exists_regular_deriv X f.2
      obtain ⟨_, -, h'⟩ := exists_regular_deriv X f'.2
      refine (deriv_fun_mul (h g).differentiableAt (h' g).differentiableAt).trans ?_
      simp only [zero_smul, expUnit_zero, mul_one]
      exact (add_comm _ _).trans (congrArg _ (mul_comm _ _))

end Published3.LinearAlgebraicGroup
