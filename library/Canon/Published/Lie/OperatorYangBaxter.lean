/-
The operator form of the classical Yang–Baxter equation with spectral parameter.
-/
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Basic

/-!
# The operator form of the classical Yang–Baxter equation

The Killing form `κ` of a semisimple Lie algebra `g` identifies `g ⊗ g` with the endomorphisms of
`g`, the tensor `a ⊗ b` with the endomorphism `x ↦ κ(b, x) a`. A function `r` with values in
`g ⊗ g` thus becomes a family `R` of endomorphisms, and the classical Yang–Baxter equation

`[r₁₂(u), r₁₃(u + v)] + [r₁₂(u), r₂₃(v)] + [r₁₃(u + v), r₂₃(v)] = 0`

becomes an identity of bilinear maps from `g` to `g`.

## Main definitions

* `Published.Lie.OperatorYangBaxterEquation R u v`: that identity.
-/

noncomputable section

namespace Published.Lie

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]

/-- The adjoint `f*` of an endomorphism `f` with respect to the Killing form:
`κ(f* x, y) = κ(x, f y)`. -/
def killingAdjoint (f : Module.End ℂ g) : Module.End ℂ g :=
  (killingForm ℂ g).leftAdjointOfNondegenerate
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g) f

/-- The **operator form of the classical Yang–Baxter equation** with spectral parameter, at the
arguments `u` and `v`, for a family `R` of endomorphisms of a Lie algebra: for all `x` and `y`,

`[R(u) x, R(u + v) y] + R(u) [R(v) y, x] + R(u + v) [R(v)* x, y] = 0`.

See more: abedin-geometrization-solutions-generalized p.2
Convention: the Killing form `κ` turns the source's `a ⊗ b` into `x ↦ κ(b, x) a`, and `*` is the adjoint for `κ`. -/
def OperatorYangBaxterEquation (R : ℂ → Module.End ℂ g) (u v : ℂ) : Prop :=
  ∀ x y : g, ⁅R u x, R (u + v) y⁆ + R u ⁅R v y, x⁆ + R (u + v) ⁅killingAdjoint (R v) x, y⁆ = 0

end Published.Lie
