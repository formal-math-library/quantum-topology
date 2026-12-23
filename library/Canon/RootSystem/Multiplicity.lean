/-
Tensor product multiplicities of the simple modules of a semisimple Lie algebra.
-/
import Canon.QuantumGroup.WeylCharacter
import Canon.RootSystem.Alcove

/-!
# Tensor product multiplicities

Let `C` be a Cartan datum of finite type.  The finite-dimensional simple modules `V(x)` of its
complex semisimple Lie algebra are labelled by the dominant weights `x`, and the dimension of the
weight space of weight `η` in `V(x)` is the coefficient of `e^η` in the Weyl character `χ_x`.
The multiplicity of `V(z)` in `V(x) ⊗ V(y)` is given by the formula of Racah and Speiser, an
alternating sum over the Weyl group of weight multiplicities of `V(x)`.

## Main definitions

* `CartanDatum.tensorMultiplicity`: the multiplicity `m_{xy}^z` of `V(z)` in `V(x) ⊗ V(y)`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The multiplicity `m_{xy}^z` of the simple module `V(z)` in the tensor product
`V(x) ⊗ V(y)` of two simple modules of the semisimple Lie algebra of a Cartan datum of finite
type, for dominant weights `x`, `y`, `z`.  It is given by the classical Racah formula
`m_{xy}^z = ∑ w, sgn(w) dim V(x)_(w · z - y)`: the sum runs over the Weyl group, `w · z` is the
dot action `w (z + ρ) - ρ`, and the dimension of the weight space of weight `η` in `V(x)` is the
coefficient of `e^η` in the Weyl character of `x`.

See more: sawin-roots-of-unity p.23
Convention: the multiplicity is given by the classical Racah formula, equation (10) of the source, with the dimension of a weight space of `V(x)` read off from the Weyl character of `x`; it is an integer, `0` unless `x`, `y` and `z` are all dominant, and `0` when the Weyl group is infinite. -/
noncomputable def tensorMultiplicity (x y z : I → ℤ) : ℤ :=
  if C.IsDominant x ∧ C.IsDominant y ∧ C.IsDominant z then
    ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
      (C.weylCharacter x).coeff (C.dotAction (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z - y)
  else 0

end CartanDatum

end QuantumGroup
