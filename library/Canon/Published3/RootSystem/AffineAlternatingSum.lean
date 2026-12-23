/-
Alternating sums of tensor product multiplicities over the affine Weyl group.
-/
import Canon.Published3.RootSystem.AffineWeylGroup
import Canon.RootSystem.Multiplicity

/-!
# Alternating sums over the affine Weyl group

The fusion rules of a quantum group at a root of unity arise from the tensor products of the modules
of the Lie algebra by an alternating sum over the affine Weyl group, the quantum Racah formula, also
named after Kac and Walton.

## Main definition

* `Published3.affineAlternatingSum`: the alternating sum of the tensor product multiplicities at the
  images of a weight under the dot action of the affine Weyl group.
-/

namespace Published3

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The **alternating sum over the affine Weyl group** `W_l` that gives the fusion multiplicities of
the quantum group at a root of unity of order `l`: `∑ w, (-1) ^ w N(w · z)`, where `N(κ)` is the
multiplicity of the simple module of highest weight `κ` in the tensor product of the simple modules
of the Lie algebra of highest weights `x` and `y`.  It is taken over the elements `w` of `W_l` for
which the image `w · z` under the dot action is dominant, and the sign `(-1) ^ w` is the determinant
of the linear part of `w`.

See more: sawin-roots-of-unity p.23
Convention: the sum is written over the whole group, as `N` is `0` at the weights that are not dominant; it is `0` if infinitely many of its terms are not `0`. -/
noncomputable def affineAlternatingSum (l : ℕ) (x y z : I → ℤ) : ℤ :=
  ∑ᶠ w : RootOfUnity.affineWeylGroup C l,
    ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
      C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)

end Published3
