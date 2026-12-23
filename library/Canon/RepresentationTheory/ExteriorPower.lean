/-
Exterior powers of finite-dimensional representations.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RepresentationTheory.FDRep

/-!
# Exterior powers of a finite-dimensional representation

* `FDRep.exteriorPower V r`: the representation of `G` on the `r`-th exterior power of `V`.
-/

universe u v

namespace FDRep

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- The **`r`-th exterior power** of a finite-dimensional representation `V` of `G`: the space
`⋀[k]^r V`, spanned by the wedge products `v₁ ∧ ⋯ ∧ v_r` of `r` vectors of `V`, on which `g`
acts by the map induced from its action on `V`, so that
`g • (v₁ ∧ ⋯ ∧ v_r) = g • v₁ ∧ ⋯ ∧ g • v_r`. It is the full antisymmetrisation of the `r`-th
tensor power: where `2 ≠ 0` the largest quotient on which permutations of the factors act by
their signs, and in characteristic zero the same as the antisymmetric tensors. Its dimension is
the binomial coefficient of `dim V` and `r`.

Convention: outside the source's field `ℂ`, also in characteristic two, a wedge with two equal factors is zero.
See more: tuba-wenzl-braided p.15; entries p.13940 -/
noncomputable def exteriorPower (V : FDRep k G) (r : ℕ) : FDRep k G :=
  FDRep.of (V := ⋀[k]^r V)
    { toFun := fun g => _root_.exteriorPower.map r (V.ρ g)
      map_one' := by rw [map_one]; exact _root_.exteriorPower.map_id
      map_mul' := fun g h => by rw [map_mul]; exact _root_.exteriorPower.map_comp _ _ }

end FDRep
