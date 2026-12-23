import Canon.TensorCat.ModularRep
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Virasoro central charge of a modular category

For a modular category over `ℂ` with S-matrix `s` and T-matrix `T`, the diagonal matrix of the
twists, let `D` be the positive square root of `dim C = ∑ d_X^2` and `S = D⁻¹ s`.  Then
`(S T)³` is a scalar multiple of `S²`, and the scalar is a root of unity; the Virasoro central
charge is the class `c` in `ℂ/8ℤ` with `(S T)³ = e^{2πi c/8} S²`.

The matrices are `TensorCat.dualSMatrix` and `TensorCat.twistMatrix`, the number `dim C` is
`TensorCat.premodularDim`, and `ℂ/8ℤ` is `AddCircle (8 : ℂ)`.

## Main definition

* `TensorCat.virasoroCentralCharge θ`: the Virasoro central charge of `C` with the ribbon
  structure `θ`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- The Virasoro central charge of a modular category `C` over `ℂ` with ribbon structure `θ`:
the class `c` in the quotient group `ℂ/8ℤ` for which `(S T)³ = e^{2πi c/8} S²`.  Here `T` is
the T-matrix, the diagonal matrix of the twists `θ_X`, and `S = D⁻¹ s` is the S-matrix `s`
divided by the positive square root `D` of the number `dim C = ∑ d_X²`; the matrices are
indexed by the isomorphism classes of simple objects.  The class is that of any complex number
`z` with `(S T)³ = e^{2πi z/8} S²`; two such numbers differ by a multiple of `8`.

Convention: `s` has the entries `Tr(c_{Y, X^*} ∘ c_{X^*, Y})` (`TensorCat.dualSMatrix`): with no dual the identity fails when some simple object is not self-dual. `D` is the real square root of the real part of `dim C`. The value is `0` when `C` with `θ` is not modular.

See more: dgno-braided-fusion-i p.66
See more: dgno-braided-fusion-i p.65
See more: dgno-braided-fusion-i p.66 -/
noncomputable def virasoroCentralCharge {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : AddCircle (8 : ℂ) :=
  if h : IsModular ℂ θ ∧ ∃ z : ℂ, ∃ _ : Fintype (SimpleClass C),
      ((((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ)⁻¹ • dualSMatrix ℂ θ) *
          twistMatrix ℂ θ) ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I * z / 8) •
          (((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ)⁻¹ • dualSMatrix ℂ θ) ^ 2 then
    ((h.2.choose : ℂ) : AddCircle (8 : ℂ))
  else 0

end TensorCat
