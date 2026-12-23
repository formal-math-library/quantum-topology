import Canon.TensorCat.Modular
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic

/-!
# Higher Gauss sums and higher central charges

For a pre-modular category with twists `θ_X` and dimensions `d_X` and an integer `n`, the
`n`-th Gauss sum is `τ_n = ∑ θ_X^n d_X^2`, the sum over the classes of simple objects.  For
`n = ±1` it is `TensorCat.gaussSum`.  Over the complex numbers, when `τ_n ≠ 0`, the `n`-th
central charge is `ξ_n = τ_n / |τ_n|`.

## Main definitions

* `TensorCat.higherGaussSum k θ n`: the `n`-th Gauss sum.
* `TensorCat.higherCentralCharge θ n`: the `n`-th central charge of a category over `ℂ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- The `n`-th Gauss sum `τ_n(C) = ∑ θ_X^n · d_X^2` of a pre-modular category `C` with ribbon
structure `θ`, for an integer `n`.  The sum runs over the isomorphism classes of simple
objects; the twist and the dimension are read as scalars on the chosen representative.

Convention: the source takes `C` modular over `ℂ`; the sum is taken for pre-modular categories over any field, and is `0` when `C` with `θ` is not pre-modular. Over an algebraically closed field no twist scalar of a simple object is `0`, so negative powers use no default.

See more: nrwz-higher-central-charges p.14 -/
noncomputable def higherGaussSum (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (n : ℤ) : k :=
  if IsPremodular k θ then
    ∑ᶠ a : SimpleClass C, twistScalar k θ a.out ^ n * ribbonScalarDim k θ a.out ^ 2
  else 0

/-- The `n`-th central charge `ξ_n(C) = τ_n(C) / |τ_n(C)|` of a pre-modular category `C` over
`ℂ` with ribbon structure `θ`, the Gauss sum `TensorCat.higherGaussSum ℂ θ n` divided by its
absolute value.

Convention: the source defines `ξ_n` when `C` is modular and `τ_n ≠ 0`; here it is defined for every pre-modular category, and the value is `0` when `τ_n = 0`, in particular when `C` with `θ` is not pre-modular.

See more: nrwz-higher-central-charges p.14 -/
noncomputable def higherCentralCharge {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (n : ℤ) : ℂ :=
  higherGaussSum ℂ θ n / (‖higherGaussSum ℂ θ n‖ : ℝ)

end TensorCat
