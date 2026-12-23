import Canon.AlgebraicGeometry.Perverse.Mixed
import Canon.AlgebraicGeometry.Perverse.Mixed.Sanity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.NormNum.Basic

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Mixed

/-- The function–sheaf dictionary with values in `ℚ` as a pullback–tensor formalism on `Type`:
`D(X)` is the discrete monoidal category on the pointwise monoid `X → ℚ`, `f^*` is
precomposition, and `⊗` is pointwise multiplication of trace functions.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.1.14, unnumbered.
Catalogue: rt-con-external-tensor-product-2. -/
def rationalFunctions : PullbackTensorFormalism (Type) :=
  PullbackTensorFormalism.functions ℚ

/-- In `rationalFunctions`, the external tensor product of the constant trace functions `2` on
`X` and `3` on `Y` is the constant trace function `6` on `X ×_S Y`. -/
theorem rationalFunctions_externalTensor_const {S X Y : Type} (p : X ⟶ S) (q : Y ⟶ S)
    (z : pullback p q) :
    ((rationalFunctions.externalTensor p q).obj
        (⟨fun _ => (2 : ℚ)⟩, ⟨fun _ => (3 : ℚ)⟩)).as z = 6 := by
  change (2 : ℚ) * 3 = 6
  norm_num

end RT.Witnesses.AlgebraicGeometry.Perverse.Mixed

