import Canon.Lemmas.TensorCat.Pointed

/-!
# The toric code as a pointed braided category

The bicharacter `b((a₁, a₂), (c₁, c₂)) = (-1) ^ (a₁ c₂)` on `ℤ/2 × ℤ/2` with values in `ℤˣ`.
Writing `1 = (0, 0)`, `e = (1, 0)`, `m = (0, 1)` and `f = (1, 1)`, its pointed category
`Pointed bicharToric` has the fusion rules `e ⊗ e = m ⊗ m = f ⊗ f = 1`, `e ⊗ m = f` and the
braidings `c_{e,m} = -1`, `c_{m,e} = 1`, `c_{f,f} = -1` of the four simple objects of the
toric code, the Drinfeld centre of the category of `ℤ/2`-graded vector spaces; the
identification with that centre is not made here.  Every equation between morphisms of this
category is decided by evaluation.
-/

namespace TensorCat

namespace Pointed

open CategoryTheory

/-- The bicharacter `b((a₁, a₂), (c₁, c₂)) = (-1) ^ (a₁ c₂)` on `ℤ/2 × ℤ/2` with values in
`ℤˣ`. -/
def bicharToric : Bicharacter (ZMod 2 × ZMod 2) ℤ where
  toFun x y := (-1) ^ (x.1.val * y.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The twist of the quadratic form of `bicharToric`: `θ_x = b(x, x)`, that is `1` on
`(0, 0)`, `(1, 0)`, `(0, 1)` and `-1` on `(1, 1)`. -/
def twistToric : 𝟭 (Pointed bicharToric) ≅ 𝟭 (Pointed bicharToric) :=
  autOfUnits fun x => bicharToric.toFun x x

end Pointed

end TensorCat
