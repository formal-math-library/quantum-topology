import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The category of finite-dimensional representations of a group

For a field `k` and a group `G`, Mathlib's `Rep k G` is the category of representations of `G` on
`k`-vector spaces of any dimension. Its objects of finite dimension contain the unit and are closed
under `⊗`, so they form a full `k`-linear monoidal subcategory. Neither finiteness of `G` nor an
assumption on `k` is needed for this; over a finite group with `|G| ≠ 0` in `k` the subcategory is
semisimple.

## Main definitions

* `Rep.finiteDimensional k G`: the property of having finite dimension over `k`.
* `Rep.FinDim k G`: the full subcategory that it cuts out.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace Rep

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- A representation of `G` over `k` is finite-dimensional when its underlying vector space is.
Here `G` is any group and `k` any field.

See more: dgno-braided-fusion-i p.36 -/
def finiteDimensional : ObjectProperty (Rep.{u} k G) := fun V => Module.Finite k V.V

/-- The unit is finite-dimensional, and so is a tensor product of finite-dimensional
representations. -/
instance : (finiteDimensional k G).IsMonoidal where
  prop_unit := inferInstanceAs (Module.Finite k k)
  prop_tensor X Y hX hY := by
    have : Module.Finite k X.V := hX
    have : Module.Finite k Y.V := hY
    exact inferInstanceAs (Module.Finite k (TensorProduct k X.V Y.V))

/-- The category `Rep(G)` of finite-dimensional representations, as a full monoidal subcategory of
`Rep k G`. Here `G` is any group and `k` any field.

See more: dgno-braided-fusion-i p.36 -/
abbrev FinDim : Type (u + 1) := (finiteDimensional k G).FullSubcategory

/-- The representation underlying an object of `Rep(G)`. -/
abbrev FinDim.toRep {k : Type u} [Field k] {G : Type u} [Group G] (V : FinDim k G) : Rep.{u} k G :=
  V.obj

end Rep
