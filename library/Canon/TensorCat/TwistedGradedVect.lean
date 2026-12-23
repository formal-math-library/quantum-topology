/-
Graded vector spaces with twisted associator, as a bundled linear monoidal category.
-/
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.VecG

/-!
# The linear monoidal category `Vec_G^ω`

For a field `k`, a group `G` and a 3-cocycle `ω` on `G` with values in the units of `k`, the
finite-dimensional `G`-graded vector spaces over `k` and the linear maps that preserve the
grading form a `k`-linear category. With the tensor product of graded vector spaces and the
associativity constraint twisted by `ω` it is a `k`-linear monoidal category, written
`Vec_G^ω`.

## Main definitions

* `TensorCat.twistedGradedVect k ω`: the category `Vec_G^ω` with its `k`-linear and monoidal
  structures, as a bundled linear monoidal category over `k`.
-/

namespace TensorCat

open CategoryTheory

universe u v

/-- The `k`-linear monoidal category `Vec_G^ω` of a field `k`, a group `G` and a 3-cocycle
`ω` on `G` with values in the units of `k`. Its objects are the finite-dimensional `G`-graded
vector spaces over `k` and its morphisms are the linear maps that preserve the grading; the
morphisms between two objects form a vector space over `k` and composition is bilinear. The
tensor product is that of graded vector spaces, so that `δ_g ⊗ δ_h = δ_{gh}` for the
one-dimensional spaces `δ_g` in degree `g`, with unit `δ_1`, and the associativity constraint
of `(δ_g ⊗ δ_h) ⊗ δ_m` is the scalar `ω g h m`.

It is the category `TensorCat.VecG k ω` together with its additive, linear and monoidal
structures, bundled as a linear monoidal category over `k`.

Convention: the category is the matrix model `TensorCat.VecG k ω`, in which a graded space is given by a homogeneous basis and a linear map by its matrix; the cocycle need not be normalized, and the unitors on `δ_g` are then the scalars `(ω 1 1 g)⁻¹` and `ω g 1 1`.

See more: egno-tensor-categories p.45
See more: egno-tensor-categories p.44
See more: egno-tensor-categories p.19
See more: egno-tensor-categories p.45 -/
def twistedGradedVect (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : LinearMonoidalCat.{u, u, max 1 v} k :=
  ⟨VecG k ω⟩

end TensorCat
