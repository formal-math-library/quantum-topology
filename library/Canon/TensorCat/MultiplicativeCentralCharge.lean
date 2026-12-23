import Canon.FieldTheory.MaxCyclotomic
import Canon.TensorCat.GaussSum
import Canon.TensorCat.GlobalDim

/-!
# The multiplicative central charge for an embedding of the cyclotomic numbers

The Gauss sum `τ⁺(C) = ∑ θ_X d(X)^2` and the global dimension `dim(C)` of a modular category
`C` over a field `k` lie in the maximal cyclotomic subfield `k_cyc` of `k`, and the global
dimension is totally positive.  So an embedding of `k_cyc` into the complex numbers turns them
into a complex number and a positive real number, and the multiplicative central charge is the
quotient of the first by the positive square root of the second.

The Gauss sum is `TensorCat.gaussSum k θ 1`, the global dimension is `TensorCat.globalDim k C`
and the subfield is `maxCyclotomic k`.

## Main definition

* `TensorCat.multiplicativeCentralCharge ι θ`: the multiplicative central charge of `C` with
  the ribbon structure `θ` for the embedding `ι` of `maxCyclotomic k` into `ℂ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- The multiplicative central charge `ξ(C) = τ⁺(C) / √(dim C)` of a modular category `C` over
a field `k` with ribbon structure `θ`, relative to an embedding `ι` of the maximal cyclotomic
subfield `k_cyc` of `k` into `ℂ`.  The Gauss sum `τ⁺(C) = ∑ θ_X d(X)^2`, the sum over the
isomorphism classes of simple objects of the twist times the square of the dimension, and the
global dimension `dim(C)` are elements of `k_cyc`; the central charge is the image under `ι`
of the Gauss sum divided by the positive real square root of the image under `ι` of the global
dimension.

Convention: taken for every pre-modular `C`, as the Gauss sum is. The root is the real square root of the real part of `ι (dim C)`, a positive real in the source's setting. The value is `0` when `C` with `θ` is not pre-modular, or `τ⁺(C)` or `dim(C)` is not in `k_cyc`.

See more: dgno-braided-fusion-i p.66
See more: egno-tensor-categories p.247
See more: lan-kong-wen-modular-extensions p.22
See more: dgno-braided-fusion-i p.66 -/
noncomputable def multiplicativeCentralCharge {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (ι : maxCyclotomic k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) : ℂ :=
  if h : IsPremodular k θ ∧ gaussSum k θ 1 ∈ maxCyclotomic k ∧
      globalDim k C ∈ maxCyclotomic k then
    ι ⟨gaussSum k θ 1, h.2.1⟩ / (Real.sqrt (ι ⟨globalDim k C, h.2.2⟩).re : ℝ)
  else 0

end TensorCat
