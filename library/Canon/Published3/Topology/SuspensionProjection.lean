import Canon.AlgebraicTopology.LoopSpace.Basic

/-!
# The projection onto an iterated suspension

The `n`-fold reduced suspension of a pointed space `X` is a quotient of the product of `X` with the
`n`-dimensional cube.

## Main definitions

* `Published3.suspensionProjection X n`: the quotient map `X × [0, 1]^n → Σ^n X`.
-/

open unitInterval

namespace Published3

universe u

/-- The quotient map `X × [0, 1]^n → Σ^n X` onto the `n`-fold reduced suspension of a pointed space
`X`.  It collapses to the base point all `(x, t)` for which `x` is the base point of `X` or a
coordinate of `t` is `0` or `1`, and is injective elsewhere.

See more: standard notion (Friedl, Algebraic Topology I–VI, §121.2, Definition (reduced suspension); Freed,
Bordism: old and new)
Convention: the last coordinate of the cube is that of the last suspension. -/
def suspensionProjection (X : PointedTopCat.{u}) :
    (n : ℕ) → C(X.right × (Fin n → I), ((PointedTopCat.iteratedSuspension n).obj X).right)
  | 0 => ⟨Prod.fst, continuous_fst⟩
  | n + 1 =>
    { toFun := fun p =>
        Quot.mk _ (suspensionProjection X n (p.1, fun i => p.2 i.castSucc), p.2 (Fin.last n))
      continuous_toFun := continuous_quot_mk.comp (by fun_prop) }

end Published3
