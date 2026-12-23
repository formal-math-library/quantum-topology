import Canon.AlgebraicTopology.SingularCohomology

/-!
# The connecting map of an infinite cyclic covering

Let `p : E → Y` be an infinite cyclic covering with the generator `t` of its covering
transformations.  The cochains of `Y` are the cochains of `E` that `t` preserves, and `t^* - 1` maps
the cochains of `E` onto themselves.  The short exact sequence

`0 → C^*(Y) → C^*(E) → C^*(E) → 0`

gives the Wang sequence `⋯ → H^k(Y) → H^k(E) → H^k(E) → H^{k+1}(Y) → ⋯`.

## Main definitions

* `Published3.IsWangConnecting p t k d`: the map `d : H^k(E; A) → H^{k+1}(Y; A)` is the connecting
  map of this sequence.
-/

namespace Published3

open AlgebraicTopology

universe u

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {E Y : Type u}
  [TopologicalSpace E] [TopologicalSpace Y]

/-- The linear map `d : H^k(E; A) → H^{k+1}(Y; A)` is the **connecting map of the Wang sequence** of
the infinite cyclic covering `p : E → Y` with the generator `t` of the covering transformations.
The image of the class of a cocycle `z` is found as follows: write `z = t^* w - w` with a cochain
`w`; the coboundary of `w` is the pull-back `p^* y` of a cocycle `y` of `Y`; and `d [z] = [y]`.

See more: standard textbooks
Convention: the sequence belongs to the map `t^* - 1`, and `p`, `t` may be any maps; there is exactly one such map `d` when `p` is an infinite cyclic covering. -/
def IsWangConnecting (p : C(E, Y)) (t : E ≃ₜ E) (k : ℕ)
    (d : singularCohomologyB R E A k →ₗ[R] singularCohomologyB R Y A (k + 1)) : Prop :=
  ∀ (w : singularCochain E A k) (z : singularCocyclesB R E A k)
    (y : singularCocyclesB R Y A (k + 1)),
    singularCochainMap R A k t w - w = z.1 →
      singularCochainMap R A (k + 1) p y.1 = singularCoboundary R E A k w →
        d (Submodule.Quotient.mk z) = Submodule.Quotient.mk y

end Published3
