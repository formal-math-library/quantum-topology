/-
The summands of Khovanov's arc algebra.
-/
import Canon.Khovanov.ArcAlgebra.Algebra

/-!
# The summands of the arc algebra

Khovanov's arc algebra `Hⁿ` is the direct sum over the pairs of crossingless matchings `a`, `b` of
the groups `_b(Hⁿ)_a = F(W(b) a)`.

## Main definition

* `Published3.ArcAlgebra.summand b a`: the summand `_b(Hⁿ)_a`, a subgroup of `Hⁿ`.
-/

open KhovanovArc

namespace Published3.ArcAlgebra

/-- The summand `_b(Hⁿ)_a = F(W(b) a)` of the arc algebra `Hⁿ`, for crossingless matchings `a` and
`b` of `2 n` points: the subgroup of the elements whose only nonzero coordinates are those at the
labellings of the circles of `W(b) a`.

See more: khovanov-crossingless-matchings-cohomology p.3
See more: khovanov-functor-valued-tangles p.14
Convention: the labellings of the circles of `W(b) a` are the basis vectors of `KhovanovArc.ArcAlgebra n` with the pair `(a, b)`, the lower matching first. -/
def summand {n : ℕ} (b a : Matching n) : AddSubgroup (ArcAlgebra n) where
  carrier := {x | ∀ v, x v ≠ 0 → v.1 = (a, b)}
  zero_mem' _ hv := absurd rfl hv
  add_mem' {x y} hx hy v hv := by
    by_cases h : x v = 0
    · exact hy v fun h' => hv (show x v + y v = 0 by rw [h, h', add_zero])
    · exact hx v h
  neg_mem' {x} hx v hv := hx v fun h => hv (show -x v = 0 by rw [h, neg_zero])

end Published3.ArcAlgebra
