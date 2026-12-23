/-
The idempotents of Khovanov's arc algebra.
-/
import Canon.Khovanov.ArcAlgebra.Algebra

/-!
# The idempotents of the arc algebra

For a crossingless matching `a` of `2 n` points the closed one-manifold `W(a) a` consists of `n`
circles, and the summand `F(W(a) a){n}` of the arc algebra `Hⁿ` is the tensor power of Khovanov's
algebra over these circles.  Its element `1 ⊗ ⋯ ⊗ 1` is the idempotent `1_a` of the arc algebra.

## Main definitions

* `Published3.arcIdempotent a`: the idempotent `1_a`.
-/

open KhovanovArc

namespace Published3

/-- The **idempotent** `1_a` of Khovanov's arc algebra `Hⁿ` at the crossingless matching `a` of
`2 n` points: the element `1 ⊗ ⋯ ⊗ 1` of the summand `F(W(a) a){n}`, that is, the basis vector in
which every circle of `W(a) a` has the label `1`.

See more: khovanov-functor-valued-tangles p.16
Convention: the label `false` of a circle is `1` and `true` is `X`. -/
def arcIdempotent {n : ℕ} (a : Matching n) : ArcAlgebra n :=
  Pi.single (⟨(a, a), fun _ => false⟩ : Generator (vertical n) (verticalState n)) 1

end Published3
