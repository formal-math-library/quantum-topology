import Mathlib.Data.Fintype.Card

namespace Function

/-- A function `f : S → T` out of a finite set is *regular* if all elements of its image have
fibres of the same size: for all `s₁ s₂ ∈ S` the fibres `f⁻¹(f(s₁))` and `f⁻¹(f(s₂))` have the
same size. Only the non-empty fibres are compared, so a regular function need not be surjective.
Every injective function is regular (all its non-empty fibres are singletons), and so is every
constant function. The empty function is regular. The codomain need not be finite.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(prose before Theorem 8.4).
Catalogue: nt-def-regular-function-between-finite-sets. -/
def IsFiberRegular {S T : Type*} [Fintype S] [DecidableEq T] (f : S → T) : Prop :=
  ∀ s₁ s₂ : S,
    (Finset.univ.filter fun s => f s = f s₁).card = (Finset.univ.filter fun s => f s = f s₂).card

/-- A map `Φ : A → B` between finite sets is a *uniform cover* of `B` by `A` if it is surjective
and every fibre `Φ⁻¹(b)`, `b ∈ B`, has `|A|/|B|` elements. The fibre size is stated without
division, as `|Φ⁻¹(b)| · |B| = |A|`. Equivalently, `Φ` is a surjective regular function
(`Function.IsFiberRegular`). When `A` is non-empty, the pushforward under `Φ` of the uniform
distribution on `A` is then the uniform distribution on `B`. The source takes `A` and `B`
non-empty. Here the empty map `∅ → ∅` is also a uniform cover, and the empty map `∅ → B` with `B`
non-empty is not.
See more: Green–Tao, The primes contain arbitrarily long arithmetic progressions, §4, unnumbered.
Catalogue: nt-def-uniform-cover-of-a-finite-set. -/
structure IsUniformCover {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (Φ : A → B) :
    Prop where
  /-- Every point of `B` is covered by `Φ`. -/
  surjective : Function.Surjective Φ
  /-- Every fibre `Φ⁻¹(b)` has `|A|/|B|` elements, in the form `|Φ⁻¹(b)| · |B| = |A|`. -/
  card_fiber_mul_card : ∀ b : B,
    (Finset.univ.filter fun a => Φ a = b).card * Fintype.card B = Fintype.card A

end Function
