/-
Jones–Wenzl idempotents of the Temperley–Lieb algebras in the form of an idempotent with
coefficient one at the identity diagram that the generators annihilate from the right.
-/
import Canon.TemperleyLieb.Algebra

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- A Jones–Wenzl idempotent of size `n`, also called an internal clasp of size `n`: an element
`P` of the Temperley–Lieb algebra on `n` strands whose coefficient at the identity diagram is
`1`, which is an idempotent, `P * P = P`, and whose product `P * e` with every generator `e` of
the algebra is zero.

See more: kuperberg-spiders p.8
Convention: strands are numbered from `0`, so the generators `e_1, …, e_{n-1}` are `TL.gen k δ i h` for `i + 1 < n`; the coefficients lie in any commutative ring `k`, the loop value `δ` is any element of `k`, and `n = 0` is allowed. -/
def IsJonesWenzlClasp (P : TL k δ n) : Prop :=
  TL.eps k δ n P = 1 ∧ P * P = P ∧ ∀ i hi, P * TL.gen k δ i hi = 0

end TemperleyLiebB
