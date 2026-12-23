/-
The two-coloured Jones–Wenzl projectors: the elements of the Temperley–Lieb algebras with two
loop values that have coefficient one at the identity diagram and are annihilated by the
generators.
-/
import Canon.TemperleyLieb.Shaded

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ₁ δ₂ : k} {n : ℕ}

/-- A two-coloured Jones–Wenzl projector on `n` strands: an element of the Temperley–Lieb algebra
with two loop values whose coefficient at the identity diagram is `1` and whose products with
every generator, on the left and on the right, are zero.

See more: elias-williamson-soergel-calculus p.43
See more: elias-williamson-soergel-calculus p.42
See more: elias-williamson-soergel-calculus p.44
Convention: a predicate: existence is the source's theorem under its invertibility assumption. The source's `-x` is `δ₁`, the value of the circle closed off by `e₁`, and its `-y` is `δ₂`; the other flavour has `-y` for `δ₁`, `-x` for `δ₂`. Its `e_i` is `gen (i - 1)`. Any commutative ring `k`; `n = 0` allowed. -/
def ShadedTL.IsJonesWenzl (p : ShadedTL k δ₁ δ₂ n) : Prop :=
  (ShadedTL.basis k δ₁ δ₂ n).repr p (Diagram.id n) = 1 ∧
    ∀ (i : ℕ) (h : i + 1 < n),
      ShadedTL.gen k δ₁ δ₂ i h * p = 0 ∧ p * ShadedTL.gen k δ₁ δ₂ i h = 0

end TemperleyLiebB
