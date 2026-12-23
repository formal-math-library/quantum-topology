/-
Jones–Wenzl idempotents of the Temperley–Lieb algebras: internal clasps, Wenzl's recursion and
the characterisation by the generators.
-/
import Canon.TemperleyLieb.Algebra
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- An internal clasp of size `n`: an element `P` of the Temperley–Lieb algebra on `n` strands
whose coefficient at the identity diagram is `1` and whose product `P * D` with every basis
diagram `D` other than the identity is zero.

See more: kuperberg-spiders p.8
Convention: the source's clasp is an idempotent, tacitly nonzero, annihilating the basis diagrams other than `1`; here idempotency is a consequence: annihilation gives `P * P = c • P` with `c` the coefficient of `P` at `1`, and `c = 1` is asked; over a field `c = 1` says that `P` is a nonzero idempotent. -/
def IsInternalClasp (P : TL k δ n) : Prop :=
  TL.eps k δ n P = 1 ∧ ∀ D : Diagram n n, TL.basis k δ n D ≠ 1 → P * TL.basis k δ n D = 0

/-- The Jones–Wenzl elements of the Temperley–Lieb algebras, given by Wenzl's recursion: the
elements on zero and on one strand are `1`, and the element on `n + 2` strands is
`J - (Δ n / Δ (n + 1)) • (J * e * J)`, where `J` is the element on `n + 1` strands with one more
strand added on the right, `e` is the last generator of the algebra on `n + 2` strands, and
`Δ j` is the value at the loop value `δ` of the `j`-th Chebyshev polynomial `S`, so that
`Δ 0 = 1`, `Δ 1 = δ` and `Δ (j + 2) = δ * Δ (j + 1) - Δ j`.

See more: costantino-le-stated-skein p.26
See more: costantino-le-stated-skein p.27
Convention: at the source's loop value, minus the quantum integer 2, `Δ j` is `(-1) ^ j` times the quantum integer `j + 1`, so `-(Δ n / Δ (n + 1))` is its quotient of the quantum integers `n + 1` and `n + 2`; the quotient is taken as `0` when `Δ (n + 1)` is not a unit; on zero strands the element is `1`. -/
noncomputable def jonesWenzl (k : Type u) [CommRing k] (δ : k) : (n : ℕ) → TL k δ n
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) -
      ((Polynomial.Chebyshev.S k n).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) •
        (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) *
          TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
          TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)))

/-- A Jones–Wenzl idempotent of the Temperley–Lieb algebra on `n` strands: an idempotent that
differs from `1` by an element of the two-sided ideal spanned by the generators and whose
products with every generator, on either side, are zero.

See more: standard textbooks
Convention: zero is excluded by asking that `f - 1` lie in the ideal of the generators, that is, that the coefficient of `f` at the identity diagram be `1`; over a field this is the same as `f ≠ 0` for an idempotent annihilated by the generators. -/
def IsJonesWenzlIdempotent (f : TL k δ n) : Prop :=
  f * f = f ∧ f - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = TL.gen k δ i hi} ∧
    ∀ i hi, TL.gen k δ i hi * f = 0 ∧ f * TL.gen k δ i hi = 0

end TemperleyLiebB
