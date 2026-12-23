import Canon.Hecke.Star

/-!
# The star structure on the inductive limit of the complex Hecke algebras

For a complex parameter `q`, the Hecke algebras `H_n(q)` of type `A` with quadratic relation
`g ^ 2 = (q - 1) g + q` form a tower, whose inductive limit `H_∞(q)` is
`HeckeAlgebraB.Limit ℂ (q - 1) q`.  For `q` real or of modulus one, `q ≠ -1`, every stage has a
star operation, the conjugate-linear involutive anti-automorphism that fixes the idempotent
generators.  `Published.Hecke.IsLimitStarStructure q s` says that `s` is the star operation that
they induce on the limit.
-/

namespace Published.Hecke

open HeckeAlgebraB

/-- `IsLimitStarStructure q s` says that the map `s` is the star operation of the inductive limit
`H_∞(q)` of the tower `H_0(q) → H_1(q) → H_2(q) → ⋯` of complex Hecke algebras: on the image of
each stage `H_n(q)` it is the star operation of that stage, which is conjugate-linear, involutive,
reverses products and fixes each idempotent generator `e_i = (q - g_i) / (1 + q)`.

Convention: a predicate on the map, as for the single stages; such a map exists exactly for `q` real or of modulus one, and it is unique for `q ≠ -1`; for `q = -1`, outside the source's range, the `e_i` are `0` and place no condition.

See more: andersen-ueno-rt-from-cft p.15
See more: jordans-sl-n-type p.8 -/
def IsLimitStarStructure (q : ℂ) (s : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q) : Prop :=
  ∀ n : ℕ, ∃ t : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
    IsStarStructure q t ∧ ∀ x, s (toLimit (q - 1) q n x) = toLimit (q - 1) q n (t x)

end Published.Hecke
