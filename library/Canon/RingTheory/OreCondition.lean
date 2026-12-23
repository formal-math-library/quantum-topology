import Mathlib.Algebra.Group.Submonoid.Defs

/-!
# The Ore condition

The condition on a multiplicative subset `S` of a ring, not necessarily commutative, under which
right fractions `a * s⁻¹` with denominators in `S` can be multiplied: a fraction `s⁻¹ * b` can be
rewritten as `b₁ * s₁⁻¹`.
-/

/-- A submonoid `S` of a monoid `M` satisfies the *Ore condition* when for every `b : M` and every
`s ∈ S` there are `b₁ : M` and `s₁ ∈ S` with `b * s₁ = s * b₁`. This is the condition on the
right: the new denominator `s₁` stands to the right of `b`, and `s` to the left of `b₁`.

The source states it for a multiplicative subset `S` of a ring `R`, not assumed commutative, with
`0 ∉ S`; only the multiplication of `R` is used, and a ring is read here through its
multiplicative monoid. The hypothesis `0 ∉ S` is not imposed: when `0 ∈ S` the condition holds
with `s₁ = 0` and `b₁ = 0`.

See more: karuo-korinman-semi-weight p.41
See more: karuo-korinman-semi-weight p.41 -/
def Submonoid.OreCondition {M : Type*} [Monoid M] (S : Submonoid M) : Prop :=
  ∀ (b : M) (s : S), ∃ (b₁ : M) (s₁ : S), b * s₁ = s * b₁
