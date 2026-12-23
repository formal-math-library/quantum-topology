/-
The abelianisation of the group of a torus knot.
-/
import Canon.Published3.Knot.TorusKnotGroup
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# The abelianisation of a torus knot group

The abelianisation of the group of a knot is infinite cyclic. For the torus knot `T(p, q)`, whose
group has the presentation `⟨a, b | a ^ p = b ^ q⟩` with `p` and `q` coprime, it sends `a` to
`t ^ q` and `b` to `t ^ p`, where `t` generates the infinite cyclic group.

## Main definitions

* `Published.KnotGroup.torusAbelianization p q`: the homomorphism from the torus knot group to the
  infinite cyclic group.
-/

namespace Published.KnotGroup

open Published3 (TorusKnotGroup)

/-- The homomorphism from the torus knot group `⟨a, b | a ^ p = b ^ q⟩` to the infinite cyclic
group with generator `t` that sends `a` to `t ^ q` and `b` to `t ^ p`. For coprime `p` and `q` it is
the abelianisation of the group. The infinite cyclic group is `Multiplicative ℤ`, and `t ^ n` is
`Multiplicative.ofAdd n`.

See more: clay-rolfsen-ordered-groups p.43
See more: clay-rolfsen-ordered-groups p.44
Convention: of the two generators of the infinite cyclic quotient, `t` is the one with `a ↦ t ^ q` and `b ↦ t ^ p`; the same formula is kept for integers `p` and `q` that are not coprime, where the homomorphism is neither onto nor the abelianisation. -/
def torusAbelianization (p q : ℤ) : TorusKnotGroup p q →* Multiplicative ℤ :=
  TorusKnotGroup.lift (.ofAdd q) (.ofAdd p) (by
    simp only [← ofAdd_zsmul, smul_eq_mul, mul_comm q p])

end Published.KnotGroup
