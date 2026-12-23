import Canon.LinearAlgebra.TripleContraction
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# The invariant form on the target of the Johnson homomorphism

Let `H` be the first homology group of a closed oriented surface of genus `g`, with the intersection
form.  The third exterior power of `H` has two forms that the symplectic group preserves: the
determinants of the intersection numbers, and the intersection number of the contractions.  One
combination of them vanishes on the subgroup `ω ∧ H`, where `ω` is the class of the form.  It is the
invariant form of the quotient of `Λ³H` by `ω ∧ H`, where the Johnson homomorphism of the closed
surface takes its values.

## Main definitions

* `Published2.tripleForm Q g`: this form on the third exterior power.
-/

noncomputable section

namespace Published2

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The **invariant form** `4 (g - 1) ⟨ξ, η⟩ - C ξ · C η` on the third exterior power of the first
homology `M` of a surface of genus `g`, where `x · y` is the intersection form `Q`, the form
`⟨ξ, η⟩` is given by `⟨a ∧ b ∧ c, a' ∧ b' ∧ c'⟩ = det (x · x')` for `x` in `(a, b, c)` and `x'` in
`(a', b', c')`, and `C` is the contraction `a ∧ b ∧ c ↦ 2 ((a · b) c + (b · c) a + (c · a) b)`.

See more: standard notion (Morita, Families of Jacobian manifolds and characteristic classes of surface bundles I)
Convention: stated for every bilinear form on a module over a commutative ring and every number `g`; the form is unique up to a factor, and this factor makes it integral. -/
def tripleForm (Q : LinearMap.BilinForm R M) (g : ℕ) : LinearMap.BilinForm R (⋀[R]^3 M) :=
  (4 * ((g : R) - 1)) • (exteriorPower.pairingDual R M 3 ∘ₗ exteriorPower.map 3 Q) -
    Q.compl₁₂ (exteriorPower.tripleContraction Q) (exteriorPower.tripleContraction Q)

end Published2
