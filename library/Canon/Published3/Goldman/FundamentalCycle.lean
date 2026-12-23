/-
Goldman's fundamental cycle of a surface group, by Fox calculus.
-/
import Canon.Alexander.FoxCalculus
import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# The fundamental cycle of a surface group

A relation `R` among elements `x i` of a group `π` gives the 2-chain `∑ᵢ (∂R/∂xᵢ, xᵢ)` of the bar
complex of `π`, where `∂R/∂xᵢ` are the Fox derivatives of the word `R`, read in the group ring of
`π`, and a pair `(u, y)` is additive in its first entry `u`.  For the product of the commutators of
the standard generators of a surface group this is a cycle that represents the fundamental class.

## Main definitions

* `Published3.foxChain f R`: the chain of the word `R`, read in the group `π` along `f`.
* `Published3.surfaceFundamentalCycle a b`: the fundamental cycle of a surface group with the
  standard generators `a`, `b`.
-/

namespace Published3

variable {π : Type*} [Group π]

/-- The bar chain `∑ᵢ (∂R/∂xᵢ, xᵢ)` of a word `R` in the letters `xᵢ`, read in the group `π` along
the homomorphism `f`.  The chain `(u, y)` is additive in `u`, an element of the group ring of `π`:
it is `∑ₕ u(h) (h, y)`. -/
noncomputable def foxChain {α : Type*} [Fintype α] [DecidableEq α] (f : FreeGroup α →* π)
    (R : FreeGroup α) : π × π →₀ ℤ :=
  ∑ i, (Alexander.foxRow f R i).coeff.mapDomain fun h => (h, f (FreeGroup.of i))

/-- **Goldman's fundamental cycle of a surface group**: the 2-chain
`∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` of the bar complex of the group `π`, where
`R = ⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆` and the derivatives are Fox's.  When `R = 1` in `π` it is a
cycle, and when `π` is the fundamental group of a closed oriented surface of genus `g ≥ 1` with the
standard generators `aᵢ`, `bᵢ` its class generates the second homology group of `π`.

See more: goldman-symplectic-nature p.24 ; goldman-symplectic-nature p.23
Convention: stated for any elements `aᵢ`, `bᵢ` of any group; the source's case is that of standard generators of a surface group. A pair `(x, y)` has boundary `x - x y + y`. -/
noncomputable def surfaceFundamentalCycle {g : ℕ} (a b : Fin g → π) : π × π →₀ ℤ :=
  foxChain (FreeGroup.lift (Sum.elim a b)) (SurfaceGroup.relator g)

end Published3
