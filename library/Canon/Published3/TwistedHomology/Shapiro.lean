/-
Shapiro's lemma for chains with twisted coefficients.
-/
import Canon.Lemmas.Links3.TwistedHomology.Coset

/-!
# Shapiro's lemma for chains with twisted coefficients

The chains of a simplicial set with coefficients in an induced representation are the chains with
coefficients in the original representation, for the action of the smaller group.

## Main definitions

* `Published3.twistedChainsIndIso`: this isomorphism, for the representation induced along any
  homomorphism of groups.
* `Published3.cosetTwistedChainsIso`: the case of the coefficients `R[π/S][t^{±1}]` of the twisted
  Alexander modules of a group `π` with a subgroup `S`.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology
open scoped LaurentPolynomial

noncomputable section

namespace Published3

/-- **Shapiro's lemma** for chains with twisted coefficients.  Let `e : G → H` be a homomorphism of
groups, `A` a representation of `G` and `M` a simplicial set with an action of `H`.  This is the
isomorphism from the chains of `M`, with the action of `G` through `e`, twisted by `A`, to the
chains of `M` twisted by the representation `k[H] ⊗_{k[G]} A` of `H` that `A` induces.  It sends the
class of `x ⊗ a` to the class of `x ⊗ (1 ⊗ a)`.  For a covering space `N̂` of `N` and the singular
simplices `M` of their common universal cover, with `G = π₁(N̂)` and `H = π₁(N)`, it gives
`H_i(N̂; A) ≅ H_i(N; ℤ[π₁(N)] ⊗_{ℤ[π₁(N̂)]} A)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Hillman, Livingston and Naik, Twisted Alexander polynomials of periodic knots,
arXiv:math/0412380, §2, Theorem 6 (Shapiro's Lemma) -/
def twistedChainsIndIso {k G H : Type u} [CommRing k] [Group G] [Group H] (e : G →* H)
    (A : Rep.{u} k G) (M : SimplicialObject (Action (Type u) H)) :
    twistedChains A (M ⋙ Action.res (Type u) e) ≅ twistedChains (Rep.ind e A) M :=
  haveI := isIso_twistedChainsMap_indUnit e A M
  asIso (twistedChainsMap (B := Rep.ind e A) e (𝟙 (M ⋙ Action.res (Type u) e)) (indUnit e A))

/-- **Shapiro's lemma** for the coefficients of twisted Alexander modules.  Let `S` be a subgroup of
a group `π`, let `φ` be a homomorphism from `π` to the integers, `R` a commutative ring and `L` a
simplicial set with an action of `π`.  This is the isomorphism from the chains of `L`, with the
action of `S`, with coefficients in `R[t^{±1}]`, on which `s` acts as multiplication by `t^{φ(s)}`,
to the chains of `L` with coefficients in `R[π/S][t^{±1}]`, on which `g` acts by
`p ⊗ c ↦ t^{φ(g)} p ⊗ g c`.  It sends the class of `x ⊗ p` to the class of `x ⊗ (p ⊗ S)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Hillman, Livingston and Naik, Twisted Alexander polynomials of periodic knots,
arXiv:math/0412380, §2, Theorem 6 (Shapiro's Lemma); Friedl and Kim, The Thurston norm, fibered
manifolds and twisted Alexander polynomials, arXiv:math/0505594, 1.2 -/
def cosetTwistedChainsIso {π : Type} [Group π] (S : Subgroup π) (φ : π →* Multiplicative ℤ)
    (R : Type) [CommRing R] (L : SimplicialObject (Action Type π)) :
    twistedChains (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) ≅
      twistedChains (cosetCoefficients S φ R) L :=
  haveI := isIso_twistedChainsMap_cosetInclusion S φ R L
  asIso (twistedChainsMap S.subtype (𝟙 (L ⋙ Action.res Type S.subtype)) (cosetInclusion S φ R))

end Published3

end
