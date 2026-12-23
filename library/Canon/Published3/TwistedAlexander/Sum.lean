/-
Twisted Alexander modules of a direct sum of representations.
-/
import Canon.Lemmas.Links3.TwistedAlexander.Sum

/-!
# Twisted Alexander modules of direct sums

The twisted Alexander modules of a direct sum of two representations are the direct sums of the
twisted Alexander modules of the summands.

## Main definition

* `Published3.groupAlexanderModuleProdEquiv`: the isomorphism.
-/

open Published3.TwistedAlexander
open scoped LaurentPolynomial

noncomputable section

namespace Published3

/-- Let `φ : G → ℤ` be a homomorphism and let `ρ` and `σ` be representations of the group `G` on
modules `V` and `W`.  In every degree `i` this is the *isomorphism from the twisted Alexander module
`H_i(G; (V × W)[t^{±1}])` of the direct sum of `ρ` and `σ` to the direct sum of the twisted
Alexander modules `H_i(G; V[t^{±1}])` and `H_i(G; W[t^{±1}])`*.  Its two components are induced by
the projections of `V × W` to `V` and `W`.

See more: standard notion (homology with local coefficients is additive in the coefficients) -/
def groupAlexanderModuleProdEquiv {G R V W : Type} [Group G] [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (φ : G →* Multiplicative ℤ)
    (ρ : Representation R G V) (σ : Representation R G W) (i : ℕ) :
    groupAlexanderModule φ (ρ.prod σ) i ≃ₗ[R[T;T⁻¹]]
      groupAlexanderModule φ ρ i × groupAlexanderModule φ σ i :=
  LinearEquiv.ofBijective
    ((moduleMap φ (ρ := ρ.prod σ) (σ := ρ) (LinearMap.fst R V W) (fun _ => rfl) i).prod
      (moduleMap φ (ρ := ρ.prod σ) (σ := σ) (LinearMap.snd R V W) (fun _ => rfl) i))
    (bijective_moduleMap_fst_prod_snd φ ρ σ i)

end Published3

end
