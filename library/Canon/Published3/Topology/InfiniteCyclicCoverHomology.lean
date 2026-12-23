/-
The first homology of an infinite cyclic covering as an Alexander module.
-/
import Canon.Lemmas.Links3.Covering.CyclicCoverHomology

/-!
# The homology of an infinite cyclic covering

The Alexander module has a geometric and an algebraic description.  The geometric one is the first
homology of an infinite cyclic covering, on which the variable acts through the covering
transformation.  The algebraic one is the abelianised kernel of the homomorphism of the fundamental
group of the base onto the integers that belongs to the covering, on which the variable acts by
conjugation.

## Main definition

* `Published3.infiniteCyclicCoverHomologyEquiv`: the isomorphism of the two modules.
-/

open AlgebraicTopology LaurentPolynomial
open scoped unitInterval

namespace Published3

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-- **The first homology of an infinite cyclic covering** `p : E → X` **is the Alexander module.**
Let `φ` be the homomorphism of the fundamental group of `X` onto the integers that belongs to the
covering and its generating transformation `t`: the lift of a loop of class `γ` that starts at `e`
ends at `t ^ (-φ γ) e`.  The isomorphism of the Alexander module of `φ`, the abelianised kernel,
with the homology of `E` is linear over the Laurent polynomials.  It sends the class of the image of
a loop of `E` to the homology class of the loop.

See more: standard textbooks
Convention: the sign in the exponent makes the variable, which acts on the kernel of `φ` as the conjugation by an element with the value `1`, act on the homology as `t`; such an isomorphism is unique. -/
noncomputable def infiniteCyclicCoverHomologyEquiv (h : IsInfiniteCyclicCovering p t) {e : E}
    {φ : FundamentalGroup X (p e) →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hm : ∀ γ, (h.1.monodromy γ ⟨e, rfl⟩ : E) = (t ^ (-Multiplicative.toAdd (φ γ))) e) :
    Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Homeomorph.DeckHomology t h :=
  Classical.choose (p := fun Φ => ∀ (γ : Path e e) (k : φ.ker),
      (k : FundamentalGroup X (p e)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map h.1.continuous)) →
        Φ (Alexander.Module.mk φ hφ k) = cycleClass ℤ (singularChainComplexB ℤ E) 1
          (singularChainComplexB.ofSimplex ℤ 1
            ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval)))
    (existsUnique_linearEquiv_deckHomology h hφ hm).exists

end Published3
