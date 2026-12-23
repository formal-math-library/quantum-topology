import Canon.Lemmas.Links2.Covering.SimplexLifts
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# The transfer of a finite-sheeted covering

A covering map `p : E → X` with finite fibres induces homomorphisms from the singular homology of
`X` to that of `E`, in the direction opposite to `p`. On chains, a singular simplex of `X` goes to
the sum of all its lifts to `E`; for a double cover these are two.

## Main definitions

* `Published2.Covering.transferChain`: the transfer on singular chains.
* `Published2.Covering.transfer`: the transfer on singular homology.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe w v u

noncomputable section

namespace Published2.Covering

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {E X : TopCat.{w}} {p : E ⟶ X}

/-- Maps that send each simplex to the sum of its lifts commute with the boundary. -/
private theorem comm_of_sum_lifts {A : C} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    {n : ℕ} (s : ((TopCat.toSSet.obj X).chainComplex A).X (n + 1) ⟶
      ((TopCat.toSSet.obj E).chainComplex A).X (n + 1))
    (t : ((TopCat.toSSet.obj X).chainComplex A).X n ⟶ ((TopCat.toSSet.obj E).chainComplex A).X n)
    (hs : ∀ σ, (TopCat.toSSet.obj X).ιChainComplex σ ≫ s =
      ∑ τ ∈ (finite_simplex_lifts hp hfin σ).toFinset, (TopCat.toSSet.obj E).ιChainComplex τ)
    (ht : ∀ σ, (TopCat.toSSet.obj X).ιChainComplex σ ≫ t =
      ∑ τ ∈ (finite_simplex_lifts hp hfin σ).toFinset, (TopCat.toSSet.obj E).ιChainComplex τ) :
    s ≫ ((TopCat.toSSet.obj E).chainComplex A).d (n + 1) n =
      ((TopCat.toSSet.obj X).chainComplex A).d (n + 1) n ≫ t := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [← Category.assoc, hs, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ht, SSet.ιChainComplex_d]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  exact congrArg _ (sum_simplex_lifts hp hfin (SimplexCategory.δ i).op σ fun τ =>
    (TopCat.toSSet.obj E).ιChainComplex (R := A) τ)

/-- The **transfer** of a finite-sheeted covering map `p : E → X` on singular chains: the chain map
from the singular chains of `X` to those of `E` that sends a singular simplex of `X` to the sum of
its lifts to `E`, that is, of the singular simplices of `E` whose composition with `p` it is. If the
covering has `n` sheets, there are `n` lifts. The coefficients lie in any object `A`, for instance
an abelian group.

See more: standard textbooks -/
def transferChain (A : C) (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    (TopCat.toSSet.obj X).chainComplex A ⟶ (TopCat.toSSet.obj E).chainComplex A where
  f n := Sigma.desc fun σ : (TopCat.toSSet.obj X) _⦋n⦌ =>
    ∑ τ ∈ Set.Finite.toFinset (s := {τ | (TopCat.toSSet.map p).app _ τ = σ})
      (finite_simplex_lifts hp hfin σ), (TopCat.toSSet.obj E).ιChainComplex τ
  comm' := by
    rintro _ n rfl
    exact comm_of_sum_lifts hp hfin _ _ (fun _ => Sigma.ι_desc _ _) fun _ => Sigma.ι_desc _ _

/-- The **transfer** of a finite-sheeted covering map `p : E → X` on singular homology: the map
from `H_n(X; A)` to `H_n(E; A)` induced by the transfer on chains, which sends a singular simplex to
the sum of its lifts.

See more: standard textbooks -/
def transfer [CategoryWithHomology C] (A : C) (n : ℕ) (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    ((singularHomologyFunctor C n).obj A).obj X ⟶ ((singularHomologyFunctor C n).obj A).obj E :=
  HomologicalComplex.homologyMap (transferChain A hp hfin) n

end Published2.Covering
