import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Singular chains on small simplices

Let `𝒰` be a collection of subsets of a topological space `X`. A singular simplex of `X` is *small*
for `𝒰` if its image lies in a single member of `𝒰`. Faces and degeneracies of small simplices are
small, so the chains on them form a chain complex. If the interiors of the members of `𝒰` cover `X`,
this complex has the same homology as the complex of all singular chains.

## Main definitions

* `Published3.smallSimplices 𝒰`: the simplicial subset of the small singular simplices.
* `Published3.smallChains R 𝒰`: the chain complex of the small singular chains.
-/

universe u

noncomputable section

namespace Published3

variable (R : Type u) [CommRing R] {X : TopCat.{u}} (𝒰 : Set (Set X))

/-- The **small singular simplices** of a topological space `X` for a collection `𝒰` of subsets of
`X`: the singular simplices whose image is contained in a single member of `𝒰`. They form a
simplicial subset of the singular simplicial set of `X`, for composition with a map of standard
simplices does not enlarge the image.

See more: Miller, Lectures on Algebraic Topology, Definition 11.3 -/
def smallSimplices : (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv X n σ) ⊆ V}
  map _ _ := fun ⟨V, hV, hσ⟩ => ⟨V, hV, Set.range_subset_iff.2 fun _ => hσ ⟨_, rfl⟩⟩

/-- The chain complex `C^𝒰_*(X; R)` of the **small singular chains** of `X` for a collection `𝒰` of
subsets of `X`: the chains `∑ rᵢ σᵢ` with coefficients in the commutative ring `R` all of whose
simplices `σᵢ` have their image in some member of `𝒰`, with the boundary of singular chains. For
`𝒰 = {A, B}` it is the complex `C_*(A + B; R)` of the sums of a chain of `A` and a chain of `B`.

See more: Miller, Lectures on Algebraic Topology, Definition 11.3 -/
def smallChains : ChainComplex (ModuleCat.{u} R) ℕ :=
  (smallSimplices 𝒰).toSSet.chainComplex (ModuleCat.of R R)

end Published3
