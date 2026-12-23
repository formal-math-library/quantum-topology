import Canon.Published3.SingularHomology.SmallChains

/-!
# The chain maps of the Mayer–Vietoris sequence

The small singular chains of a space `X` for a collection `𝒰` of its subsets are singular chains of
`X`, and the singular chains of a member of `𝒰` are small. For two subsets `A` and `B` of `X` the
chains of `A ∩ B`, the pairs of a chain of `A` and a chain of `B`, and the sums of two such chains
form a short exact sequence, which gives the Mayer–Vietoris sequence in homology.

## Main definitions

* `Published3.smallChainsInclusion R 𝒰`: the inclusion of the small chains in all singular chains.
* `Published3.memberChainsInclusion R hV`: the inclusion of the chains of a member `V` of `𝒰`.
* `Published3.mayerVietorisDiagonal R A B` and `Published3.mayerVietorisSum R A B`: the chain maps
  `x ↦ (x, -x)` and `(x, y) ↦ x + y`.
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace Published3

variable (R : Type u) [CommRing R] {X : TopCat.{u}} (𝒰 : Set (Set X))

/-- The inclusion `C^𝒰_*(X; R) → C_*(X; R)` of the small singular chains in the complex of all
singular chains of `X`.

See more: Miller, Lectures on Algebraic Topology, Definition 11.3, Theorem 11.4; Møller, From singular
chains to Alexander Duality, 1.36 -/
def smallChainsInclusion : smallChains R 𝒰 ⟶ (TopCat.singularChainComplex R).obj X :=
  SSet.chainComplexMap (smallSimplices 𝒰).ι (ModuleCat.of R R)

variable {𝒰} in
/-- The chain map `C_*(V; R) → C^𝒰_*(X; R)` that the inclusion in `X` of a member `V` of the
collection `𝒰` induces: every singular simplex of `V` is small in `X`. For two subsets `A`, `B` and
`𝒰 = {A, B}` these are the inclusions of the chains of `A` and of `B` in the sums of such chains.

See more: Friedl, Algebraic Topology I–VI, §46.2, proof of Theorem 46.5; Sossinsky, Topology-2 -/
def memberChainsInclusion {V : Set X} (hV : V ∈ 𝒰) :
    (TopCat.singularChainComplex R).obj (TopCat.of V) ⟶ smallChains R 𝒰 :=
  SSet.chainComplexMap (SSet.Subcomplex.lift
    (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)) <| by
      rintro n _ ⟨τ, rfl⟩
      exact ⟨V, hV, Set.range_subset_iff.2 fun t => (TopCat.toSSetObjEquiv _ n τ t).2⟩)
    (ModuleCat.of R R)

variable (A B : Set X)

/-- The chain map `C_*(A ∩ B; R) → C_*(A; R) ⊕ C_*(B; R)`, `x ↦ (x, -x)`, of the Mayer–Vietoris
sequence.

See more: Friedl, Algebraic Topology I–VI, §46.2, proof of Theorem 46.5; Sossinsky, Topology-2 -/
def mayerVietorisDiagonal :
    (TopCat.singularChainComplex R).obj (TopCat.of ↥(A ∩ B)) ⟶
      (TopCat.singularChainComplex R).obj (TopCat.of A) ⊞
        (TopCat.singularChainComplex R).obj (TopCat.of B) :=
  biprod.lift
    ((TopCat.singularChainComplex R).map
      (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)))
    (-(TopCat.singularChainComplex R).map
      (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)))

/-- The chain map `C_*(A; R) ⊕ C_*(B; R) → C_*(A + B; R)`, `(x, y) ↦ x + y`, of the Mayer–Vietoris
sequence. Its target, the complex of the sums of a chain of `A` and a chain of `B`, is the complex
of the small chains for the collection `{A, B}`.

See more: Friedl, Algebraic Topology I–VI, §46.2, proof of Theorem 46.5; Sossinsky, Topology-2 -/
def mayerVietorisSum :
    (TopCat.singularChainComplex R).obj (TopCat.of A) ⊞
      (TopCat.singularChainComplex R).obj (TopCat.of B) ⟶ smallChains R {A, B} :=
  biprod.desc (memberChainsInclusion R (Set.mem_insert A {B}))
    (memberChainsInclusion R (Set.mem_insert_of_mem A (Set.mem_singleton B)))

end Published3
