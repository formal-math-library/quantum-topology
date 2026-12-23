import Canon.Lemmas.Links2.AugmentedSmallChains
import Canon.Published2.ReducedHomology

/-!
# The Mayer–Vietoris sequence

Let `A` and `B` be subsets of a space `X` whose interiors cover `X`.  This file defines the maps of
the Mayer–Vietoris sequences

`⋯ → Hₙ₊₁(X) → Hₙ(A ∩ B) → Hₙ(A) ⊕ Hₙ(B) → Hₙ(X) → ⋯`

of singular homology and of reduced singular homology.

## Main definitions

* `Published2.MayerVietoris.difference H A B`: the map `H(A ∩ B) → H(A) × H(B)`, `x ↦ (x, -x)`.
* `Published2.MayerVietoris.sum H A B`: the map `H(A) × H(B) → H(X)`, `(x, y) ↦ x + y`.
* `Published2.MayerVietoris.chainSequence R A B`: the short sequence of singular chain complexes.
* `Published2.MayerVietoris.smallHomologyIso R U hU n`: small chains compute singular homology.
* `Published2.MayerVietoris.connecting R A B h n`: the connecting homomorphism.
* `Published2.MayerVietoris.reducedConnecting R A B h n`: that of reduced homology.
-/

universe u v w

open CategoryTheory Set SingularHomology AlgebraicTopology

namespace Published2.MayerVietoris

section Functor

variable {R : Type v} [Ring R] (H : TopCat.{u} ⥤ ModuleCat.{w} R) {X : TopCat.{u}} (A B : Set X)

/-- The first map `H(A ∩ B) → H(A) × H(B)` of the Mayer–Vietoris sequence of two subsets `A` and `B`
of a space, for a homology functor `H`.  It sends `x` to `(i x, -j x)`, where `i` and `j` are the
maps that the inclusions of `A ∩ B` in `A` and in `B` induce.

See more: Miller, Lectures on Algebraic Topology, Theorem 11.5 and its proof
Convention: the minus sign is on the second component; H is any functor from spaces to modules, such as singular homology or reduced singular homology in one degree. -/
def difference :
    H.obj (TopCat.of ↥(A ∩ B)) →ₗ[R] H.obj (TopCat.of A) × H.obj (TopCat.of B) :=
  (H.map (subspaceInclusion inter_subset_left)).hom.prod
    (-(H.map (subspaceInclusion inter_subset_right)).hom)

/-- The second map `H(A) × H(B) → H(X)` of the Mayer–Vietoris sequence of two subsets `A` and `B` of
a space `X`, for a homology functor `H`.  It sends `(x, y)` to the sum of the images of `x` and of
`y` under the maps that the inclusions of `A` and of `B` in `X` induce.

See more: Miller, Lectures on Algebraic Topology, Theorem 11.5 and its proof
Convention: H is any functor from spaces to modules, such as singular homology or reduced singular homology in one degree. -/
def sum : H.obj (TopCat.of A) × H.obj (TopCat.of B) →ₗ[R] H.obj X :=
  (H.map (subspaceι A)).hom.coprod (H.map (subspaceι B)).hom

end Functor

variable (R : Type u) [CommRing R] {X : TopCat.{u}}

/-- The short sequence `C(A ∩ B; R) → C(A; R) ⊕ C(B; R) → C(A + B; R)` of singular chain complexes,
for two subsets `A` and `B` of a space.  Here `C(A + B; R)` consists of the chains that are sums of
a chain in `A` and a chain in `B`; the first map sends `x` to `(x, -x)`, and the second one sends
`(x, y)` to `x + y`.

See more: Miller, Lectures on Algebraic Topology, Theorem 11.5 and its proof -/
noncomputable def chainSequence (A B : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (TopCat.smallChainComplexPairφ R X A B) (TopCat.smallChainComplexPairψ R X A B)
    (SmallChains.φ_comp_ψ A B R)

/-- For a family `U` of subsets of a space `X` whose interiors cover `X`, the isomorphism from the
homology of the singular chains of `X` that are small for `U` to the singular homology of `X`.  It
is induced by the inclusion of the small chains in all singular chains.

See more: Miller, Lectures on Algebraic Topology, Theorem 11.4; Møller, From singular chains to
Alexander Duality, Theorem 1.18 -/
noncomputable def smallHomologyIso {ι : Type*} (U : ι → Set X) (hU : ⋃ j, interior (U j) = univ)
    (n : ℕ) :
    TopCat.smallSingularHomology R X U n ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  (SmallChains.homotopyEquiv R X U hU).toHomologyIso n

variable (A B : Set X) (h : interior A ∪ interior B = univ) (n : ℕ)

/-- The connecting homomorphism `Hₙ₊₁(X; R) → Hₙ(A ∩ B; R)` of the Mayer–Vietoris sequence of two
subsets `A` and `B` whose interiors cover the space `X`.  A class of `X` is represented by a cycle
`x + y` with a chain `x` in `A` and a chain `y` in `B`, and it goes to the class of `∂x`.

See more: Miller, Lectures on Algebraic Topology, Theorem 11.5 and its proof -/
noncomputable def connecting :
    ((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj (ModuleCat.of R R)).obj X ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(A ∩ B)) :=
  (smallHomologyIso R ![A, B] (SmallChains.iUnion_interior_pair A B h) (n + 1)).inv ≫
    (SmallChains.shortExact A B R : (chainSequence R A B).ShortExact).δ (n + 1) n rfl

/-- The connecting homomorphism `H̃ₙ₊₁(X; R) → H̃ₙ(A ∩ B; R)` of the Mayer–Vietoris sequence of
reduced homology, for two subsets `A` and `B` whose interiors cover the space `X`.  It comes from
the short exact sequence of augmented chain complexes: a class of `X` is represented by a cycle
`x + y` with a chain `x` in `A` and a chain `y` in `B`, and it goes to the class of `∂x`.

See more: Miller, Lectures on Algebraic Topology, Theorem 11.5; Friedl, Algebraic Topology I–VI, Lemma
46.6 -/
noncomputable def reducedConnecting :
    (ReducedHomology.functor R (n + 1)).obj X ⟶
      (ReducedHomology.functor R n).obj (TopCat.of ↥(A ∩ B)) :=
  ((SmallChains.augmentedHomotopyEquiv R A B h).toHomologyIso (n + 2)).inv ≫
    (SmallChains.augmentedShortComplex_shortExact R A B).δ (n + 2) (n + 1) rfl

end Published2.MayerVietoris
