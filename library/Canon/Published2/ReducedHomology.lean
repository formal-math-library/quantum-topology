import Canon.Lemmas.Links2.AugmentedComplex
import Canon.Lemmas.SingularHomology.Reduced

/-!
# Reduced singular homology as a functor

The library defines the reduced singular homology `TopCat.reducedSingularHomology R X n` of a space
as the homology of its augmented singular chain complex `⋯ → C₁(X; R) → C₀(X; R) → R`.  This file
makes both depend functorially on the space and compares reduced with ordinary singular homology.

## Main definitions

* `Published2.ReducedHomology.augmentedChains R`: the augmented singular chain complex, as a
  functor.
* `Published2.ReducedHomology.functor R n`: the reduced singular homology in degree `n`, as a
  functor.
* `Published2.ReducedHomology.isoOfHomotopyEquiv R e n`: the isomorphism that a homotopy equivalence
  induces.
* `Published2.ReducedHomology.toHomology R n`: the natural map from reduced to ordinary singular
  homology.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace Published2.ReducedHomology

variable (R : Type u) [CommRing R]

/-- The augmented singular chain complex `⋯ → C₁(X; R) → C₀(X; R) → R` as a functor of the space
`X`.  The chain map of a continuous map `f : X → Y` sends a singular simplex `σ` of `X` to `f ∘ σ`,
and it is the identity on the last term `R`.

See more: standard; entries p.2392
Convention: the coefficients are a commutative ring R, which is the ring of integers in the source, and the spaces lie in its universe; the term R has index 0 and the chains of degree n have index n + 1; the empty space is allowed. -/
noncomputable def augmentedChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj := TopCat.augmentedSingularChainComplex R
  map := TopCat.augmentedSingularChainMap
  map_id := TopCat.augmentedSingularChainMap_id
  map_comp := TopCat.augmentedSingularChainMap_comp

/-- The reduced singular homology `H̃ₙ(X; R)`, for a natural number `n`, as a functor of the space
`X`: a continuous map `f : X → Y` goes to the induced homomorphism `H̃ₙ(X; R) → H̃ₙ(Y; R)`.

See more: standard; entries p.2392
Convention: the coefficients are a commutative ring R, which is the ring of integers in the source, and the spaces lie in its universe; the empty space is allowed. -/
noncomputable def functor (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} R :=
  augmentedChains R ⋙ HomologicalComplex.homologyFunctor _ _ (n + 1)

/-- Homotopic maps induce the same homomorphism of reduced singular homology. -/
theorem functor_map_eq_of_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : f.hom.Homotopic g.hom)
    (n : ℕ) : (functor R n).map f = (functor R n).map g := by
  let C := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  have h (k : X ⟶ Y) :
      (C.map k).f 0 ≫ TopCat.singularAugmentation R Y = TopCat.singularAugmentation R X :=
    ((TopCat.augmentedSingularChainMap (R := R) k).comm 1 0).trans (Category.comp_id _)
  exact (AugmentedComplex.homotopy (K := C.obj X) (L := C.obj Y) _ _ (h f) (h g)
    (TopCat.Homotopy.singularChainComplexFunctorObjMap H.some _)).homologyMap_eq (n + 1)

/-- The isomorphism `H̃ₙ(X; R) ≅ H̃ₙ(Y; R)` that a homotopy equivalence from `X` to `Y` induces: the
map `f : X → Y` of the homotopy equivalence induces the isomorphism, and its homotopy inverse
`Y → X` induces the inverse isomorphism.

See more: Friedl, Algebraic Topology I–VI, Lemma 43.1 (6) with Corollary 42.8 (1); Ranicki, Algebraic
and Geometric Surgery -/
noncomputable def isoOfHomotopyEquiv {X Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y)
    (n : ℕ) : (functor R n).obj X ≅ (functor R n).obj Y where
  hom := (functor R n).map (TopCat.ofHom e.toFun)
  inv := (functor R n).map (TopCat.ofHom e.invFun)
  hom_inv_id := ((functor R n).map_comp _ _).symm.trans
    ((functor_map_eq_of_homotopic R (g := 𝟙 X) e.left_inv n).trans ((functor R n).map_id X))
  inv_hom_id := ((functor R n).map_comp _ _).symm.trans
    ((functor_map_eq_of_homotopic R (g := 𝟙 Y) e.right_inv n).trans ((functor R n).map_id Y))

/-- The natural homomorphism `H̃ₙ(X; R) → Hₙ(X; R)` from reduced to ordinary singular homology.  A
reduced cycle is a cycle, and the class of a reduced cycle goes to the class of the same cycle.

See more: Friedl, Algebraic Topology I–VI, Lemma 43.1 (3); Friedman, Singular intersection homology,
Definition 4.3.18 -/
noncomputable def toHomology (n : ℕ) :
    functor R n ⟶ (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) where
  app X := AugmentedComplex.homologyTo
    (K := ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj X) _ n
  naturality _ _ f := AugmentedComplex.homologyMap_map_homologyTo _ _
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f)
    (((TopCat.augmentedSingularChainMap f).comm 1 0).trans (Category.comp_id _)) n

end Published2.ReducedHomology
