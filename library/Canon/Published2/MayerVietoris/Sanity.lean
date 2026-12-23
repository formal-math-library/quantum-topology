import Canon.Lemmas.Links2.CycleClass
import Canon.Lemmas.Links2.SquareSequence
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Published2.MayerVietoris

/-!
# Tests for the Mayer–Vietoris sequence

The sequences of singular homology and of reduced singular homology are exact, the connecting
homomorphisms are computed on cycles, and the reduced one is an isomorphism for the cover of a
sphere by the complements of two opposite points.
-/

namespace Published2.MayerVietoris

universe u v w

open CategoryTheory Limits Set SingularHomology AlgebraicTopology

section Functor

variable {R : Type v} [Ring R] (H : TopCat.{u} ⥤ ModuleCat.{w} R) {X : TopCat.{u}} (A B : Set X)

/-- The two maps of the sequence compose to zero. -/
theorem sum_difference (x : H.obj (TopCat.of ↥(A ∩ B))) : sum H A B (difference H A B x) = 0 := by
  have h : H.map (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)) ≫ H.map (subspaceι A) =
      H.map (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B)) ≫ H.map (subspaceι B) := by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  have h' := congrArg (fun f => f.hom x) h
  change (H.map (subspaceι A)).hom ((H.map (subspaceInclusion _)).hom x) +
    (H.map (subspaceι B)).hom (-(H.map (subspaceInclusion _)).hom x) = 0
  rw [map_neg]
  exact add_neg_eq_zero.2 h'

/-- The first component of the difference has the same image in the space as the class itself. -/
theorem map_difference_fst (x : H.obj (TopCat.of ↥(A ∩ B))) :
    (H.map (subspaceι A)).hom (difference H A B x).1 = (H.map (subspaceι (A ∩ B))).hom x := by
  have h : H.map (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)) ≫ H.map (subspaceι A) =
      H.map (subspaceι (A ∩ B)) := (H.map_comp _ _).symm
  exact congrArg (fun f => f.hom x) h

/-- The sum map sends a class of the second subset to its image in the space. -/
theorem sum_inr (y : H.obj (TopCat.of B)) : sum H A B (0, y) = (H.map (subspaceι B)).hom y := by
  simp [sum]

end Functor

variable (R : Type u) [CommRing R] {X : TopCat.{u}} (A B : Set X)
  (h : interior A ∪ interior B = univ) (n : ℕ)

section Ordinary

/-- The short sequence of chain complexes is exact. -/
theorem chainSequence_shortExact : (chainSequence R A B).ShortExact := SmallChains.shortExact A B R

/-- Singular homology with coefficients in `R`. -/
noncomputable abbrev homology (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} R :=
  (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)

/-- The isomorphism from the homology of the small chains is induced by their inclusion. -/
theorem smallHomologyIso_hom {ι : Type*} (U : ι → Set X) (hU : ⋃ j, interior (U j) = univ) :
    (smallHomologyIso R U hU n).hom =
      HomologicalComplex.homologyMap (TopCat.smallChainComplexι R X U) n :=
  rfl

/-- The isomorphism from the homology of the chains that are sums of a chain in `A` and a chain in
`B`. -/
noncomputable abbrev pairIso :=
  smallHomologyIso R ![A, B] (SmallChains.iUnion_interior_pair A B h) n

/-- The sum map factors through the homology of the sums of a chain in `A` and a chain in `B`. -/
theorem sum_homology : sum (homology R n) A B = (pairIso R A B h n).hom.hom ∘ₗ SplitSquare.ofProd
    (TopCat.smallChainComplexPairInl R X A B) (TopCat.smallChainComplexPairInr R X A B) n := by
  have h₁ : HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map (subspaceι A)) n =
      HomologicalComplex.homologyMap (TopCat.smallChainComplexPairInl R X A B) n ≫
        HomologicalComplex.homologyMap (TopCat.smallChainComplexι R X ![A, B]) n := by
    rw [← HomologicalComplex.homologyMap_comp, SmallChains.inl_comp_ι]
    rfl
  have h₂ : HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map (subspaceι B)) n =
      HomologicalComplex.homologyMap (TopCat.smallChainComplexPairInr R X A B) n ≫
        HomologicalComplex.homologyMap (TopCat.smallChainComplexι R X ![A, B]) n := by
    rw [← HomologicalComplex.homologyMap_comp, SmallChains.inr_comp_ι]
    rfl
  rw [smallHomologyIso_hom, SplitSquare.ofProd, LinearMap.comp_coprod]
  have k (C : Set X) : ((homology R n).map (subspaceι C)).hom = (HomologicalComplex.homologyMap
      ((TopCat.singularChainComplex R).map (subspaceι C)) n).hom := rfl
  rw [sum, k, k, h₁, h₂]
  rfl

/-- The Mayer–Vietoris sequence is exact at the homology of the intersection. -/
theorem exact_connecting_difference :
    Function.Exact (connecting R A B h n).hom (difference (homology R n) A B) :=
  SplitSquare.exact_δ_toProd (SmallChains.shortExact A B R) n (pairIso R A B h (n + 1))

include h in
/-- The Mayer–Vietoris sequence is exact at the homology of the two subsets. -/
theorem exact_difference_sum :
    Function.Exact (difference (homology R n) A B) (sum (homology R n) A B) :=
  sum_homology R A B h n ▸
    SplitSquare.exact_toProd_ofProd (SmallChains.shortExact A B R) n (pairIso R A B h n)

/-- The Mayer–Vietoris sequence is exact at the homology of the space. -/
theorem exact_sum_connecting :
    Function.Exact (sum (homology R (n + 1)) A B) (connecting R A B h n).hom :=
  sum_homology R A B h (n + 1) ▸
    SplitSquare.exact_ofProd_δ (SmallChains.shortExact A B R) n (pairIso R A B h (n + 1))

/-- The connecting homomorphism on cycles: for chains `x` of `A` and `y` of `B` and a chain `z` of
`A ∩ B` with `z = ∂x` in `A` and `z = -∂y` in `B`, the class of the cycle `x + y` goes to that of
`z`. -/
theorem connecting_cycleClass (x : ((TopCat.singularChainComplex R).obj (TopCat.of A)).X (n + 1))
    (y : ((TopCat.singularChainComplex R).obj (TopCat.of B)).X (n + 1))
    (z : ((TopCat.singularChainComplex R).obj (TopCat.of ↥(A ∩ B))).X n)
    (hx : (((TopCat.singularChainComplex R).map (subspaceInclusion inter_subset_left)).f n).hom z =
      (((TopCat.singularChainComplex R).obj (TopCat.of A)).d (n + 1) n).hom x)
    (hy : (((TopCat.singularChainComplex R).map (subspaceInclusion inter_subset_right)).f n).hom z =
      -(((TopCat.singularChainComplex R).obj (TopCat.of B)).d (n + 1) n).hom y) :
    (connecting R A B h n).hom (cycleClass R ((TopCat.singularChainComplex R).obj X) (n + 1)
        ((((TopCat.singularChainComplex R).map (subspaceι A)).f (n + 1)).hom x +
          (((TopCat.singularChainComplex R).map (subspaceι B)).f (n + 1)).hom y)) =
      cycleClass R ((TopCat.singularChainComplex R).obj (TopCat.of ↥(A ∩ B))) n z := by
  have e := SplitSquare.inv_δ_cycleClass (SmallChains.shortExact A B R) n
    (TopCat.smallChainComplexι R X ![A, B]) (pairIso R A B h (n + 1))
    (smallHomologyIso_hom R (n + 1) _ _) x y z hx hy
  rw [SmallChains.inl_comp_ι, SmallChains.inr_comp_ι] at e
  exact e

end Ordinary

section Reduced

open ReducedHomology

/-- The isomorphism between the homology of the augmented complexes of the sums of a chain in `A`
and a chain in `B` and of all chains. -/
noncomputable abbrev augmentedIso :
    (SmallChains.augmented R A B).homology (n + 1) ≅ (functor R n).obj X :=
  (SmallChains.augmentedHomotopyEquiv R A B h).toHomologyIso (n + 1)

/-- The sum map of reduced homology factors through the homology of the augmented complex of the
sums of a chain in `A` and a chain in `B`. -/
theorem sum_functor : sum (functor R n) A B = (augmentedIso R A B h n).hom.hom ∘ₗ
    SplitSquare.ofProd (SmallChains.augmentedInl R A B) (SmallChains.augmentedInr R A B) (n + 1) := by
  have h₁ : HomologicalComplex.homologyMap (TopCat.augmentedSingularChainMap (subspaceι A)) (n + 1) =
      HomologicalComplex.homologyMap (SmallChains.augmentedInl R A B) (n + 1) ≫
        HomologicalComplex.homologyMap (SmallChains.augmentedHomotopyEquiv R A B h).hom (n + 1) := by
    rw [← HomologicalComplex.homologyMap_comp, SmallChains.augmentedInl_comp]
  have h₂ : HomologicalComplex.homologyMap (TopCat.augmentedSingularChainMap (subspaceι B)) (n + 1) =
      HomologicalComplex.homologyMap (SmallChains.augmentedInr R A B) (n + 1) ≫
        HomologicalComplex.homologyMap (SmallChains.augmentedHomotopyEquiv R A B h).hom (n + 1) := by
    rw [← HomologicalComplex.homologyMap_comp, SmallChains.augmentedInr_comp]
  have k (C : Set X) : ((functor R n).map (subspaceι C)).hom = (HomologicalComplex.homologyMap
      (TopCat.augmentedSingularChainMap (subspaceι C)) (n + 1)).hom := rfl
  rw [sum, k, k, h₁, h₂, SplitSquare.ofProd, LinearMap.comp_coprod]
  rfl

/-- The reduced Mayer–Vietoris sequence is exact at the homology of the intersection. -/
theorem exact_reducedConnecting_difference :
    Function.Exact (reducedConnecting R A B h n).hom (difference (functor R n) A B) :=
  SplitSquare.exact_δ_toProd (SmallChains.augmentedShortComplex_shortExact R A B) (n + 1)
    (augmentedIso R A B h (n + 1))

include h in
/-- The reduced Mayer–Vietoris sequence is exact at the homology of the two subsets. -/
theorem exact_difference_sum_functor :
    Function.Exact (difference (functor R n) A B) (sum (functor R n) A B) :=
  sum_functor R A B h n ▸ SplitSquare.exact_toProd_ofProd
    (SmallChains.augmentedShortComplex_shortExact R A B) (n + 1) (augmentedIso R A B h n)

/-- The reduced Mayer–Vietoris sequence is exact at the homology of the space. -/
theorem exact_sum_reducedConnecting :
    Function.Exact (sum (functor R (n + 1)) A B) (reducedConnecting R A B h n).hom :=
  sum_functor R A B h (n + 1) ▸ SplitSquare.exact_ofProd_δ
    (SmallChains.augmentedShortComplex_shortExact R A B) (n + 1) (augmentedIso R A B h (n + 1))

/-- The reduced connecting homomorphism on cycles: for chains `x` of `A` and `y` of `B` and a
reduced cycle `z` of `A ∩ B` with `z = ∂x` in `A` and `z = -∂y` in `B`, the class of the cycle
`x + y` goes to that of `z`. -/
theorem reducedConnecting_cycleClass (x : ((augmentedChains R).obj (TopCat.of A)).X (n + 2))
    (y : ((augmentedChains R).obj (TopCat.of B)).X (n + 2))
    (z : ((augmentedChains R).obj (TopCat.of ↥(A ∩ B))).X (n + 1))
    (hx : (((augmentedChains R).map (subspaceInclusion inter_subset_left)).f (n + 1)).hom z =
      (((augmentedChains R).obj (TopCat.of A)).d (n + 2) (n + 1)).hom x)
    (hy : (((augmentedChains R).map (subspaceInclusion inter_subset_right)).f (n + 1)).hom z =
      -(((augmentedChains R).obj (TopCat.of B)).d (n + 2) (n + 1)).hom y) :
    (reducedConnecting R A B h n).hom (cycleClass R ((augmentedChains R).obj X) (n + 2)
        ((((augmentedChains R).map (subspaceι A)).f (n + 2)).hom x +
          (((augmentedChains R).map (subspaceι B)).f (n + 2)).hom y)) =
      cycleClass R ((augmentedChains R).obj (TopCat.of ↥(A ∩ B))) (n + 1) z := by
  have e := SplitSquare.inv_δ_cycleClass (SmallChains.augmentedShortComplex_shortExact R A B) (n + 1)
    (SmallChains.augmentedHomotopyEquiv R A B h).hom (augmentedIso R A B h (n + 1)) rfl x y z hx hy
  rw [SmallChains.augmentedInl_comp, SmallChains.augmentedInr_comp] at e
  exact e

/-- The map from reduced to ordinary homology respects the connecting homomorphisms. -/
theorem toHomology_reducedConnecting (t : (functor R (n + 1)).obj X) :
    ((toHomology R n).app (TopCat.of ↥(A ∩ B))).hom ((reducedConnecting R A B h n).hom t) =
      (connecting R A B h n).hom (((toHomology R (n + 1)).app X).hom t) := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, ht⟩ := SplitSquare.exists_cycleClass_add
    (SmallChains.augmentedShortComplex_shortExact R A B) (n + 1)
    (SmallChains.augmentedHomotopyEquiv R A B h).hom (augmentedIso R A B h (n + 1)) rfl t
  rw [SmallChains.augmentedInl_comp, SmallChains.augmentedInr_comp] at hxy ht
  have h₁ := (congrArg (reducedConnecting R A B h n).hom ht).symm.trans
    (reducedConnecting_cycleClass R A B h n x y z hx hy)
  have h₂ := AugmentedComplex.homologyTo_cycleClass R _ n z hz
  have h₃ := (congrArg ((toHomology R (n + 1)).app X).hom ht).symm.trans
    (AugmentedComplex.homologyTo_cycleClass R _ (n + 1) _ hxy)
  have h₄ := connecting_cycleClass R A B h n x y z hx hy
  exact (congrArg _ h₁).trans (h₂.trans (h₄.symm.trans (congrArg _ h₃.symm)))

/-- If the reduced homology of `A` and of `B` vanishes in the two degrees, the reduced connecting
homomorphism is an isomorphism. -/
theorem bijective_reducedConnecting
    (h₁ : Subsingleton ((functor R n).obj (TopCat.of A) × (functor R n).obj (TopCat.of B)))
    (h₂ : Subsingleton
      ((functor R (n + 1)).obj (TopCat.of A) × (functor R (n + 1)).obj (TopCat.of B))) :
    Function.Bijective (reducedConnecting R A B h n).hom := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨p, rfl⟩ := (exact_sum_reducedConnecting R A B h n z).1 hz
    rw [Subsingleton.elim p 0, map_zero]
  · exact fun z => (exact_reducedConnecting_difference R A B h n z).1 (Subsingleton.elim _ _)

/-- For the cover of the sphere of dimension `d + 1` by the complements of two opposite points the
reduced connecting homomorphism is an isomorphism in every degree. -/
theorem bijective_reducedConnecting_sphere (S : Type) [CommRing S] (d : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1) :
    Function.Bijective (reducedConnecting S (X := TopCat.of
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)) {v}ᶜ {-v}ᶜ
        (Metric.interior_compl_singleton_union_interior_compl_neg_sphere v) n).hom := by
  have h (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1) (k : ℕ) :
      Subsingleton ((functor S k).obj (TopCat.of ↥({w}ᶜ : Set (Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)))) :=
    have := Metric.contractibleSpace_sphere_compl_singleton w
    TopCat.subsingleton_reducedSingularHomology_of_contractibleSpace S _ k
  have := h v
  have := h (-v)
  exact bijective_reducedConnecting S _ _ _ n inferInstance inferInstance

end Reduced

end Published2.MayerVietoris
