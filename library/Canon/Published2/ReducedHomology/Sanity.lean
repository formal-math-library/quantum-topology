import Canon.Lemmas.Links2.CycleClass
import Canon.Published2.ReducedHomology
import Canon.Lemmas.SingularHomology.ReducedValues

/-!
# Tests for reduced singular homology as a functor

The functor is compared with the library's reduced homology and evaluated on spheres, on constant
maps and on the exchange of the two points of a discrete space.  The map to ordinary homology is
an isomorphism in positive degrees, and in degree zero its image consists of the classes whose
coefficients have sum zero.
-/

namespace Published2.ReducedHomology

universe u

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite

variable (R : Type u) [CommRing R]

section Chains

variable {X Y : TopCat.{u}}

/-- The value of the functor is the augmented singular chain complex. -/
theorem augmentedChains_obj :
    (augmentedChains R).obj X = TopCat.augmentedSingularChainComplex R X :=
  rfl

/-- On the last term the chain map of a continuous map is the identity. -/
theorem augmentedChains_map_f_zero (f : X ⟶ Y) :
    ((augmentedChains R).map f).f 0 = 𝟙 (ModuleCat.of R R) :=
  rfl

/-- On the chains of degree `n` the chain map of `f` sends a singular simplex `σ` to `f ∘ σ`. -/
theorem ι_augmentedChains_map_f_succ (f : X ⟶ Y) (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ ≫
        ((augmentedChains R).map f).f (n + 1) =
      (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSetObjEquiv Y (op ⦋n⦌)).symm
        (f.hom.comp (TopCat.toSSetObjEquiv X (op ⦋n⦌) σ))) :=
  SSet.ι_chainComplexMap_f _ _ _ _ _

/-- The last differential sends every point to `1`. -/
theorem ι_augmentedChains_d (x : X) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSetObj₀Equiv.symm x) ≫
        ((augmentedChains R).obj X).d 1 0 = 𝟙 (ModuleCat.of R R) :=
  TopCat.ιChainComplex_singularAugmentation R X _

end Chains

section Functor

variable {X Y : TopCat.{u}} (n : ℕ)

/-- The value of the functor is the reduced singular homology. -/
theorem functor_obj : (functor R n).obj X = TopCat.reducedSingularHomology R X n := rfl

/-- A constant map induces zero. -/
theorem functor_map_const (y : Y) :
    (functor R n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  have h : IsZero ((functor R n).obj (TopCat.of PUnit.{u + 1})) :=
    ModuleCat.isZero_iff_subsingleton.2
      (TopCat.subsingleton_reducedSingularHomology_of_unique R PUnit.{u + 1} n)
  have e : TopCat.ofHom (ContinuousMap.const X y) =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit.{u + 1}) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} y) := rfl
  rw [e, Functor.map_comp, h.eq_of_tgt ((functor R n).map _) 0, zero_comp]

/-- The discrete space with two points. -/
abbrev twoPoints : TopCat.{u} := TopCat.of (ULift.{u} Bool)

/-- The exchange of the two points of a discrete space. -/
def swap : twoPoints.{u} ⟶ twoPoints.{u} :=
  TopCat.ofHom ⟨fun x => ⟨!x.down⟩, continuous_of_discreteTopology⟩

/-- A point of the discrete space with two points, as a `0`-chain. -/
noncomputable def point (b : Bool) :
    ((augmentedChains R).obj twoPoints).X 0 ⟶ ((augmentedChains R).obj twoPoints).X 1 :=
  (TopCat.toSSet.obj twoPoints).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (ULift.up b))

/-- For a `0`-chain `c` of the discrete space with two points, the sum of `c` and of its image under
the exchange of the points is a multiple of the sum of the two points. -/
theorem swap_f_one_add_id : ((augmentedChains R).map swap).f 1 + 𝟙 _ =
    ((augmentedChains R).obj twoPoints).d 1 0 ≫ (point R true + point R false) := by
  have h (b : Bool) : point R b ≫ ((augmentedChains R).map swap).f 1 = point R (!b) :=
    ι_augmentedChains_map_f_succ R _ _ _
  have hd (b : Bool) : point R b ≫ ((augmentedChains R).obj twoPoints).d 1 0 = 𝟙 _ :=
    ι_augmentedChains_d R _
  refine SSet.chainComplex_hom_ext fun x => ?_
  obtain ⟨⟨b⟩, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x
  change point R b ≫ _ = point R b ≫ _
  rw [Preadditive.comp_add, h, reassoc_of% hd, Category.comp_id]
  cases b
  · rfl
  · exact add_comm _ _

/-- The exchange of the two points of a discrete space acts by `-1` on reduced homology. -/
theorem functor_map_swap : (functor R 0).map swap = -𝟙 _ := by
  let K := (augmentedChains R).obj twoPoints
  let φ : K ⟶ K := (augmentedChains R).map swap
  have h : HomologicalComplex.cyclesMap φ 1 = -𝟙 (K.cycles 1) := by
    rw [← cancel_mono (K.iCycles 1), HomologicalComplex.cyclesMap_i,
      eq_sub_of_add_eq (swap_f_one_add_id R), Preadditive.comp_sub,
      K.iCycles_d_assoc, zero_comp, zero_sub, Category.comp_id, Preadditive.neg_comp,
      Category.id_comp]
  change HomologicalComplex.homologyMap φ 1 = -𝟙 (K.homology 1)
  rw [← cancel_epi (K.homologyπ 1), HomologicalComplex.homologyπ_naturality, h,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id]

/-- The reduced homology of a contractible space vanishes. -/
theorem isZero_functor_obj_of_contractibleSpace [ContractibleSpace X] :
    IsZero ((functor R n).obj X) :=
  IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.2
      (TopCat.subsingleton_reducedSingularHomology_of_unique R PUnit.{u + 1} n))
    (isoOfHomotopyEquiv R (Y := TopCat.of PUnit.{u + 1})
      (ContractibleSpace.hequiv X PUnit.{u + 1}).some n)

/-- The isomorphism of a composite of homotopy equivalences is the composite of the
isomorphisms. -/
theorem isoOfHomotopyEquiv_trans {Z : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y)
    (e' : ContinuousMap.HomotopyEquiv Y Z) :
    isoOfHomotopyEquiv R (e.trans e') n = isoOfHomotopyEquiv R e n ≪≫ isoOfHomotopyEquiv R e' n :=
  Iso.ext ((functor R n).map_comp (TopCat.ofHom e.toFun) (TopCat.ofHom e'.toFun))

/-- The homotopy inverse induces the inverse isomorphism. -/
theorem isoOfHomotopyEquiv_symm (e : ContinuousMap.HomotopyEquiv X Y) :
    isoOfHomotopyEquiv R e.symm n = (isoOfHomotopyEquiv R e n).symm :=
  Iso.ext rfl

/-- The isomorphism of a homotopy equivalence is compatible with the map to ordinary homology. -/
theorem isoOfHomotopyEquiv_hom_toHomology (e : ContinuousMap.HomotopyEquiv X Y) :
    (isoOfHomotopyEquiv R e n).hom ≫ (toHomology R n).app Y = (toHomology R n).app X ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.toFun) :=
  (toHomology R n).naturality _

end Functor

section Sphere

variable (A : Type) [CommRing A]

/-- The reduced homology of the `d`-sphere in degree `d` is the ring of coefficients. -/
theorem nonempty_functor_obj_sphere (d : ℕ) : Nonempty ((functor A d).obj
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ≃ₗ[A] A) :=
  TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv A d

/-- The reduced homology of the `d`-sphere vanishes in the degrees other than `d`. -/
theorem subsingleton_functor_obj_sphere {k d : ℕ} (h : k ≠ d) : Subsingleton ((functor A k).obj
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
  TopCat.subsingleton_reducedSingularHomology_sphere A h

end Sphere

section ToHomology

variable (X : TopCat.{u}) (n : ℕ)

/-- The singular chain complex of a space. -/
noncomputable abbrev chains : ChainComplex (ModuleCat.{u} R) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)

/-- The class of a reduced cycle `x` goes to the class of `x`. -/
theorem toHomology_cycleClass (x : ((augmentedChains R).obj X).X (n + 1))
    (hx : IsCycle R ((augmentedChains R).obj X) (n + 1) x) :
    ((toHomology R n).app X).hom (cycleClass R ((augmentedChains R).obj X) (n + 1) x) =
      cycleClass R ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)) n x :=
  AugmentedComplex.homologyTo_cycleClass R _ n x hx

/-- In positive degrees reduced and ordinary singular homology agree. -/
theorem isIso_toHomology_app_succ : IsIso ((toHomology R (n + 1)).app X) :=
  AugmentedComplex.isIso_homologyTo_succ _ n

/-- The map from reduced to ordinary singular homology is injective. -/
theorem injective_toHomology_app : Function.Injective ((toHomology R n).app X).hom :=
  (ModuleCat.mono_iff_injective _).1 (AugmentedComplex.mono_homologyTo _ n)

/-- The augmentation of ordinary homology in degree zero sends the class of a chain to the sum of
its coefficients. -/
theorem singularHomology₀ε_cycleClass (x : (chains R X).X 0) :
    (X.singularHomology₀ε (ModuleCat.of R R)).hom (cycleClass R (chains R X) 0 x) =
      (TopCat.singularAugmentation R X).hom x := by
  let l : (chains R X).X 0 ⟶ (chains R X).cycles 0 :=
    (chains R X).liftCycles (𝟙 _) 0 (by simp) (by simp)
  let ε : (chains R X).homology 0 ⟶ ModuleCat.of R R := X.singularHomology₀ε (ModuleCat.of R R)
  have hl : l ≫ (chains R X).homologyπ 0 ≫ ε = TopCat.singularAugmentation R X := by
    refine SSet.chainComplex_hom_ext fun σ => ?_
    have e : (TopCat.toSSet.obj X).ιChainComplex σ ≫ l =
        (chains R X).liftCycles ((TopCat.toSSet.obj X).ιChainComplex σ) 0 (by simp) (by simp) := by
      rw [← cancel_mono ((chains R X).iCycles 0), Category.assoc, HomologicalComplex.liftCycles_i,
        HomologicalComplex.liftCycles_i, Category.comp_id]
    rw [← Category.assoc, e]
    exact (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ σ).trans
      (TopCat.ιChainComplex_singularAugmentation R X σ).symm
  have hx : ((chains R X).iCycles 0).hom (l.hom x) = x :=
    congrArg (fun f => f.hom x) ((chains R X).liftCycles_i (𝟙 _) 0 _ _)
  have h := AugmentedComplex.homologyπ_apply R 0 (l.hom x)
  rw [hx] at h
  rw [← h, ← hl]
  rfl

/-- In degree zero the reduced homology consists of the classes whose coefficients have sum
zero. -/
theorem exact_toHomology_zero :
    Function.Exact ((toHomology R 0).app X).hom (X.singularHomology₀ε (ModuleCat.of R R)).hom := by
  have h (x : ((augmentedChains R).obj X).X 1) : IsCycle R ((augmentedChains R).obj X) 1 x ↔
      (TopCat.singularAugmentation R X).hom x = 0 := isCycle_succ_iff R 0 x
  intro z
  constructor
  · obtain ⟨x, -, rfl⟩ := exists_cycleClass R 0 (K := chains R X) z
    intro hz
    exact ⟨cycleClass R ((augmentedChains R).obj X) 1 x, toHomology_cycleClass R X 0 x
      ((h x).2 ((singularHomology₀ε_cycleClass R X x).symm.trans hz))⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass R 1 w
    rw [toHomology_cycleClass R X 0 x hx]
    exact (singularHomology₀ε_cycleClass R X x).trans ((h x).1 hx)

end ToHomology

end Published2.ReducedHomology
