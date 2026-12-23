import Canon.Lemmas.HigherCat.HoPullbackGraph
import Canon.StandardForms.AnySize.StructuredSingularities
import Canon.StandardForms.AnySize.StructuredSingularities.Proofs.Theories

/-!
# Functors as pairs of a restriction and an equivariant family, from small targets

Values along an invariant pairing are natural in the target, and with values in a lifted target
they are the lifted values.  The arrows of a pair form a contractible choice once the equivariant
family of theories with free boundary is given.  So for a singularity datum the map that sends a
functor to its pair is a weak equivalence for every symmetric monoidal complete target of any
universe as soon as the map to its restriction and its family of theories is one for the small ones.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_liftedEvalStructuredPairs_of_small`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse CobordismSingularities

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

section Values

variable {G : SSet.{0}} [GrpObj G] {F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {S : SSet.{0}} [ModObj G S]
  {ι : ∀ x, (F.obj x).X ⊗ S ⟶ (A.obj x.1).obj x.2}
  (hι : ∀ (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y),
    (F.map f).hom ▷ S ≫ ι y = ι x ≫ (Functor.uncurry.obj A).map f)
  (hinv : ∀ (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
    (g : G.obj c) (m : (F.obj x).X.obj c) (s : S.obj c),
    (ι x).app c (smulApp G (F.obj x).X g m, smulApp G S g s) = (ι x).app c (m, s))

/-- The values along an invariant pairing, natural in the target. -/
def liftedValuesNat :
    functorsFrom.{w} A ⟶ equivariantInto (liftSSet.{w} S) (liftedTheoriesFrom.{w} F) where
  app C := liftedValues ι hι hinv C
  naturality C D i :=
    comp_curry_eq_curry_comp_equivariantPostcomp (G := liftSSet.{w} G) (S := liftSSet.{w} S)
      (Z := ((liftedTheoriesFrom.{w} F).obj D).X) (Z' := ((liftedTheoriesFrom.{w} F).obj C).X)
      ((functorsFrom.{w} A).map i) ((liftedTheoriesFrom.{w} F).map i).hom _ _ _ _
      fun c z p => coherentNat_pair_postcomp _ _ (Functor.uncurry.map i) c z p

attribute [local instance] valuesModObj isModHom_values theoriesModObj

/-- The values with a lifted target are the lifted values. -/
theorem liftedValues_liftGamma (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (coherentLift (sourceLiftIso.{w} A (op (zeroIndex n))) Z).hom ≫
        liftedValues ι hι hinv (liftGamma.{w} Z) =
      SSet.uliftFunctor.{w, 0}.map (equivariantValues (P := F ⋙ Mod.forget _) ι hι hinv Z) ≫
        (equivariantLift S (theoriesLift F Z) (carriesAction_theoriesLift F Z)).hom :=
  equivariantLift_curry _ _ _ _ _ fun _ _ _ => rfl

end Values

variable {k : ℕ} (X : StructuredSingularityDatum n (k + 1))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The inclusion of the suspended framed bordisms into those with free boundary. -/
abbrev suspensionInclusion : framedSuspension k (n - (k + 1)) X.length_eq ⟶
    boundarySuspension k (n - (k + 1)) X.length_eq :=
  cubeProductModMap (orthogonalSing (n - (k + 1))) k X.length_eq
    (Functor.uncurry.map (halfIntervalEndModInclusion (n - (k + 1))))

/-- A free action of a small group stays free when lifted. -/
theorem smulApp_liftSSet_injective_of_free {G S : SSet.{0}} [GrpObj G] [ModObj G S]
    (h : ∀ (c : SimplexCategoryᵒᵖ) (p : S.obj c),
      Function.Injective fun g : G.obj c => smulApp G S g p)
    (c : SimplexCategoryᵒᵖ) (p : (liftSSet.{w} S).obj c) :
    Function.Injective fun g : (liftSSet.{w} G).obj c =>
      smulApp (liftSSet.{w} G) (liftSSet.{w} S) g p := fun _ _ e =>
  ULift.ext _ _ (h c (ULift.down p) (congrArg ULift.down e))

variable (C) in
/-- The functor and the theories of the pair of a functor. -/
theorem liftedEvalStructuredPairs_comp_forgetGraph :
    liftedEvalStructuredPairs X C ≫ forgetGraph (liftedLinkValues X C) _ _ =
      hoPullback.lift (liftedEvalStructuredPairs_condition X C) :=
  lift_forgetGraph _ _

/-- **Restriction and the equivariant family, from small targets.** -/
theorem isWeakEquivalence_liftedEvalStructuredPairs_of_small
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : X.smoothFrames.obj c), Function.Injective
      fun g : (orthogonalSing (n - (k + 1))).obj c => smulApp _ X.smoothFrames g p)
    (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → IsWeakEquivalence (X.evalPairs Z)) :
    IsWeakEquivalence (liftedEvalStructuredPairs X C) := by
  have hS : ∀ m, Small.{0} ((liftSSet.{w} X.smoothFrames).obj m) := fun m =>
    inferInstanceAs (Small.{0} (ULift.{w} (X.smoothFrames.obj m)))
  have hfree' := smulApp_liftSSet_injective_of_free.{w} hfree
  refine .of_comp_right (isWeakEquivalence_forgetGraph _ _ _)
    (Eq.mpr (congrArg IsWeakEquivalence (liftedEvalStructuredPairs_comp_forgetGraph X C)) ?_)
  refine HasSmallSupport.isWeakEquivalence_hoPullback_lift (a := functorsFromPrecomp X.inclusion)
    (b := liftedValuesNat (F := boundarySuspension k (n - (k + 1)) X.length_eq)
      X.productBdry_natural X.productBdry_invariant)
    (f := liftedValuesNat (F := framedSuspension k (n - (k + 1)) X.length_eq)
      X.product_natural X.product_invariant)
    (g := equivariantIntoMap (liftedTheoriesPrecomp (suspensionInclusion X)))
    (hasSmallSupport_functorsFrom X.bord) (hasSmallSupport_functorsFrom X.below.bord)
    (.equivariantInto (hasSmallSupport_liftedTheoriesFrom _) hS)
    (.equivariantInto (hasSmallSupport_liftedTheoriesFrom _) hS)
    (.coherentFrom _) (.coherentFrom _)
    (.equivariantInto (keepsKan_liftedTheoriesFrom _) hfree')
    (.equivariantInto (keepsKan_liftedTheoriesFrom _) hfree')
    (liftedEvalStructuredPairs_condition X) hC fun Z hZ hd => ?_
  exact isWeakEquivalence_hoPullback_lift_of_lift (X.evalPairs_condition Z)
    (liftedEvalStructuredPairs_condition X (liftGamma.{w} Z))
    (coherentLift (sourceLiftIso.{w} X.bord (op (zeroIndex n))) Z)
    (coherentLift (sourceLiftIso.{w} X.below.bord (op (zeroIndex n))) Z)
    (equivariantLift X.smoothFrames
      (theoriesLift (boundarySuspension k (n - (k + 1)) X.length_eq) Z)
      (carriesAction_theoriesLift _ Z))
    (equivariantLift X.smoothFrames
      (theoriesLift (framedSuspension k (n - (k + 1)) X.length_eq) Z)
      (carriesAction_theoriesLift _ Z))
    (precomp_liftGamma X.inclusion Z)
    (liftedValues_liftGamma (F := boundarySuspension k (n - (k + 1)) X.length_eq) (A := X.bord)
      (ι := X.productBdry) X.productBdry_natural X.productBdry_invariant Z)
    (liftedValues_liftGamma (F := framedSuspension k (n - (k + 1)) X.length_eq)
      (A := X.below.bord) (ι := X.product.1.app) X.product_natural X.product_invariant Z)
    (equivariantLift_postcomp _ _ (theoriesLift_precomp Z (suspensionInclusion X))) (h Z hZ hd)

end StandardForms.AnySize

end
