import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Spaces
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Constructions at lifted targets

For a small target the homotopy coherent maps out of a lifted diagram into the lifted target are
the lifted small ones, and so are products and homotopy fibre products of such spaces.  Hence the
map of a commuting square into the homotopy fibre product is a weak equivalence at the lift of a
target as soon as the small one is.

## Main definitions

* `StandardForms.AnySize.coherentLift e Z`: coherent maps into a small target, in a larger universe.
* `StandardForms.AnySize.piLift α`: a lifted product as a product of lifts.

## Main results

* `StandardForms.AnySize.coherentLift_precomp`: compatibility with restriction.
* `StandardForms.AnySize.isWeakEquivalence_hoPullback_lift_of_lift`
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse Limits

noncomputable section

namespace StandardForms.AnySize

section Coherent

variable {D : Type} [SmallCategory D]

/-- Isomorphic diagrams have isomorphic spaces of homotopy coherent maps. -/
@[simps]
def coherentNatCongr {P P' G G' : D ⥤ SSet.{u}} (e : P' ≅ P) (i : G ≅ G') :
    coherentNat P G ≅ coherentNat P' G' where
  hom := coherentNat.precomp e.hom G ≫ coherentNat.postcomp P' i.hom
  inv := coherentNat.precomp e.inv G' ≫ coherentNat.postcomp P i.inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (coherentNat.postcomp _ _), coherentNat.precomp_postcomp,
      Category.assoc, ← coherentNat.postcomp_comp, ← Category.assoc, ← coherentNat.precomp_comp,
      e.inv_hom_id, i.hom_inv_id, coherentNat.precomp_id, coherentNat.postcomp_id, Category.id_comp]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (coherentNat.postcomp _ _), coherentNat.precomp_postcomp,
      Category.assoc, ← coherentNat.postcomp_comp, ← Category.assoc, ← coherentNat.precomp_comp,
      e.hom_inv_id, i.inv_hom_id, coherentNat.precomp_id, coherentNat.postcomp_id, Category.id_comp]

/-- The lift of coherent maps to a larger universe is compatible with restriction. -/
theorem coherentNatLiftIso_precomp {P Q : D ⥤ SSet.{0}} (t : P ⟶ Q) (G : D ⥤ SSet.{0}) :
    (coherentNatLiftIso.{w} Q G).hom ≫ coherentNat.precomp (Functor.whiskerRight t _) _ =
      SSet.uliftFunctor.{w, 0}.map (coherentNat.precomp t G) ≫ (coherentNatLiftIso P G).hom :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end Coherent

variable {n : ℕ}

section Targets

variable {P Q : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {P' Q' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}

/-- Homotopy coherent maps out of a small diagram into a small target, as maps out of the lifted
diagram into the lifted target. -/
def coherentLift (e : P' ≅ P ⋙ SSet.uliftFunctor.{w, 0})
    (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SSet.uliftFunctor.{w, 0}.obj (coherentNat P (Functor.uncurry.obj Z)) ≅
      coherentNat P' (Functor.uncurry.obj (liftGamma.{w} Z)) :=
  coherentNatLiftIso _ _ ≪≫ coherentNatCongr e (uncurryLiftIso Z)

/-- The lift of coherent maps is compatible with restriction along a map of diagrams. -/
theorem coherentLift_precomp (e : P' ≅ P ⋙ SSet.uliftFunctor.{w, 0})
    (e' : Q' ≅ Q ⋙ SSet.uliftFunctor.{w, 0}) (t : P ⟶ Q) (t' : P' ⟶ Q')
    (h : t' ≫ e'.hom = e.hom ≫ Functor.whiskerRight t _)
    (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (coherentLift e' Z).hom ≫ coherentNat.precomp t' (Functor.uncurry.obj (liftGamma.{w} Z)) =
      SSet.uliftFunctor.{w, 0}.map (coherentNat.precomp t (Functor.uncurry.obj Z)) ≫
        (coherentLift e Z).hom := by
  simp only [coherentLift, Iso.trans_hom, coherentNatCongr_hom, Category.assoc]
  rw [coherentNat.precomp_postcomp, ← Category.assoc (coherentNat.precomp _ _),
    ← coherentNat.precomp_comp, h, coherentNat.precomp_comp, Category.assoc,
    ← Category.assoc, coherentNatLiftIso_precomp, Category.assoc]

end Targets

section Products

variable {J : Type} {K : J → SSet.{0}} {K' : J → SSet.{w}}

/-- Lifting to a larger universe keeps products. -/
instance preservesProduct_uliftFunctor :
    PreservesLimit (Discrete.functor K) SSet.uliftFunctor.{w, 0} :=
  inferInstanceAs (PreservesLimit (Discrete.functor K)
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{w, 0}))

/-- The lift of a product of simplicial sets as a product of lifts. -/
def piLift (α : ∀ j, SSet.uliftFunctor.{w, 0}.obj (K j) ≅ K' j) :
    SSet.uliftFunctor.{w, 0}.obj (∏ᶜ K) ≅ ∏ᶜ K' :=
  PreservesProduct.iso SSet.uliftFunctor.{w, 0} K ≪≫ Limits.Pi.mapIso α

/-- The components of the lift of a product. -/
@[reassoc]
theorem piLift_hom_π (α : ∀ j, SSet.uliftFunctor.{w, 0}.obj (K j) ≅ K' j) (j : J) :
    (piLift α).hom ≫ Pi.π K' j = SSet.uliftFunctor.{w, 0}.map (Pi.π K j) ≫ (α j).hom := by
  simp [piLift]

/-- The lift of a map into a product, given by the lifts of its components. -/
theorem hom_lift_of_lift {W : SSet.{0}} {W' : SSet.{w}} (ω : SSet.uliftFunctor.{w, 0}.obj W ≅ W')
    (α : ∀ j, SSet.uliftFunctor.{w, 0}.obj (K j) ≅ K' j) {b : ∀ j, W ⟶ K j} {b' : ∀ j, W' ⟶ K' j}
    (h : ∀ j, ω.hom ≫ b' j = SSet.uliftFunctor.{w, 0}.map (b j) ≫ (α j).hom) :
    ω.hom ≫ Pi.lift b' = SSet.uliftFunctor.{w, 0}.map (Pi.lift b) ≫ (piLift α).hom :=
  Pi.hom_ext _ _ fun j => by
    rw [Category.assoc, Category.assoc, Pi.lift_π, piLift_hom_π, h, ← Category.assoc,
      ← Functor.map_comp, Pi.lift_π]

/-- The lift of a product of maps. -/
theorem piLift_hom_map {L : J → SSet.{0}} {L' : J → SSet.{w}}
    (α : ∀ j, SSet.uliftFunctor.{w, 0}.obj (K j) ≅ K' j)
    (β : ∀ j, SSet.uliftFunctor.{w, 0}.obj (L j) ≅ L' j) {g : ∀ j, K j ⟶ L j}
    {g' : ∀ j, K' j ⟶ L' j}
    (h : ∀ j, (α j).hom ≫ g' j = SSet.uliftFunctor.{w, 0}.map (g j) ≫ (β j).hom) :
    (piLift α).hom ≫ Limits.Pi.map g' =
      SSet.uliftFunctor.{w, 0}.map (Limits.Pi.map g) ≫ (piLift β).hom :=
  Pi.hom_ext _ _ fun j => by
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, piLift_hom_π, piLift_hom_π_assoc, h,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Limits.Pi.map_π]

end Products

section HoPullback

variable {W X Y Z : SSet.{0}} {W' X' Y' Z' : SSet.{w}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
  {g : Y ⟶ Z} {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- **The map into a homotopy fibre product, lifted**: for a commuting square in a larger universe
which is the lift of a small one, the map into the homotopy fibre product is a weak equivalence
when the small one is. -/
theorem isWeakEquivalence_hoPullback_lift_of_lift (h : a ≫ f = b ≫ g) (h' : a' ≫ f' = b' ≫ g')
    (ω : SSet.uliftFunctor.{w, 0}.obj W ≅ W') (α : SSet.uliftFunctor.{w, 0}.obj X ≅ X')
    (β : SSet.uliftFunctor.{w, 0}.obj Y ≅ Y') (γ : SSet.uliftFunctor.{w, 0}.obj Z ≅ Z')
    (ha : ω.hom ≫ a' = SSet.uliftFunctor.{w, 0}.map a ≫ α.hom)
    (hb : ω.hom ≫ b' = SSet.uliftFunctor.{w, 0}.map b ≫ β.hom)
    (hf : α.hom ≫ f' = SSet.uliftFunctor.{w, 0}.map f ≫ γ.hom)
    (hg : β.hom ≫ g' = SSet.uliftFunctor.{w, 0}.map g ≫ γ.hom)
    (hw : IsWeakEquivalence (hoPullback.lift h)) : IsWeakEquivalence (hoPullback.lift h') := by
  have e : ω.hom ≫ hoPullback.lift h' = SSet.uliftFunctor.{w, 0}.map (hoPullback.lift h) ≫
      (hoPullbackUliftIso f g).hom ≫ hoPullback.map α.hom β.hom γ.hom hf.symm hg.symm := by
    change _ = SSet.uliftFunctor.{w, 0}.map (hoPullback.lift h) ≫ hoPullbackUlift f g ≫ _
    rw [← Category.assoc, map_lift_hoPullbackUlift, hoPullback.lift_map, hoPullback.comp_lift]
    congr 1
  have := hoPullback.isIso_map α.hom β.hom γ.hom hf.symm hg.symm
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso ω.hom) ?_
  rw [e]
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hw).comp
    (isWeakEquivalence_of_isIso _)

end HoPullback

end StandardForms.AnySize
