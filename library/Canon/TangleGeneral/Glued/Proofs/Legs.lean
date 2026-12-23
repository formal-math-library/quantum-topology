import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.TangleGeneral.Glued.Proofs.AttachedDiscs
import Canon.TangleGeneral.Glued.Proofs.Evaluation

/-!
# Gluing along two legs

When `T` includes in `A` and in `B` so that the pushout is weakly contractible, the maps out of
`A` and `B` with a section over their values on `T` are the values at a vertex of `A`: the pushout
is covered by the images of `A` and `B`, which meet in the image of `T`, and sections are read
along the isomorphisms with the images.

## Main definitions

* `TangleGeneral.Glued.sectionsAlong`: sections read along an isomorphism of the base.

## Main results

* `TangleGeneral.Glued.isWeakEquivalence_pullback_evalAt_of_legs`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {T S W E A B : SSet.{0}}

/-- A map into maps out of the base is one into sections when its family is over the base. -/
theorem comp_map_eq_idPoint_iff {K : SSet.{0}} {π : W ⟶ T} (s : K ⟶ (ihom T).obj W) :
    s ≫ (ihom T).map π = toUnit K ≫ idPoint T ↔ uncurry s ≫ π = fst T K := by
  rw [← (uncurry_injective (A := T)).eq_iff, uncurry_natural_right, uncurry_natural_left,
    uncurry_curry, whiskerLeft_fst]

/-- The family of the sections is over the base. -/
theorem uncurry_sectionSpaceι (π : W ⟶ T) :
    uncurry (sectionSpaceι π) ≫ π = fst T (sectionSpace π) :=
  (comp_map_eq_idPoint_iff _).1 (pullback.condition.trans
    (congrArg (· ≫ idPoint T) (toUnit_unique _ _)))

/-- Restriction along an isomorphism is one. -/
theorem isIso_pre_app (φ : T ≅ S) (Z : SSet.{0}) : IsIso ((pre φ.inv).app Z) :=
  ⟨(pre φ.hom).app Z, by rw [← NatTrans.comp_app, ← pre_map, φ.hom_inv_id, pre_id,
    NatTrans.id_app], by rw [← NatTrans.comp_app, ← pre_map, φ.inv_hom_id, pre_id,
    NatTrans.id_app]⟩

/-- **Sections read along an isomorphism of the base.** -/
def sectionsAlong (φ : T ≅ S) (π : W ⟶ T) : sectionSpace π ≅ sectionSpace (π ≫ φ.hom) where
  hom := pullback.lift (sectionSpaceι π ≫ (pre φ.inv).app W) (toUnit _)
    ((comp_map_eq_idPoint_iff _).2 (by
      rw [uncurry_pre_app, Category.assoc, reassoc_of% (uncurry_sectionSpaceι π),
        whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id]))
  inv := pullback.lift (sectionSpaceι (π ≫ φ.hom) ≫ (pre φ.hom).app W) (toUnit _)
    ((comp_map_eq_idPoint_iff _).2 (by
      rw [← cancel_mono φ.hom, uncurry_pre_app, Category.assoc, Category.assoc,
        uncurry_sectionSpaceι, whiskerRight_fst]))
  hom_inv_id := pullback.hom_ext (by
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      ← NatTrans.comp_app, ← pre_map, φ.hom_inv_id, pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]) (toUnit_unique _ _)
  inv_hom_id := pullback.hom_ext (by
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      ← NatTrans.comp_app, ← pre_map, φ.inv_hom_id, pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]) (toUnit_unique _ _)

/-- The values of a section read along an isomorphism. -/
theorem sectionsAlong_hom_values (φ : T ≅ S) (π : W ⟶ T) (p q : W ⟶ E) :
    (sectionsAlong φ π).hom ≫ sectionValues (π ≫ φ.hom) p q =
      sectionValues π p q ≫ ((pre φ.inv).app E ⊗ₘ (pre φ.inv).app E) := by
  rw [sectionValues, sectionValues, Category.assoc, lift_map,
    (pre φ.inv).naturality p, (pre φ.inv).naturality q, ← comp_lift ((pre φ.inv).app W)]
  simp [sectionsAlong, pullback.lift_fst_assoc]

/-- **Pairs with a section, along two legs.** -/
theorem isWeakEquivalence_pullback_evalAt_of_legs {f : T ⟶ A} {g : T ⟶ B} [Mono f] [Mono g]
    [SSet.KanComplex E] (hP : HigherCat.IsWeakEquivalence (toUnit (pushout f g))) (π : W ⟶ T)
    (p q : W ⟶ E) (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift π p))
    (hq : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift π q)) (x : A _⦋0⦌) :
    Canon.IsWeakEquivalence (pullback.fst ((pre f).app E ⊗ₘ (pre g).app E) (sectionValues π p q) ≫
      fst _ _ ≫ SSet.evalAt E x) := by
  let hML := bandPart_le_labPart f g
  let hMR := bandPart_le_discPart f g
  let φ := bandIso f g
  let eL := labIso f g
  let eR := discIso f g
  have hA : φ.hom ≫ SSet.Subcomplex.homOfLE hML = f ≫ eL.hom := bandIso_hom_homOfLE_labPart f g
  have hB : φ.hom ≫ SSet.Subcomplex.homOfLE hMR = g ≫ eR.hom := bandIso_hom_homOfLE_discPart f g
  have hlift : ∀ (r : W ⟶ E), (MorphismProperty.monomorphisms SSet.{0}).rlp (lift π r) →
      (MorphismProperty.monomorphisms SSet.{0}).rlp (lift (π ≫ φ.hom) r) := fun r h => by
    rw [show lift (π ≫ φ.hom) r = lift π r ≫ φ.hom ▷ E by simp [lift_whiskerRight]]
    intro K K' i hi
    have := h i hi
    infer_instance
  have key := isWeakEquivalence_pullback_evalAt hML hMR (labPart_sup_discPart f g)
    (labPart_inf_discPart f g) (π ≫ φ.hom) p q
    (hlift p hp) (hlift q hq) (eL.hom.app _ x) (anodyneExtensions_ofSimplex_ι hP _)
  let ψ := pullback.map ((pre f).app E ⊗ₘ (pre g).app E) (sectionValues π p q)
    (pairValues hML hMR) (sectionValues (π ≫ φ.hom) p q)
    ((pre eL.inv).app E ⊗ₘ (pre eR.inv).app E) (sectionsAlong φ π).hom
    ((pre φ.inv).app E ⊗ₘ (pre φ.inv).app E)
    (by
      have a₁ : φ.inv ≫ f = SSet.Subcomplex.homOfLE hML ≫ eL.inv := by
        rw [Iso.inv_comp_eq, reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
      have a₂ : φ.inv ≫ g = SSet.Subcomplex.homOfLE hMR ≫ eR.inv := by
        rw [Iso.inv_comp_eq, reassoc_of% hB, Iso.hom_inv_id, Category.comp_id]
      rw [pairValues, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [← NatTrans.comp_app, ← pre_map, a₁, a₂])
    (sectionsAlong_hom_values φ π p q).symm
  have := isIso_pre_app φ E
  have := isIso_pre_app eL E
  have := isIso_pre_app eR E
  have : IsIso ψ := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : pullback.fst ((pre f).app E ⊗ₘ (pre g).app E) (sectionValues π p q) ≫
      fst _ _ ≫ SSet.evalAt E x =
      ψ ≫ pullback.fst _ _ ≫ fst _ _ ≫ SSet.evalAt E (eL.hom.app _ x) := by
    rw [pullback.lift_fst_assoc, Category.assoc, tensorHom_fst_assoc, SSet.pre_app_comp_evalAt,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, eL.hom_inv_id]
    rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso ψ).comp key

end TangleGeneral.Glued
