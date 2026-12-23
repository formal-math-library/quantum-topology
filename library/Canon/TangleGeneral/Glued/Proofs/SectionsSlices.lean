import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise
import Canon.TangleGeneral.Glued.Proofs.SectionsProduct
import Canon.TangleGeneral.Glued.Proofs.Twisted.Evaluation

/-!
# Sections read on the slices of a product

Let `ε : V ⟶ S ⊗ T` be a Kan fibration and let points of a fibration `label : Y ⟶ T` give
families of points of `V` over the slices of the product.  Restricting sections over `T` to the
product and reading them is a weak equivalence as soon as, over every vertex of `T`, reading is
one from the fibre to the families over the slice.

## Main definitions

* `TangleGeneral.Glued.toSlices`: the map to the push-forward.

## Main results

* `TangleGeneral.Glued.isWeakEquivalence_sectionSpaceMap`: sections carried along an equivalence.
* `TangleGeneral.Glued.isWeakEquivalence_restrict_read`: reading sections on slices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {S T W Y V Y' : SSet.{0}}

/-- **Sections carried along a weak equivalence of fibrations** over a Kan complex form a weak
equivalence. -/
theorem isWeakEquivalence_sectionSpaceMap [SSet.KanComplex T] {π : W ⟶ T} {ρ : Y ⟶ T}
    [Fibration π] [Fibration ρ] (a : W ⟶ Y) (ha : a ≫ ρ = π) (h : Canon.IsWeakEquivalence a) :
    Canon.IsWeakEquivalence (sectionSpaceMap a ha) := by
  have : SSet.KanComplex W := isFibrant_of_fibration π
  have : SSet.KanComplex Y := isFibrant_of_fibration ρ
  have : SSet.KanComplex (𝟙_ SSet.{0}) := HigherCat.kanComplex_tensorUnit
  have hmap := Canon.IsWeakEquivalence.pullback_map (f := (ihom T).map π) (g := idPoint T)
    (f' := (ihom T).map ρ) (g' := idPoint T) (a := (ihom T).map a) (b := 𝟙 _) (c := 𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp, ha]) (by simp)
    (CobordismLow.Local.isWeakEquivalence_ihom_map T h) (.of_isIso _) (.of_isIso _)
  convert hmap using 1
  refine pullback.hom_ext ?_ (Subsingleton.elim _ _)
  rw [sectionSpaceMap, pullback.lift_fst, pullback.map, pullback.lift_fst]

variable {ε : V ⟶ S ⊗ T} {label : Y ⟶ T} {label' : Y' ⟶ S ⊗ T} {b : Y' ⟶ Y}

/-- A point over the slices. -/
def slicePoint (sq : IsPullback label' b (snd S T) label) : S ⊗ Y ⟶ Y' :=
  sq.lift (S ◁ label) (snd S Y) (by simp)

/-- **The families over the slices given by reading.** -/
def toSlices (sq : IsPullback label' b (snd S T) label) (d : Y' ⟶ V) (hd : d ≫ ε = label') :
    Y ⟶ alongSnd ε :=
  pullback.lift (MonoidalClosed.curry (slicePoint sq ≫ d)) label (by
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, hd, slicePoint, sq.lift_fst,
      ← MonoidalClosed.curry_id_eq_coev, ← MonoidalClosed.curry_natural_left, Category.comp_id])

/-- They lie over the parameters. -/
theorem toSlices_proj (sq : IsPullback label' b (snd S T) label) (d : Y' ⟶ V)
    (hd : d ≫ ε = label') : toSlices sq d hd ≫ alongSndProj ε = label :=
  pullback.lift_snd _ _ _

/-- Sections of families over the slices, as sections over the product. -/
theorem sectionsAlongSndIso_hom_ι :
    (sectionsAlongSndIso ε).hom ≫ sectionSpaceι ε =
      sectionSpaceι (alongSndProj ε) ≫ (ihom T).map (pullback.fst _ _) ≫
        MonoidalClosed.ihomUncurry S T V := by
  simp [sectionsAlongSndIso, pullback.map, pullback.lift_snd]

/-- A point over the slices of a family of points. -/
theorem associator_inv_uncurry_restrict (sq : IsPullback label' b (snd S T) label) {A : SSet.{0}}
    (sec : A ⟶ sectionSpace label) :
    (α_ S T A).inv ≫
        MonoidalClosed.uncurry (sec ≫ sectionSpaceRestrict sq ≫ sectionSpaceι label') =
      S ◁ MonoidalClosed.uncurry (sec ≫ sectionSpaceι label) ≫ slicePoint sq := by
  refine sq.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, slicePoint, sq.lift_fst, ← Category.assoc sec,
      uncurry_sectionSpaceι_comp, ← MonoidalCategory.whiskerLeft_comp, uncurry_sectionSpaceι_comp]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · rw [Category.assoc, Category.assoc, slicePoint, sq.lift_snd,
      ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
      sectionSpaceRestrict_ι, ← Category.assoc sec, MonoidalClosed.uncurry_pre_app,
      ← Category.assoc, whiskerLeft_snd]
    refine congrArg (· ≫ _) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- **Restricting and reading is reading into the families over the slices.** -/
theorem restrict_read_eq (sq : IsPullback label' b (snd S T) label) (d : Y' ⟶ V)
    (hd : d ≫ ε = label') :
    sectionSpaceRestrict sq ≫ sectionSpaceMap d hd =
      sectionSpaceMap (toSlices sq d hd) (toSlices_proj sq d hd) ≫
        (sectionsAlongSndIso ε).hom := by
  refine (cancel_mono (sectionSpaceι ε)).1 ?_
  have : Mono (MonoidalClosed.ihomCurry S T V) :=
    inferInstanceAs (Mono (MonoidalClosed.ihomCurryIso S T V).hom)
  refine (cancel_mono (MonoidalClosed.ihomCurry S T V)).1
    (MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_))
  simp only [Category.assoc, sectionsAlongSndIso_hom_ι, MonoidalClosed.ihomUncurry_ihomCurry,
    sectionSpaceMap_ι_assoc, Category.comp_id]
  rw [← Functor.map_comp, toSlices, pullback.lift_fst]
  have h := associator_inv_uncurry_restrict sq (𝟙 (sectionSpace label))
  rw [Category.id_comp, Category.id_comp] at h
  conv_rhs => rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, ← reassoc_of% h]
  rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_uncurry_ihomCurry,
    ← MonoidalClosed.uncurry_natural_right, Category.assoc, MonoidalClosed.uncurry_eq,
    associator_inv_naturality_right_assoc]

/-- **Reading sections on slices is a weak equivalence** when it is one at every vertex. -/
theorem isWeakEquivalence_restrict_read [SSet.KanComplex T] [Fibration ε] [Fibration label]
    (sq : IsPullback label' b (snd S T) label) (d : Y' ⟶ V) (hd : d ≫ ε = label')
    (h : ∀ t : T _⦋0⦌, Canon.IsWeakEquivalence
      (pullback.map label (SSet.const (X := Δ[0]) t) (alongSndProj ε) (SSet.const t)
        (toSlices sq d hd) (𝟙 _) (𝟙 _) (by simp [toSlices_proj]) (by simp))) :
    Canon.IsWeakEquivalence (sectionSpaceRestrict sq ≫ sectionSpaceMap d hd) := by
  have := fibration_alongSndProj ε
  rw [restrict_read_eq]
  exact (isWeakEquivalence_sectionSpaceMap _ _
    (Canon.IsWeakEquivalence.of_fibres (toSlices_proj sq d hd) h)).comp (.of_isIso _)

end TangleGeneral.Glued
