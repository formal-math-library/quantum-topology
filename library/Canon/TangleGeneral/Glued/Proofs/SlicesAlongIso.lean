import Canon.TangleGeneral.Glued.Proofs.Legs
import Canon.TangleGeneral.Glued.Proofs.SectionsSlices

/-!
# Reading sections on a band isomorphic to a product

A band over the parameters which is isomorphic to a product reads sections by a weak equivalence
as soon as, at every vertex, reading on the slices of the product is one.

## Main results

* `TangleGeneral.Glued.sectionSpaceMap_comp`: sections are carried along composites.
* `TangleGeneral.Glued.isWeakEquivalence_restrict_read_of_iso`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {S T E W Y V Y' : SSet.{0}}

/-- Sections are carried along composites. -/
theorem sectionSpaceMap_comp {π : W ⟶ T} {ρ : Y ⟶ T} {σ : V ⟶ T} (a : W ⟶ Y) (ha : a ≫ ρ = π)
    (b : Y ⟶ V) (hb : b ≫ σ = ρ) :
    sectionSpaceMap a ha ≫ sectionSpaceMap b hb =
      sectionSpaceMap (a ≫ b) (by rw [Category.assoc, hb, ha]) := by
  refine (cancel_mono (sectionSpaceι σ)).1 ?_
  rw [Category.assoc, sectionSpaceMap_ι, sectionSpaceMap_ι_assoc, sectionSpaceMap_ι,
    Functor.map_comp]

variable {q : E ⟶ T} {ε : V ⟶ E} {label : Y ⟶ T} {label' : Y' ⟶ E} {b : Y' ⟶ Y}

/-- The band of configurations, over the product. -/
theorem isPullback_comp_iso_inv (θ : S ⊗ T ≅ E) (hθ : θ.hom ≫ q = snd S T)
    (sq : IsPullback label' b q label) : IsPullback (label' ≫ θ.inv) b (snd S T) label :=
  sq.of_iso (Iso.refl _) θ.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp [← hθ]) (by simp)

/-- **Reading sections on a band isomorphic to a product** is a weak equivalence when reading on
the slices is one at every vertex. -/
theorem isWeakEquivalence_restrict_read_of_iso [SSet.KanComplex T] [Fibration ε]
    [Fibration label] (θ : S ⊗ T ≅ E) (hθ : θ.hom ≫ q = snd S T)
    (sq : IsPullback label' b q label) (d : Y' ⟶ V) (hd : d ≫ ε = label')
    (h : ∀ t : T _⦋0⦌, Canon.IsWeakEquivalence
      (pullback.map label (SSet.const (X := Δ[0]) t) (alongSndProj (ε ≫ θ.inv)) (SSet.const t)
        (toSlices (isPullback_comp_iso_inv θ hθ sq) d
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ.inv) hd)))
        (𝟙 _) (𝟙 _) (by simp [toSlices_proj]) (by simp))) :
    Canon.IsWeakEquivalence (sectionSpaceRestrict sq ≫ sectionSpaceMap d hd) := by
  let sq' := isPullback_comp_iso_inv θ hθ sq
  have hd' : d ≫ ε ≫ θ.inv = label' ≫ θ.inv := by rw [← Category.assoc, hd]
  have : Fibration (ε ≫ θ.inv) := inferInstance
  have key := isWeakEquivalence_restrict_read (ε := ε ≫ θ.inv) sq' d hd' h
  have e : sectionSpaceRestrict sq' =
      sectionSpaceRestrict sq ≫ (sectionsAlong θ.symm label').hom := by
    have := mono_sectionSpaceι_map sq'
    refine (cancel_mono (sectionSpaceι _ ≫ (ihom (S ⊗ T)).map b)).1 ?_
    rw [sectionSpaceRestrict_ι, Category.assoc]
    simp only [sectionsAlong, Iso.symm_inv, pullback.lift_fst_assoc, Category.assoc,
      Iso.symm_hom]
    rw [← NatTrans.naturality, ← Category.assoc (sectionSpaceι label'),
      ← Category.assoc (sectionSpaceRestrict sq), sectionSpaceRestrict_ι, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, hθ]
  have e' : (sectionSpaceRestrict sq ≫ sectionSpaceMap d hd) ≫ (sectionsAlong θ.symm ε).hom =
      sectionSpaceRestrict sq' ≫ sectionSpaceMap d hd' := by
    rw [e, Category.assoc, Category.assoc]
    refine congrArg (sectionSpaceRestrict sq ≫ ·) ((cancel_mono (sectionSpaceι _)).1 ?_)
    simp only [sectionsAlong, Iso.symm_hom, Iso.symm_inv, Category.assoc, sectionSpaceMap_ι,
      pullback.lift_fst, pullback.lift_fst_assoc, sectionSpaceMap_ι_assoc, NatTrans.naturality]
  rw [← e'] at key
  exact (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso _)).1 key

end TangleGeneral.Glued
