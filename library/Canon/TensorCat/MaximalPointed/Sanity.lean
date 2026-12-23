import Canon.TensorCat.MaximalPointed
import Canon.TensorCat.Invertible.Sanity
import Canon.TensorCat.Subcategory.Sanity
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Tests for `TensorCat.maximalPointedSubcategory`

* It is a fusion subcategory, it contains every invertible object, and it is contained in every
  fusion subcategory that contains the invertible objects.
* Its objects are the direct sums of invertible objects: an object belongs to it exactly when
  every simple object with a non-zero morphism to it is invertible. In particular a simple
  object belongs to it exactly when it is invertible.
* It is the largest pointed fusion subcategory: a fusion subcategory whose simple objects are
  invertible is contained in it. It is everything exactly when the fusion category is pointed.
* Values: for finite-dimensional vector spaces it is everything, and the rational plane belongs
  to it although it is not invertible. For the complex representations of the dihedral group of
  order six it is not everything: the plane representation does not belong to it. For the
  rational representations of the group with two elements it contains the sign representation,
  which the unit object does not generate.
-/

namespace TensorCat.maximalPointedSubcategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion Witnesses.neZero_card_intUnits

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The maximal pointed subcategory is a fusion subcategory. -/
theorem isFusionSubcategory : IsFusionSubcategory k (maximalPointedSubcategory k C) :=
  SubcategorySanity.isFusionSubcategory_fusionClosure k _

variable {C} in
/-- Every invertible object belongs to the maximal pointed subcategory. -/
theorem of_isInvertible {X : C} (h : IsInvertible X) : maximalPointedSubcategory k C X :=
  SubcategorySanity.le_fusionClosure k _ X h

/-- The unit object belongs to the maximal pointed subcategory. -/
theorem tensorUnit : maximalPointedSubcategory k C (𝟙_ C) :=
  of_isInvertible k isInvertible_tensorUnit

/-- The maximal pointed subcategory is the smallest fusion subcategory containing the
invertible objects: it lies in a fusion subcategory `P` exactly when `P` contains every
invertible object. -/
theorem le_iff (P : ObjectProperty C) [IsFusionSubcategory k P] :
    maximalPointedSubcategory k C ≤ P ↔ ∀ X : C, IsInvertible X → P X :=
  SubcategorySanity.fusionClosure_le_iff k _ P

variable {C} in
/-- The objects of the maximal pointed subcategory are the direct sums of invertible objects:
an object belongs to it exactly when every simple object with a non-zero morphism to it is
invertible. -/
theorem iff_forall_simple (Z : C) :
    maximalPointedSubcategory k C Z ↔
      ∀ S : C, Simple S → (∃ f : S ⟶ Z, f ≠ 0) → IsInvertible S := by
  let := IsLocallyFinite.toAbelian k C
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  constructor
  · intro hZ S hS ⟨f, hf⟩
    have hT : IsThickMonoidal (ofSimpleClasses {a : SimpleClass C | IsInvertible a.out}) := by
      refine isThickMonoidal_ofSimpleClasses k _ ?_ ?_
      · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
        exact isInvertible_of_iso e.symm isInvertible_tensorUnit
      · intro i j l hi hj hl
        have hij : IsInvertible (i.out ⊗ j.out) := isInvertible_tensorObj hi hj
        have := simple_of_isInvertible hij
        obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hl)
        have := isIso_of_hom_simple hg
        exact isInvertible_of_iso (asIso g).symm hij
    have := IsThickMonoidal.isFusionSubcategory k
      (ofSimpleClasses {a : SimpleClass C | IsInvertible a.out})
    have hle := (le_iff k C (ofSimpleClasses {a : SimpleClass C | IsInvertible a.out})).2
      (by
        rintro X hX a ⟨g, hg⟩
        have := simple_of_isInvertible hX
        have := isIso_of_hom_simple hg
        exact isInvertible_of_iso (asIso g).symm hX)
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
    have hmem := hle Z hZ (SimpleClass.mk S) ⟨e.hom ≫ f, fun h0 => hf (by
      rw [← cancel_epi e.hom, h0, comp_zero])⟩
    exact isInvertible_of_iso e hmem
  · intro h
    have := isFusionSubcategory k C
    have := IsFusionSubcategory.isThickMonoidal k (maximalPointedSubcategory k C)
    refine IsThickMonoidal.prop_of_forall_out k (maximalPointedSubcategory k C) fun a ha => ?_
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero ha)
    exact of_isInvertible k (h a.out inferInstance ⟨g, hg⟩)

variable {C} in
/-- A simple object belongs to the maximal pointed subcategory exactly when it is
invertible. -/
theorem iff_isInvertible_of_simple (X : C) (hX : Simple X) :
    maximalPointedSubcategory k C X ↔ IsInvertible X :=
  ⟨fun h => (iff_forall_simple k X).1 h X hX ⟨𝟙 X, id_nonzero X⟩, of_isInvertible k⟩

/-- The maximal pointed subcategory is the largest pointed fusion subcategory: a fusion
subcategory all of whose simple objects are invertible is contained in it. -/
theorem le_of_forall_simple (K : ObjectProperty C) [IsFusionSubcategory k K]
    (h : ∀ X : C, Simple X → K X → IsInvertible X) : K ≤ maximalPointedSubcategory k C := by
  let := IsLocallyFinite.toAbelian k C
  intro Z hZ
  refine (iff_forall_simple k Z).2 fun S hS ⟨f, hf⟩ => h S hS ?_
  have := mono_of_nonzero_from_simple hf
  exact SubcategorySanity.prop_of_mono k K f hZ

/-- The maximal pointed subcategory is the whole category exactly when the category is
pointed. -/
theorem eq_top_iff : maximalPointedSubcategory k C = ⊤ ↔ IsPointed C := by
  constructor
  · intro h X hX
    exact (iff_isInvertible_of_simple k X hX).1 (by rw [h]; trivial)
  · intro h
    ext Z
    simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
    exact (iff_forall_simple k Z).2 fun S hS _ => h S hS

end General

section Examples

/-- For finite-dimensional vector spaces the maximal pointed subcategory is the whole
category: every space is a direct sum of lines. -/
theorem fgModuleCat_eq_top (k : Type u) [Field k] :
    maximalPointedSubcategory k (FGModuleCat.{u} k) = ⊤ :=
  SubcategorySanity.fusionClosure_vec k _

/-- The rational plane belongs to the maximal pointed subcategory of the rational vector
spaces, although it is not invertible: it is the direct sum of two lines. -/
theorem fgModuleCat_rat_plane :
    maximalPointedSubcategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ)) := by
  rw [fgModuleCat_eq_top]
  trivial

/-- The plane representation of the dihedral group of order six is simple and not invertible,
so it does not belong to the maximal pointed subcategory of the complex representations of
this group. -/
theorem not_dihedralThreeRep :
    ¬ maximalPointedSubcategory ℂ (FDRep ℂ (DihedralGroup 3)) (FDRep.of dihedralThreeRep) :=
  fun h => dihedralThreeRep_not_isInvertible
    ((iff_isInvertible_of_simple ℂ _ dihedralThreeRep_simple).1 h)

/-- The maximal pointed subcategory of the complex representations of the dihedral group of
order six is not the whole category. -/
theorem fdRep_dihedralThree_ne_top :
    maximalPointedSubcategory ℂ (FDRep ℂ (DihedralGroup 3)) ≠ ⊤ := fun h =>
  not_dihedralThreeRep (by rw [h]; trivial)

/-- The sign representation of the group with two elements on the rational line is invertible,
so it belongs to the maximal pointed subcategory of the rational representations of this
group; the unit object alone does not generate it. -/
theorem signAction_rat :
    maximalPointedSubcategory ℚ (Action (FGModuleCat.{0} ℚ) ℤˣ)
      (Witnesses.signAction (FGModuleCat.of ℚ ℚ)) := by
  refine of_isInvertible ℚ ((fdRep_isInvertible_iff (k := ℚ) (G := ℤˣ) _).2 ?_)
  exact Module.finrank_self ℚ

end Examples

end TensorCat.maximalPointedSubcategory
