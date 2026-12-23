/-
The generating Habiro Hopf algebra of the free braided monoidal category on one.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.StructureMaps
import Canon.StatementNotions.FreeHabiroHopfCat

/-!
# The generating Habiro Hopf algebra

The generating object of the free braided monoidal category on a Habiro Hopf algebra is a Habiro
Hopf algebra: its structure morphisms are the words of one letter.

## Main definitions

* `StatementNotions.FreeHabiroHopfCat.habiroHopfObj`: the generating Habiro Hopf algebra.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

namespace FreeHabiroHopfCat

open PROB PROB.Presented

attribute [local simp] Presented.associator_eq Presented.leftUnitor_eq Presented.rightUnitor_eq

/-- The coproduct of the generating object is multiplicative. -/
theorem mul_comul_eq : (homMk μw : gen ⊗ gen ⟶ gen) ≫ (homMk Δw : gen ⟶ gen ⊗ gen) =
    ((homMk Δw : gen ⟶ gen ⊗ gen) ⊗ₘ (homMk Δw : gen ⟶ gen ⊗ gen)) ≫ tensorμ gen gen gen gen ≫
      ((homMk μw : gen ⊗ gen ⟶ gen) ⊗ₘ (homMk μw : gen ⊗ gen ⟶ gen)) := by
  refine (homMk_sound (.rel .mul_comul)).trans ?_
  simp [tensorμ]
  have h : (homMk ((iw.tensor (Word.braid 1 1)).tensor iw) : (⟨4⟩ : FreeHabiroHopfCat) ⟶ ⟨4⟩) =
      homMk (iw.tensor ((Word.braid 1 1).tensor iw)) :=
    (homMk_sound (.comp_id _)).symm.trans
      ((homMk_sound (Congr.tensor_assoc iw (Word.braid 1 1) iw)).trans
        (homMk_sound (.id_comp _)))
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.id_comp]
  rw [homMk_comp, homMk_comp, h]
  rfl

/-- The Hopf algebra on the generating object. -/
abbrev hopfObj : HopfObj gen where
  one := homMk ηw
  mul := homMk μw
  one_mul := by
    refine (homMk_sound (.rel .one_mul)).trans ?_
    simp
    rfl
  mul_one := by
    refine (homMk_sound (.rel .mul_one)).trans ?_
    simp
    rfl
  mul_assoc := by
    refine (homMk_sound (.rel .mul_assoc)).trans ?_
    simp
    exact (Category.id_comp _).symm
  counit := homMk εw
  comul := homMk Δw
  counit_comul := by
    refine (homMk_sound (.rel .counit_comul)).trans ?_
    simp
    rfl
  comul_counit := by
    refine (homMk_sound (.rel .comul_counit)).trans ?_
    simp
    rfl
  comul_assoc := by
    refine (homMk_sound (.rel .comul_assoc)).trans ?_
    simp
    erw [Category.comp_id]
    rfl
  mul_comul := mul_comul_eq
  one_comul := by
    refine (homMk_sound (.rel .one_comul)).trans ?_
    exact (Category.id_comp _).symm
  mul_counit := by
    refine (homMk_sound (.rel .mul_counit)).trans ?_
    exact (Category.comp_id _).symm
  one_counit := homMk_sound (.rel .one_counit)
  antipode := homMk Sw
  antipode_left := homMk_sound (.rel .antipode_left)
  antipode_right := homMk_sound (.rel .antipode_right)

theorem split_eq :
    letI := hopfObj
    Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ (β_ gen gen).hom ≫ (α_ gen gen gen).inv =
      homMk splitWord := by
  rw [Presented.associator_eq]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  rfl

theorem adjointAction_eq :
    letI := hopfObj
    adjointAction gen = homMk adjointWord := by
  simp only [adjointAction]
  rw [reassoc_of% split_eq]
  rfl

/-- The words of one letter are the structure morphisms of a Habiro Hopf algebra. -/
theorem exists_hasStructureMaps : ∃ A : HabiroHopfObj gen,
    A.HasStructureMaps (homMk μw) (homMk ηw) (homMk Δw) (homMk εw) (homMk Sw) (homMk S'w)
      (homMk ww) (homMk pw) (homMk vw) (homMk v'w) := by
  refine ⟨{
    hopf := hopfObj
    antipodeInv := homMk S'w
    antipode_antipodeInv := homMk_sound (.rel .antipode_antipodeInv)
    antipodeInv_antipode := homMk_sound (.rel .antipodeInv_antipode)
    copairing := homMk ww
    pairing := homMk pw
    ribbon := homMk vw
    ribbonInv := homMk v'w
    isBraidedCocommutative := by
      simp only [IsBraidedCocommutative, adjointAction_eq]
      rw [reassoc_of% split_eq, Presented.associator_eq]
      simp only [eqToIso.hom, eqToHom_refl]
      erw [Category.id_comp]
      exact homMk_sound (.rel .cocommutative)
    ribbon_central := by
      rw [Presented.leftUnitor_eq, Presented.rightUnitor_eq]
      simp only [eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp]
      exact homMk_sound (.rel .ribbon_central)
    ribbon_ribbonInv := by
      rw [Presented.leftUnitor_eq]
      simp only [eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp]
      exact homMk_sound (.rel .ribbon_ribbonInv)
    ribbon_counit := homMk_sound (.rel .ribbon_counit)
    ribbon_antipode := homMk_sound (.rel .ribbon_antipode)
    copairing_eq := by
      rw [Presented.leftUnitor_eq, Presented.rightUnitor_eq]
      simp only [eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp]
      exact homMk_sound (.rel .copairing_eq)
    copairing_comul := by
      rw [BPHopfObj.insertCopairing, Presented.rightUnitor_eq, Presented.associator_eq,
        Presented.associator_eq]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.comp_id, Category.comp_id]
      exact homMk_sound (.rel .copairing_comul)
    copairing_pairing := by
      rw [Presented.leftUnitor_eq, Presented.rightUnitor_eq, Presented.associator_eq]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      exact homMk_sound (.rel .copairing_pairing)
    pairing_copairing := by
      rw [Presented.leftUnitor_eq, Presented.rightUnitor_eq, Presented.associator_eq]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      exact homMk_sound (.rel .pairing_copairing)
    ribbon_pairing := by
      rw [Presented.leftUnitor_eq]
      simp only [eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp]
      exact homMk_sound (.rel .ribbon_pairing)
    antipode_antipode := by
      rw [Presented.rightUnitor_eq, Presented.associator_eq]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
      exact homMk_sound (.rel .antipode_antipode) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The generating Habiro Hopf algebra of the free category: each structure morphism is the word of
one letter that stands for it.

See more: bbrp-algebraic-presentation-4 p.26 -/
def habiroHopfObj : HabiroHopfObj gen :=
  .ofMaps
    (mul := homMk μw)
    (one := homMk ηw)
    (comul := homMk Δw)
    (counit := homMk εw)
    (antipode := homMk Sw)
    (antipodeInv := homMk S'w)
    (copairing := homMk ww)
    (pairing := homMk pw)
    (ribbon := homMk vw)
    (ribbonInv := homMk v'w)
    (axioms := exists_hasStructureMaps)

end FreeHabiroHopfCat

end StatementNotions
