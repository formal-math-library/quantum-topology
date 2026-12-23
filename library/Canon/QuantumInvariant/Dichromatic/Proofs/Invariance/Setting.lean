/-
The assumptions of the dichromatic invariant in a fusion category.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Modular
import Canon.TensorCat.SemisimpleSpherical

/-!
# The assumptions of the dichromatic invariant in a fusion category

Over an algebraically closed field the simple objects of a fusion category have only scalars as
endomorphisms, and a natural transformation of the identity that is the identity on every
transparent simple object is the identity on every transparent object.

## Main results

* `HandleCalculus.isSimpleObject_of_isFusion`
* `HandleCalculus.hom_app_eq_id_of_mugerCenter`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace HandleCalculus

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Over an algebraically closed field a simple object of a fusion category has only scalar
endomorphisms. -/
theorem isSimpleObject_of_isFusion [IsAlgClosed k] [IsFusion k C] (X : C)
    [Simple X] : IsSimpleObject k X := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : FiniteDimensional k (X ⟶ X) := IsLocallyFinite.finite_hom X X
  exact bijective_algebraMap_end_of_simple (k := k) X

/-- An endomorphism of the identity functor that is the identity on transparent simple objects is
the identity on every transparent object of a semisimple category. -/
theorem hom_app_eq_id_of_mugerCenter [BraidedCategory C] [IsLocallyFinite k C] [IsSemisimple C]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : ∀ Y : C, Simple Y → mugerCenter C Y → θ.hom.app Y = 𝟙 Y) (Y : C)
    (hY : mugerCenter C Y) : θ.hom.app Y = 𝟙 Y := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  refine (cancel_mono e.hom).1 ?_
  refine hb.isLimit.hom_ext fun ⟨i⟩ => ?_
  have hi := hθ (S i) (hS i) (centralizer_of_retract ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ hY)
  have h := θ.hom.naturality (e.hom ≫ b.π i)
  rw [Functor.id_map, hi] at h
  have h' : e.hom ≫ b.π i = θ.hom.app Y ≫ e.hom ≫ b.π i := (Category.comp_id _).symm.trans h
  show (θ.hom.app Y ≫ e.hom) ≫ b.π i = (𝟙 Y ≫ e.hom) ≫ b.π i
  rw [Category.id_comp, Category.assoc, ← h']

end HandleCalculus

end
