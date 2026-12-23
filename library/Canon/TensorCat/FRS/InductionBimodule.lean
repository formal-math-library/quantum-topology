import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Braided induction of bimodules

For monoid objects `A` and `B` of a braided category, an `(A, B)`-bimodule `M` and objects `U`,
`V`, the object `(U ⊗ M) ⊗ V` is again an `(A, B)`-bimodule: `A` crosses `U` and `B` crosses `V`,
each over or under, and then acts on `M`.  For `M = A = B` these are the bimodules
`U ⊗^± A ⊗^± V` of Fuchs, Runkel and Schweigert.

## Main definitions

* `CategoryTheory.BimoduleStructure.homSubmodule`: the bimodule morphisms inside all morphisms.
* `CategoryTheory.BimoduleStructure.self`: a monoid object as a bimodule over itself.
* `CategoryTheory.BimoduleStructure.induce`: the induced bimodules.
* `TensorCat.inductionMultiplicity`: the dimension of the bimodule morphisms from an induced
  bimodule on `A` to `A`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory MonObj

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing `A ⊗ U ≅ U ⊗ A` that moves `A` rightwards past `U`: `c_{A,U}` when `A` passes
over (`ov = true`) and `c_{U,A}⁻¹` when it passes under. -/
def crossRightwards : Bool → ∀ A U : C, A ⊗ U ≅ U ⊗ A
  | true, A, U => β_ A U
  | false, A, U => (β_ U A).symm

/-- The crossing `V ⊗ A ≅ A ⊗ V` that moves `A` leftwards past `V`: `c_{A,V}⁻¹` when `A` passes
over (`ov = true`) and `c_{V,A}` when it passes under. -/
def crossLeftwards : Bool → ∀ A V : C, V ⊗ A ≅ A ⊗ V
  | true, A, V => (β_ A V).symm
  | false, A, V => β_ V A

variable (ov : Bool)

theorem crossRightwards_naturality {A A' : C} (f : A ⟶ A') (U : C) :
    f ▷ U ≫ (crossRightwards ov A' U).hom = (crossRightwards ov A U).hom ≫ U ◁ f := by
  cases ov <;> simp [crossRightwards]

theorem crossLeftwards_naturality {A A' : C} (f : A ⟶ A') (V : C) :
    V ◁ f ≫ (crossLeftwards ov A' V).hom = (crossLeftwards ov A V).hom ≫ f ▷ V := by
  cases ov <;> simp [crossLeftwards]

theorem crossRightwards_unit (U : C) :
    (crossRightwards ov (𝟙_ C) U).hom = (λ_ U).hom ≫ (ρ_ U).inv := by
  cases ov <;> simp [crossRightwards, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]

theorem crossLeftwards_unit (V : C) :
    (crossLeftwards ov (𝟙_ C) V).hom = (ρ_ V).hom ≫ (λ_ V).inv := by
  cases ov <;> simp [crossLeftwards, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]

theorem crossRightwards_tensor (A A' U : C) :
    (crossRightwards ov (A ⊗ A') U).hom = (α_ A A' U).hom ≫ A ◁ (crossRightwards ov A' U).hom ≫
      (α_ A U A').inv ≫ (crossRightwards ov A U).hom ▷ A' ≫ (α_ U A A').hom := by
  cases ov <;> simp [crossRightwards]

theorem crossLeftwards_tensor (A A' V : C) :
    (crossLeftwards ov (A ⊗ A') V).hom = (α_ V A A').inv ≫ (crossLeftwards ov A V).hom ▷ A' ≫
      (α_ A V A').hom ≫ A ◁ (crossLeftwards ov A' V).hom ≫ (α_ A A' V).inv := by
  cases ov <;> simp [crossLeftwards]

end BraidedCategory

open BraidedCategory

namespace BimoduleStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoid object as a bimodule over itself, both actions being its multiplication.

See more: ffrs-tft-construction-rcft p.51 -/
def self (A : C) [MonObj A] : BimoduleStructure A A A where
  actLeft := μ[A]
  actRight := μ[A]
  one_actLeft := MonObj.one_mul A
  mul_actLeft := MonObj.mul_assoc A
  actRight_one := MonObj.mul_one A
  actRight_mul := by simp
  actLeft_actRight := MonObj.mul_assoc A

variable {A B M N : C} [MonObj A] [MonObj B]

/-- The morphisms of `C` between two `(A, B)`-bimodules that commute with both actions, as a
`k`-subspace of all morphisms.

See more: ffrs-tft-construction-rcft p.51
Convention: stated for bimodules over two monoid objects of any linear monoidal category; the source has `A = B` in a braided one. -/
def homSubmodule (k : Type w) [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] (P : BimoduleStructure A B M) (Q : BimoduleStructure A B N) :
    Submodule k (M ⟶ N) where
  carrier := {f | A ◁ f ≫ Q.actLeft = P.actLeft ≫ f ∧ f ▷ B ≫ Q.actRight = P.actRight ≫ f}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], by simp [hf.2, hg.2]⟩
  smul_mem' r f hf := ⟨by simp [hf.1], by simp [hf.2]⟩

variable [BraidedCategory C]

/-- The bimodule `U ⊗ M`: `A` crosses `U` over it if `s`, else under it, and then acts, `B` acts directly. -/
def induceLeft (s : Bool) (P : BimoduleStructure A B M) (U : C) :
    BimoduleStructure A B (U ⊗ M) where
  actLeft := (α_ A U M).inv ≫ (crossRightwards s A U).hom ▷ M ≫ (α_ U A M).hom ≫ U ◁ P.actLeft
  actRight := (α_ U M B).hom ≫ U ◁ P.actRight
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, crossRightwards_naturality,
      crossRightwards_unit, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, P.one_actLeft]
    monoidal
  mul_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, crossRightwards_naturality,
      crossRightwards_tensor, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, P.mul_actLeft]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ A ◁ (crossRightwards s A U).hom ▷ M ⊗≫
          ((crossRightwards s A U).hom ▷ (A ⊗ M) ≫ (U ⊗ A) ◁ P.actLeft) ⊗≫ U ◁ P.actLeft ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, P.actRight_one]
    monoidal
  actRight_mul := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, P.actRight_mul]
    monoidal
  actLeft_actRight := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (crossRightwards s A U).hom ▷ (M ⊗ B) ⊗≫ U ◁ (P.actLeft ▷ B ≫ P.actRight) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((crossRightwards s A U).hom ▷ (M ⊗ B) ≫ (U ⊗ A) ◁ P.actRight) ⊗≫ U ◁ P.actLeft ⊗≫
          𝟙 _ := by
        rw [P.actLeft_actRight]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- The bimodule `M ⊗ V`: `B` crosses `V` over it if `t`, else under it, and then acts, `A` acts directly. -/
def induceRight (t : Bool) (P : BimoduleStructure A B M) (V : C) :
    BimoduleStructure A B (M ⊗ V) where
  actLeft := (α_ A M V).inv ≫ P.actLeft ▷ V
  actRight := (α_ M V B).hom ≫ M ◁ (crossLeftwards t B V).hom ≫ (α_ M B V).inv ≫ P.actRight ▷ V
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.one_actLeft]
    monoidal
  mul_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.mul_actLeft]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, crossLeftwards_naturality,
      crossLeftwards_unit, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, P.actRight_one]
    monoidal
  actRight_mul := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, crossLeftwards_naturality,
      crossLeftwards_tensor, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, P.actRight_mul]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ M ◁ (crossLeftwards t B V).hom ▷ B ⊗≫
          ((M ⊗ B) ◁ (crossLeftwards t B V).hom ≫ P.actRight ▷ (B ⊗ V)) ⊗≫ P.actRight ▷ V ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  actLeft_actRight := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (P.actLeft ▷ (V ⊗ B) ≫ M ◁ (crossLeftwards t B V).hom) ⊗≫ P.actRight ▷ V ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ M) ◁ (crossLeftwards t B V).hom ⊗≫ (P.actLeft ▷ B ≫ P.actRight) ▷ V ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [P.actLeft_actRight]; monoidal

/-- The induced bimodule on `(U ⊗ M) ⊗ V`.  The left action moves `A` past `U` with the crossing
`s` and then acts on `M`; the right action moves `B` past `V` with the crossing `t` and then acts
on `M`.  So `U ⊗⁺ A ⊗⁻ V` of Fjelstad, Fuchs, Runkel and Schweigert, with left crossing
`c_{U,A}⁻¹` and right crossing `c_{A,V}⁻¹`, is `(BimoduleStructure.self A).induce false true`.

See more: ffrs-tft-construction-rcft p.51
Convention: the signs of the source are replaced by truth values, `true` when the algebra passes over; the bimodule may be one over two monoid objects. -/
def induce (s t : Bool) (P : BimoduleStructure A B M) (U V : C) :
    BimoduleStructure A B ((U ⊗ M) ⊗ V) :=
  (P.induceLeft s U).induceRight t V

end BimoduleStructure

end CategoryTheory

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The dimension of the space of bimodule morphisms from the induced bimodule
`(U ⊗ A) ⊗ V`, with crossings `s` and `t`, to `A`.  For simple `U = U_i`, `V = U_j`, `s = false`
and `t = true` it is the dimension of the space of bulk fields of type `(i, j)`, the coefficient
`Z_{ij}` of the torus partition function.

See more: ffrs-tft-construction-rcft p.18 ; frs-tft-construction-rcft p.82
Convention: any objects and any two crossings are allowed; the value is `0` when the space is not finite-dimensional, which does not happen in a fusion category. -/
noncomputable def inductionMultiplicity (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] (s t : Bool) (A : C) [MonObj A] (U V : C) : ℕ :=
  Module.finrank k
    (((BimoduleStructure.self A).induce s t U V).homSubmodule k (BimoduleStructure.self A))

end TensorCat
